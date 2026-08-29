#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <limits.h>
#include <stdint.h>
#include <graphics.h>
#include <math.h>
#include <windows.h>
using namespace ege;
#define SIZE 15
#define EMPTY 0
#define BLACK 1
#define WHITE 2
#define SCORE_FIVE          1000
#define INF 10000
#define WINDOW_WIDTH  760
#define WINDOW_HEIGHT 545
#define BOARD_LEFT    40
#define BOARD_TOP     35
#define CELL_SIZE     34
#define BTN_WIDTH     160
#define BTN_HEIGHT    44
#define BTN_X         570
#define BTN_Y         70
#define BTN_NEW_Y     124
#define BTN_UNDO_Y    178
#define BTN_STOP_Y    BTN_Y
#define DEPTH_Y       290
#define DEPTH_BTN_SIZE 36
#define COLOR_WHITE   RGB(255,255,255)
#define COLOR_BLACK   RGB(0,0,0)
#define COLOR_GRAY    RGB(225,225,225)
#define COLOR_DARKGRAY RGB(80,80,80)
#define COLOR_BTN_HOVER RGB(200,200,200)
#define COLOR_BTN_STOP RGB(220, 80, 80)
int board[SIZE][SIZE];
int current_player;
int history_x[225];
int history_y[225];
int history_len;
long long g_nodes = 0;
int search_depth = 17;
volatile bool g_abort_search = false;
bool g_is_searching = false;
static uint64_t zobrist[SIZE][SIZE][3];
static uint64_t zobrist_side;
static uint64_t zobrist_color[3];
static uint64_t g_hash = 0;
#define TT_BITS 26
#define TT_SIZE (1u << TT_BITS)
#define TT_EXACT 1
#define TT_LOWER 2
#define TT_UPPER 3
typedef struct {
	uint64_t      key;
	int           score;
	short         depth;
	unsigned char flag;
} TTE;
static TTE tt[TT_SIZE];
static long long g_tt_hits = 0;
typedef struct { uint64_t w[4]; } BB;
static BB g_sh[4][6][3];
static int g_stones[3];
static const int DIRX[4] = { 1, 0, 1,  1 };
static const int DIRY[4] = { 0, 1, 1, -1 };
static const int STEP[4] = { 1, 15, 16, -14 };
static BB g_V[4][6];
wchar_t status_msg[256] = L"当前回合：黑方(X)";
bool game_over = false;
static PIMAGE g_back = NULL;
static inline void bb_clear(BB *a){ a->w[0]=a->w[1]=a->w[2]=a->w[3]=0; }
static inline int  bb_zero (const BB *a){ return !(a->w[0]|a->w[1]|a->w[2]|a->w[3]); }
static inline void bb_and  (BB *a, const BB *b){ a->w[0]&=b->w[0]; a->w[1]&=b->w[1]; a->w[2]&=b->w[2]; a->w[3]&=b->w[3]; }
static inline void bb_or   (BB *a, const BB *b){ a->w[0]|=b->w[0]; a->w[1]|=b->w[1]; a->w[2]|=b->w[2]; a->w[3]|=b->w[3]; }
static inline void bb_set  (BB *a, int idx){ a->w[idx>>6] |= (1ull<<(idx&63)); }
static inline BB bb_shift(const BB *a, int n)
{
	BB r;
	if (n == 0) { r = *a; return r; }
	if (n > 0) {
		int w = n >> 6, o = n & 63;
		for (int i = 3; i >= 0; i--) {
			uint64_t v = 0; int s = i - w;
			if (s >= 0) {
				v = a->w[s] << o;
				if (o && s >= 1) v |= a->w[s-1] >> (64 - o);
			}
			r.w[i] = v;
		}
	} else {
		int m = -n, w = m >> 6, o = m & 63;
		for (int i = 0; i < 4; i++) {
			uint64_t v = 0; int s = i + w;
			if (s < 4) {
				v = a->w[s] >> o;
				if (o && s + 1 < 4) v |= a->w[s+1] << (64 - o);
			}
			r.w[i] = v;
		}
	}
	return r;
}
static void bb_init_masks(void)
{
	for (int d = 0; d < 4; d++)
		for (int k = 0; k < 6; k++) {
			BB v; bb_clear(&v);
			for (int y = 0; y < SIZE; y++)
				for (int x = 0; x < SIZE; x++) {
					int ok = 1;
					for (int j = 1; j <= k; j++) {
						int xx = x + j*DIRX[d], yy = y + j*DIRY[d];
						if (xx < 0 || xx >= SIZE || yy < 0 || yy >= SIZE) { ok = 0; break; }
					}
					if (ok) bb_set(&v, x + SIZE*y);
				}
			g_V[d][k] = v;
		}
}
static void bb_place(int x, int y, int c)
{
	for (int d = 0; d < 4; d++) {
		int dx = DIRX[d], dy = DIRY[d];
		for (int k = 0; k < 6; k++) {
			int qx = x - k*dx, qy = y - k*dy;
			if ((unsigned)qx < SIZE && (unsigned)qy < SIZE) {
				int qi = qx + SIZE*qy, wd = qi >> 6, b = qi & 63;
				g_sh[d][k][c].w[wd] |=  (1ull << b);
				g_sh[d][k][0].w[wd] &= ~(1ull << b);
			}
		}
	}
	g_stones[c]++;
}
static void bb_remove(int x, int y, int c)
{
	for (int d = 0; d < 4; d++) {
		int dx = DIRX[d], dy = DIRY[d];
		for (int k = 0; k < 6; k++) {
			int qx = x - k*dx, qy = y - k*dy;
			if ((unsigned)qx < SIZE && (unsigned)qy < SIZE) {
				int qi = qx + SIZE*qy, wd = qi >> 6, b = qi & 63;
				g_sh[d][k][c].w[wd] &= ~(1ull << b);
				g_sh[d][k][0].w[wd] |=  (1ull << b);
			}
		}
	}
	g_stones[c]--;
}
static uint64_t rng_state = 0x123456789ABCDEF0ull;
static uint64_t rng_next(void)
{
	uint64_t z = (rng_state += 0x9E3779B97F4A7C15ull);
	z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
	z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
	return z ^ (z >> 31);
}
void init_game() {
	memset(board, 0, sizeof(board));
	current_player = BLACK;
	history_len = 0;
	bb_init_masks();
	memset(g_sh, 0, sizeof(g_sh));
	memset(g_stones, 0, sizeof(g_stones));
	for (int d = 0; d < 4; d++)
		for (int k = 0; k < 6; k++)
			g_sh[d][k][0] = g_V[d][k];
	rng_state = 0x123456789ABCDEF0ull;
	for (int x = 0; x < SIZE; x++)
		for (int y = 0; y < SIZE; y++) {
			zobrist[x][y][0] = 0;
			zobrist[x][y][1] = rng_next();
			zobrist[x][y][2] = rng_next();
		}
	zobrist_side      = rng_next();
	zobrist_color[0]  = 0;
	zobrist_color[1]  = rng_next();
	zobrist_color[2]  = rng_next();
	g_hash = 0;
	memset(tt, 0, sizeof(tt));
	g_tt_hits = 0;
	game_over = false;
	g_abort_search = false;
	g_is_searching = false;
	wcscpy(status_msg, L"布置棋盘落子\n点击按钮检查VCT");
}
bool make_move(int x, int y) {
	if (x < 0 || x >= SIZE || y < 0 || y >= SIZE || board[y][x] != EMPTY) return false;
	board[y][x] = current_player;
	g_hash ^= zobrist[x][y][current_player];
	g_hash ^= zobrist_side;
	bb_place(x, y, current_player);
	history_x[history_len] = x;
	history_y[history_len++] = y;
	current_player = (current_player == BLACK) ? WHITE : BLACK;
	return true;
}
void unmake_move(void) {
	if (!history_len) return;
	--history_len;
	int x = history_x[history_len], y = history_y[history_len];
	int c = board[y][x];
	board[y][x] = EMPTY;
	g_hash ^= zobrist[x][y][c];
	g_hash ^= zobrist_side;
	bb_remove(x, y, c);
	current_player = (current_player == BLACK) ? WHITE : BLACK;
}
bool iswin() {
	if (!history_len) return 0;
	int x = history_x[history_len-1], y = history_y[history_len-1], p = board[y][x];
	if (p == EMPTY) return 0;
#define OK(nx,ny) ((nx)>=0&&(nx)<SIZE&&(ny)>=0&&(ny)<SIZE&&board[ny][nx]==p)
	int d[4][2] = {{1,0},{0,1},{1,1},{1,-1}};
	for (int i = 0; i < 4; i++) {
		int c = 1;
		for (int s = 1; s < 5 && OK(x+d[i][0]*s, y+d[i][1]*s); s++) c++;
		for (int s = 1; s < 5 && OK(x-d[i][0]*s, y-d[i][1]*s); s++) c++;
		if (c >= 5) return 1;
	}
	return 0;
#undef OK
}
typedef struct { int len; unsigned char p[6]; } Pat;
#define PATTERN_COUNT(a) ((int)(sizeof(a) / sizeof((a)[0])))
static const Pat PAT_GEN[] = {
	//我方
	{4, {0,1,1,0,0,0}},
	{3, {1,0,1,0,0,0}},
	{4, {1,0,0,1,0,0}},
	{5, {0,1,1,1,0,0}},
	{6, {2,1,1,1,0,0}},
	{6, {0,0,1,1,1,2}},
	{6, {2,1,1,0,1,0}},
	{6, {0,1,0,1,1,2}},
	{6, {2,1,0,0,1,1}},
	{6, {1,1,0,0,1,2}},
	
	{5, {1,0,1,0,1,0}},
	{5, {1,0,1,1,1,0}},
	{5, {1,1,1,0,1,0}},
	
	
	//对手
	{5, {0,2,2,2,0,0}},
	{6, {0,2,0,2,2,0}},
	{6, {0,2,2,0,2,0}},
	{5, {1,2,2,2,0,0}},
	{5, {0,2,2,2,1,0}},
	{6, {1,2,2,2,0,0}},
	{6, {0,0,2,2,2,1}},
	{6, {1,2,2,0,2,0}},
	{6, {0,2,0,2,2,1}},
	{6, {1,2,0,0,2,2}},
	{6, {2,2,0,0,2,1}},
	
	{5, {2,0,2,0,2,0}},
	{5, {2,0,2,2,2,0}},
	{5, {2,2,2,0,2,0}},
};
static void match_pat(const Pat *pp, int d, int me, int opp, BB acc[6])
{
	const unsigned char *pat = pp->p;
	int len = pp->len;
	BB m = g_sh[d][0][(pat[0]==0)?0:((pat[0]==1)?me:opp)];
	for (int k = 1; k < len; k++) {
		int v = pat[k];
		bb_and(&m, &g_sh[d][k][(v==0)?0:((v==1)?me:opp)]);
		if (bb_zero(&m)) return;
	}
	for (int k = 0; k < len; k++)
		if (pat[k] == 0) bb_or(&acc[k], &m);
}
static void flush_acc(const BB acc[6], int d, BB *marks)
{
	int s = STEP[d];
	bb_or(marks, &acc[0]);
	for (int k = 1; k < 6; k++)
		if (!bb_zero(&acc[k])) {
			BB t = bb_shift(&acc[k], k * s);
			bb_or(marks, &t);
		}
}
static void add_five(BB acc[6], int d, int color)
{
	const BB *P  = &g_sh[d][0][color],  *E  = &g_sh[d][0][0];
	const BB *S1 = &g_sh[d][1][color],  *S2 = &g_sh[d][2][color];
	const BB *S3 = &g_sh[d][3][color],  *S4 = &g_sh[d][4][color];
	const BB *E1 = &g_sh[d][1][0], *E2 = &g_sh[d][2][0];
	const BB *E3 = &g_sh[d][3][0], *E4 = &g_sh[d][4][0];
	BB t;
	t = *S1; bb_and(&t,S2); bb_and(&t,S3); bb_and(&t,S4); bb_and(&t,E);
	bb_or(&acc[0], &t);
	t = *S2; bb_and(&t,S3); bb_and(&t,S4); bb_and(&t,P); bb_and(&t,E1);
	bb_or(&acc[1], &t);
	t = *S1; bb_and(&t,S3); bb_and(&t,S4); bb_and(&t,P); bb_and(&t,E2);
	bb_or(&acc[2], &t);
	t = *S1; bb_and(&t,S2); bb_and(&t,S4); bb_and(&t,P); bb_and(&t,E3);
	bb_or(&acc[3], &t);
	t = *S1; bb_and(&t,S2); bb_and(&t,S3); bb_and(&t,P); bb_and(&t,E4);
	bb_or(&acc[4], &t);
}
#if defined(__GNUC__) || defined(__clang__)
#define BB_CTZ64 __builtin_ctzll
#else
static int BB_CTZ64(uint64_t x){ int r=0; while(!(x&1)){x>>=1;r++;} return r; }
#endif
static int bb_extract(const BB *b, int mx[], int my[], int count)
{
	for (int y = 0; y < SIZE; y++) {
		int base = SIZE*y, w = base >> 6, o = base & 63;
		uint64_t bits;
		if (o <= 64 - SIZE) bits = (b->w[w] >> o) & 0x7FFFu;
		else bits = ((b->w[w] >> o) | (b->w[w+1] << (64 - o))) & 0x7FFFu;
		while (bits) {
			mx[count] = BB_CTZ64(bits);
			my[count] = y;
			count++;
			bits &= bits - 1;
		}
	}
	return count;
}
static inline void acc_clear(BB acc[6]) { memset(acc, 0, sizeof(BB) * 6); }
int get_valid_moves(int moves_x[], int moves_y[], int ai_color)
{
	int opp = (ai_color == 1) ? 2 : 1;
	BB marks, acc[6];
	int count = 0;
	if (g_stones[1] + g_stones[2] == 0) {
		moves_x[0] = SIZE / 2;
		moves_y[0] = SIZE / 2;
		return 1;
	}
	bb_clear(&marks);
	if (g_stones[ai_color] >= 4 || g_stones[opp] >= 4) {
		for (int d = 0; d < 4; d++) {
			acc_clear(acc);
			if (g_stones[ai_color] >= 4) add_five(acc, d, ai_color);
			if (g_stones[opp]      >= 4) add_five(acc, d, opp);
			flush_acc(acc, d, &marks);
		}
	}
	if (!bb_zero(&marks))
		return bb_extract(&marks, moves_x, moves_y, 0);
	bb_clear(&marks);
	if (g_stones[opp] >= 3) {
		for (int d = 0; d < 4; d++) {
			acc_clear(acc);
			for (int i = 0; i < PATTERN_COUNT(PAT_GEN); i++)
				match_pat(&PAT_GEN[i], d, ai_color, opp, acc);
			flush_acc(acc, d, &marks);
		}
	}
	if (!bb_zero(&marks)) {
		count = bb_extract(&marks, moves_x, moves_y, 0);
	}
	bb_clear(&marks);
	if (g_stones[ai_color] >= 3) {
		for (int d = 0; d < 4; d++) {
			acc_clear(acc);
			for (int i = 0; i < PATTERN_COUNT(PAT_GEN); i++)
				match_pat(&PAT_GEN[i], d, ai_color, opp, acc);
			flush_acc(acc, d, &marks);
		}
	}
	if (!bb_zero(&marks))
		return bb_extract(&marks, moves_x, moves_y, 0);
	bb_clear(&marks);
	if (g_stones[ai_color] >= 2 || g_stones[opp] >= 2) {
		for (int d = 0; d < 4; d++) {
			acc_clear(acc);
			for (int i = 0; i < PATTERN_COUNT(PAT_GEN); i++)
				match_pat(&PAT_GEN[i], d, ai_color, opp, acc);
			flush_acc(acc, d, &marks);
		}
	}
	return bb_extract(&marks, moves_x, moves_y, 0);
}
static void coord_to_ansi(int x, int y, char *buf, int cap) {
	sprintf(buf, "%c%d", 'A' + x, SIZE - y);
}
static void coord_to_wide(int x, int y, wchar_t *buf, int cap) {
	swprintf(buf, cap, L"%c%d", (wchar_t)(L'A' + x), SIZE - y);
}
int nm_moves_x[100][225], nm_moves_y[100][225];
int nm_move_count[100], nm_current_idx[100], nm_depth = 0;
void GeneratelegalMovesNegaMax(int ai_color) {
	nm_move_count[nm_depth] = get_valid_moves(nm_moves_x[nm_depth], nm_moves_y[nm_depth], ai_color);
	nm_current_idx[nm_depth] = 0;
}
int MovesleftNegaMax() { return nm_move_count[nm_depth]; }
void MakeNextMoveNegaMax() {
	make_move(nm_moves_x[nm_depth][nm_current_idx[nm_depth]],
			  nm_moves_y[nm_depth][nm_current_idx[nm_depth]]);
	nm_current_idx[nm_depth]++;
	nm_depth++;
	g_nodes++;
}
void UnmakeMoveNegaMax() { nm_depth--; unmake_move(); }
int NegaMaxeval() {
	if (iswin()) return -INF;
	return 0;
}
static void check_abort() {
	if ((g_nodes & 4095) != 0) return;
	while (mousemsg()) {
		mouse_msg m = getmouse();
		if (m.is_down() && m.is_left()) {
			if (m.x >= BTN_X && m.x <= BTN_X + BTN_WIDTH &&
				m.y >= BTN_STOP_Y && m.y <= BTN_STOP_Y + BTN_HEIGHT) {
				g_abort_search = true;
			}
		}
	}
}
int NegaMaxSearch(int depth, int alpha, int beta, int ai_color) {
	if (g_abort_search) return 0;
	check_abort();
	if (iswin() || depth <= 0) return NegaMaxeval();
	uint64_t key = g_hash ^ zobrist_color[ai_color];
	TTE *e = &tt[key & (TT_SIZE - 1)];
	if (e->key == key && e->depth >= depth) {
		if (e->flag == TT_EXACT) { g_tt_hits++; return e->score; }
		if (e->flag == TT_LOWER && e->score >= beta) { g_tt_hits++; return e->score; }
		if (e->flag == TT_UPPER && e->score <= alpha) { g_tt_hits++; return e->score; }
	}
	int orig_alpha = alpha;
	GeneratelegalMovesNegaMax(ai_color);
	if (MovesleftNegaMax() == 0) {
		e->key   = key;
		e->score = 0;
		e->depth = 30000;
		e->flag  = TT_EXACT;
		return 0;
	}
	for (int i = 0; i < MovesleftNegaMax(); i++) {
		if (g_abort_search) return 0;
		MakeNextMoveNegaMax();
		int val = -NegaMaxSearch(depth - 1, -beta, -alpha, ai_color);
		UnmakeMoveNegaMax();
		if (g_abort_search) return 0;
		if (val > alpha) alpha = val;
		if (alpha >= beta) break;
	}
	{
		unsigned char flag;
		if (alpha >= beta)            flag = TT_LOWER;
		else if (alpha > orig_alpha)  flag = TT_EXACT;
		else                          flag = TT_UPPER;
		short sdepth = (alpha >= INF) ? 30000 : (short)depth;
		if (!g_abort_search) {
			if (e->key != key || e->depth <= sdepth) {
				e->key   = key;
				e->score = alpha;
				e->depth = sdepth;
				e->flag  = flag;
			}
		}
	}
	return alpha;
}
int get_best_move(int max_depth, int *best_x, int *best_y, int me) {
	int moves_x[225], moves_y[225];
	int move_count = get_valid_moves(moves_x, moves_y, me);
	if (move_count == 0) { *best_x = -1; *best_y = -1; return -INF; }
	int move_scores[225];
	for (int i = 0; i < move_count; i++) move_scores[i] = -INF;
	*best_x = -1; *best_y = -1;
	printf("树根节点: %d  搜索树深度限制: %d层\n", move_count, max_depth);
	int final_best_score = -INF;
	long long total_nodes = 0;
	unsigned long long total_start = GetTickCount64();
	for (int d = 2; d <= max_depth; d++) {
		if (g_abort_search) break;
		if (d > 1) {
			for (int i = 0; i < move_count - 1; i++) {
				for (int j = i + 1; j < move_count; j++) {
					if (move_scores[i] < move_scores[j]) {
						int t = move_scores[i]; move_scores[i] = move_scores[j]; move_scores[j] = t;
						t = moves_x[i]; moves_x[i] = moves_x[j]; moves_x[j] = t;
						t = moves_y[i]; moves_y[i] = moves_y[j]; moves_y[j] = t;
					}
				}
			}
		}
		int current_best_score = -INF;
		int bx = -1, by = -1;
		int alpha = -INF, beta = INF;
		g_nodes = 0;
		g_tt_hits = 0;
		for (int i = 0; i < move_count; i++) {
			if (g_abort_search) break;
			make_move(moves_x[i], moves_y[i]);
			g_nodes++;
			int score = -NegaMaxSearch(d - 1, -beta, -alpha, me);
			unmake_move();
			if (g_abort_search) break;
			move_scores[i] = score;
			if (bx == -1 || score > current_best_score) {
				current_best_score = score;
				bx = moves_x[i];
				by = moves_y[i];
			}
			if (score > alpha) alpha = score;
		}
		if (g_abort_search) break;
		unsigned long long t_now = GetTickCount64();
		unsigned long long total_elapsed_ms = t_now - total_start;
		double hit_rate = (g_nodes > 0) ? (100.0 * g_tt_hits / g_nodes) : 0.0;
		char lbl[16];
		coord_to_ansi(bx, by, lbl, sizeof(lbl));
		printf("深度 %d: 走法：%s 分数: %d  节点: %lld  总耗时: %llu ms\n",
			   d, lbl, current_best_score, g_nodes, total_elapsed_ms);
		*best_x = bx;
		*best_y = by;
		final_best_score = current_best_score;
		if (current_best_score >= SCORE_FIVE) break;
	}
	return final_best_score;
}
void draw_single_button(int x, int y, const wchar_t *text) {
	setfillcolor(COLOR_GRAY);
	setlinecolor(COLOR_BLACK);
	bar(x, y, x + BTN_WIDTH, y + BTN_HEIGHT);
	rectangle(x, y, x + BTN_WIDTH, y + BTN_HEIGHT);
	settextcolor(COLOR_BLACK);
	setfont(20, 0, "微软雅黑");
	setbkmode(TRANSPARENT);
	int tx = x + (BTN_WIDTH - textwidth(text)) / 2;
	int ty = y + (BTN_HEIGHT - textheight(text)) / 2;
	outtextxy(tx, ty, text);
}
void draw_stop_button(int x, int y, const wchar_t *text) {
	setfillcolor(COLOR_BTN_STOP);
	setlinecolor(RGB(180, 50, 50));
	bar(x, y, x + BTN_WIDTH, y + BTN_HEIGHT);
	rectangle(x, y, x + BTN_WIDTH, y + BTN_HEIGHT);
	settextcolor(COLOR_WHITE);
	setfont(20, 0, "微软雅黑");
	setbkmode(TRANSPARENT);
	int tx = x + (BTN_WIDTH - textwidth(text)) / 2;
	int ty = y + (BTN_HEIGHT - textheight(text)) / 2;
	outtextxy(tx, ty, text);
}
void draw_board() {
	setfillcolor(COLOR_WHITE);
	bar(BOARD_LEFT - 20, BOARD_TOP - 20,
		BOARD_LEFT + (SIZE-1)*CELL_SIZE + 20,
		BOARD_TOP + (SIZE-1)*CELL_SIZE + 20);
	setlinecolor(COLOR_BLACK);
	setlinestyle(PS_SOLID, 1);
	for (int i = 0; i < SIZE; i++) {
		line(BOARD_LEFT, BOARD_TOP + i*CELL_SIZE,
			 BOARD_LEFT + (SIZE-1)*CELL_SIZE, BOARD_TOP + i*CELL_SIZE);
	}
	for (int i = 0; i < SIZE; i++) {
		line(BOARD_LEFT + i*CELL_SIZE, BOARD_TOP,
			 BOARD_LEFT + i*CELL_SIZE, BOARD_TOP + (SIZE-1)*CELL_SIZE);
	}
	int stars[5][2] = {{7,7}, {3,3}, {3,11}, {11,3}, {11,11}};
	setfillcolor(COLOR_BLACK);
	for (int i = 0; i < 5; i++) {
		int px = BOARD_LEFT + stars[i][0] * CELL_SIZE;
		int py = BOARD_TOP + stars[i][1] * CELL_SIZE;
		fillcircle(px, py, 4);
	}
	settextcolor(COLOR_BLACK);
	setfont(14, 0, "宋体");
	setbkmode(TRANSPARENT);
	for (int i = 0; i < SIZE; i++) {
		char label[2] = { (char)('A' + i), '\0' };
		outtextxy(BOARD_LEFT + i*CELL_SIZE - 4, BOARD_TOP - 18, label);
	}
	for (int i = 0; i < SIZE; i++) {
		char num[4];
		sprintf(num, "%d  ", SIZE - i);
		int xoff = (SIZE - i >= 10) ? -20 : -14;
		outtextxy(BOARD_LEFT + xoff, BOARD_TOP + i*CELL_SIZE - 7, num);
	}
}
void draw_pieces() {
	for (int y = 0; y < SIZE; y++) {
		for (int x = 0; x < SIZE; x++) {
			if (board[y][x] == EMPTY) continue;
			int px = BOARD_LEFT + x * CELL_SIZE;
			int py = BOARD_TOP + y * CELL_SIZE;
			int r = CELL_SIZE / 2 - 2;
			if (board[y][x] == BLACK) {
				setfillcolor(COLOR_BLACK);
				setlinecolor(RGB(30,30,30));
			} else {
				setfillcolor(COLOR_WHITE);
				setlinecolor(COLOR_DARKGRAY);
			}
			fillcircle(px, py, r);
		}
	}
	if (history_len > 0) {
		int lx = history_x[history_len - 1];
		int ly = history_y[history_len - 1];
		int px = BOARD_LEFT + lx * CELL_SIZE;
		int py = BOARD_TOP + ly * CELL_SIZE;
		setlinecolor(RGB(220, 50, 50));
		setlinestyle(PS_SOLID, 2);
		circle(px, py, CELL_SIZE / 2 - 4);
		setlinestyle(PS_SOLID, 1);
	}
}
void draw_buttons() {
	if (g_is_searching) {
		draw_stop_button(BTN_X, BTN_STOP_Y, L"■ 停止思考");
	} else {
		draw_single_button(BTN_X, BTN_Y, L"VCT求解");
	}
	draw_single_button(BTN_X, BTN_NEW_Y,     L"新局");
	draw_single_button(BTN_X, BTN_UNDO_Y,    L"悔棋");
}
void draw_depth_control() {
	int cy = DEPTH_Y;
	settextcolor(COLOR_BLACK);
	setfont(16, 0, "微软雅黑");
	setbkmode(TRANSPARENT);
	outtextxy(BTN_X, cy, L"树搜索深度");
	wchar_t depth_str[32];
	swprintf(depth_str, 32, L"%d", search_depth);
	setfont(20, 0, "微软雅黑");
	settextcolor(COLOR_BLACK);
	int val_x = BTN_X + 50;
	int val_y = cy + 30;
	outtextxy(val_x, val_y, depth_str);
	int btn_minus_x = BTN_X;
	int btn_minus_y = cy + 28;
	setfillcolor(RGB(240, 240, 240));
	setlinecolor(COLOR_BLACK);
	bar(btn_minus_x, btn_minus_y, btn_minus_x + DEPTH_BTN_SIZE, btn_minus_y + DEPTH_BTN_SIZE);
	rectangle(btn_minus_x, btn_minus_y, btn_minus_x + DEPTH_BTN_SIZE, btn_minus_y + DEPTH_BTN_SIZE);
	setfont(24, 0, "微软雅黑");
	settextcolor(COLOR_BLACK);
	outtextxy(btn_minus_x + 10, btn_minus_y + 5, L"-");
	int btn_plus_x = BTN_X + 120;
	int btn_plus_y = cy + 28;
	setfillcolor(RGB(240, 240, 240));
	setlinecolor(COLOR_BLACK);
	bar(btn_plus_x, btn_plus_y, btn_plus_x + DEPTH_BTN_SIZE, btn_plus_y + DEPTH_BTN_SIZE);
	rectangle(btn_plus_x, btn_plus_y, btn_plus_x + DEPTH_BTN_SIZE, btn_plus_y + DEPTH_BTN_SIZE);
	setfont(24, 0, "微软雅黑");
	settextcolor(COLOR_BLACK);
	outtextxy(btn_plus_x + 10, btn_plus_y + 5, L"+");
}
void draw_status() {
	settextcolor(COLOR_BLACK);
	setfont(15, 0, "宋体");
	setbkmode(TRANSPARENT);
	int y = DEPTH_Y + 100;
	const wchar_t *p = status_msg;
	const wchar_t *line_start = p;
	while (*p) {
		if (*p == L'\n') {
			wchar_t line[128];
			int len = p - line_start;
			wcsncpy(line, line_start, len);
			line[len] = L'\0';
			outtextxy(BTN_X, y, line);
			y += 26;
			line_start = p + 1;
		}
		p++;
	}
	if (*line_start) {
		outtextxy(BTN_X, y, line_start);
	}
}
void draw_author() {
	settextcolor(RGB(120, 120, 120));
	setfont(14, 0, "微软雅黑");
	setbkmode(TRANSPARENT);
	const wchar_t *author = L"编辑时间2026/8/28 作者联系：Q2124285131";
	int tw = textwidth(author);
	int th = textheight(author);
	int x = WINDOW_WIDTH - tw - 10;
	int y = WINDOW_HEIGHT - th - 10;
	outtextxy(x, y, author);
}
void redraw_all() {
	if (g_back == NULL)
		g_back = newimage(WINDOW_WIDTH, WINDOW_HEIGHT);
	settarget(g_back);
	setfillcolor(COLOR_WHITE);
	bar(0, 0, WINDOW_WIDTH, WINDOW_HEIGHT);
	draw_board();
	draw_pieces();
	draw_buttons();
	draw_depth_control();
	draw_status();
	draw_author();
	settarget(NULL);
	putimage(0, 0, g_back);
}
void update_status_msg() {
	if (game_over) return;
}
void handle_click(int mx, int my) {
	int board_r = BOARD_LEFT + (SIZE-1)*CELL_SIZE;
	int board_b = BOARD_TOP + (SIZE-1)*CELL_SIZE;
	if (mx >= BTN_X && mx <= BTN_X + BTN_WIDTH &&
		my >= BTN_STOP_Y && my <= BTN_STOP_Y + BTN_HEIGHT) {
		if (g_is_searching) {
			g_abort_search = true;
			return;
		}
		if (game_over) return;
		g_is_searching = true;
		g_abort_search = false;
		wcscpy(status_msg, L"VCT搜索中...");
		redraw_all();
		int bx, by, score;
		score = get_best_move(search_depth, &bx, &by, current_player);
		g_is_searching = false;
		if (g_abort_search) {
			g_abort_search = false;
			swprintf(status_msg, 256, L"搜索已中断\n请重新调整或继续");
		} else if (score >= SCORE_FIVE && bx != -1) {
			make_move(bx, by);
			wchar_t lbl[16];
			coord_to_wide(bx, by, lbl, 16);
			if (iswin()) {
				game_over = true;
				swprintf(status_msg, 256, L"找到解\n棋局结束" );
			} else {
				swprintf(status_msg, 256, L"找到解\n");
			}
		} else {
			swprintf(status_msg, 256, L"未找到解\n请手动调整局势");
		}
		return;
	}
	if (g_is_searching) return;
	if (mx >= BTN_X && mx <= BTN_X + BTN_WIDTH &&
		my >= BTN_NEW_Y && my <= BTN_NEW_Y + BTN_HEIGHT) {
		init_game();
		return;
	}
	if (mx >= BTN_X && mx <= BTN_X + BTN_WIDTH &&
		my >= BTN_UNDO_Y && my <= BTN_UNDO_Y + BTN_HEIGHT) {
		if (history_len > 0) {
			unmake_move();
			game_over = false;
			update_status_msg();
		} else {
			wcscpy(status_msg, L"无法悔棋\n");
		}
		return;
	}
	int btn_minus_x = BTN_X;
	int btn_minus_y = DEPTH_Y + 28;
	if (mx >= btn_minus_x && mx <= btn_minus_x + DEPTH_BTN_SIZE &&
		my >= btn_minus_y && my <= btn_minus_y + DEPTH_BTN_SIZE) {
		if (search_depth > 2) search_depth -= 2;
		return;
	}
	int btn_plus_x = BTN_X + 120;
	int btn_plus_y = DEPTH_Y + 28;
	if (mx >= btn_plus_x && mx <= btn_plus_x + DEPTH_BTN_SIZE &&
		my >= btn_plus_y && my <= btn_plus_y + DEPTH_BTN_SIZE) {
		if (search_depth < 100) search_depth += 2;
		return;
	}
	if (!game_over &&
		mx >= BOARD_LEFT - 15 && mx <= board_r + 15 &&
		my >= BOARD_TOP - 15 && my <= board_b + 15) {
		int x = (int)round((mx - BOARD_LEFT) / (double)CELL_SIZE);
		int y = (int)round((my - BOARD_TOP) / (double)CELL_SIZE);
		if (x >= 0 && x < SIZE && y >= 0 && y < SIZE) {
			make_move(x, y);
		}
	}
}
int main(void) {
	SetConsoleOutputCP(65001);
	init_game();
	initgraph(WINDOW_WIDTH, WINDOW_HEIGHT);
	HWND hwnd = getHWnd();
	SetWindowTextW(hwnd, L"VCT Search");
	HICON hIcon = (HICON)LoadImage(NULL, "app.ico", IMAGE_ICON, 0, 0, LR_LOADFROMFILE);
	if (hIcon) {
		SendMessage(hwnd, WM_SETICON, ICON_SMALL, (LPARAM)hIcon);
		SendMessage(hwnd, WM_SETICON, ICON_BIG,   (LPARAM)hIcon);
	}
	if (g_back == NULL)
		g_back = newimage(WINDOW_WIDTH, WINDOW_HEIGHT);
	DWORD last_tick = GetTickCount();
	const DWORD frame_interval = 40;
	while (true) {
		while (mousemsg()) {
			mouse_msg m = getmouse();
			if (m.is_down() && m.is_left()) {
				handle_click(m.x, m.y);
			}
		}
		DWORD now = GetTickCount();
		if (now - last_tick >= frame_interval) {
			redraw_all();
			last_tick = now;
		} else {
			delay(1);
		}
	}
	if (g_back != NULL)
		delimage(g_back);
	closegraph();
	return 0;
}
