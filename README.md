# Gomoku-VCT-Search
A Gomoku VCT AI engine implemented in C++.
## Architecture
- Search Framework: Negamax with Alpha‑Beta Pruning
- Evaluation: Three‑state evaluation: Win / Unknown / Lose
- Move Generation: Threat‑only candidate moves (open‑three, four‑in‑a‑row for both sides)
- Tactics: Root‑only VCT‑Search (Threat‑Space‑Search)
- Bit‑board with bitwise operations, Zobrist transposition table.
