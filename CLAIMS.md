# Claims Ledger — `SubquarterGhost`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomalies #01 and #10 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Exact zero-floor-loss Erdős #160 two-thirds transfer and strict exponent domination 2/11 < 1/5 < 9/40 < 1/4 | Lean 4.35.0 kernel (`SubquarterGhost.Erdos160.*`) | Kernel-proved (zero Classical.choice) |
| C2 | Unconditional 4-step constructive Rankin k = 17 bound (m^5 <= 27*q, 2^q <= 2^(23*m) * |S|) with zero external Rankin axioms | Lean 4.35.0 kernel (`Rankin17.rankin_k17_constructive`, `r17_rankin_lower`) | Kernel-proved ([propext, Classical.choice, Quot.sound]) |
| C3 | Unconditional discharge of not Large L 17 and conditional [3, 16] sub-quarter adjacent-length ghost collapse given Large L 3 | Lean 4.35.0 kernel (`Rankin17.not_large_subquarter_17`, `subquarter_ghost_collapse_3_16`) | Kernel-proved ([propext, Classical.choice, Quot.sound]) |
| C4 | Exact k < 3 degeneracies, self-enumeration exploit refutation, Tier A Hardy AST (astSize = 8), and Tier B polylog separation C*(log2 N + 1)^d < 2^N | Lean 4.35.0 kernel (`SubquarterGhost.AntiCheat142.*`) | Kernel-proved (Tier A/B zero Classical.choice) |
| C5 | Independent pure-Python verification of k < 3 values, Erdős #160 transfer, exponent domination, and 4-step Rankin recurrence | Independent Python oracle (`scripts/verify_subquarter_oracle.py`) | Computationally cross-checked (5/5 PASS) |
