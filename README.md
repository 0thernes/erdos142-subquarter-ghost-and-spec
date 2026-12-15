# Constructive Rankin k=17, [3,16] Ghost Collapse & Anti-Cheat Hardy Spec

> **Canonical Repository Notice (2026-12-15):** For the Zenodo-archived and Software Heritage–preserved canonical release of this work — including the Palomar v0.4 layout, frozen DOI [`10.5281/zenodo.25225171`](https://doi.org/10.5281/zenodo.25225171) (Concept `10.5281/zenodo.25225170`), and SWHID `swh:1:snp:d7a8963943c3c94366248cc56060b0724c714394` — please cite and use the canonical repository: **[https://github.com/0thernes/erdos142-subquarter-ghost-erdos160](https://github.com/0thernes/erdos142-subquarter-ghost-erdos160)**. This earlier mirror (`erdos142-subquarter-ghost-and-spec`) is preserved intact for commit history and permalink continuity only.

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-subquarter-ghost-and-spec](https://github.com/0thernes/erdos142-subquarter-ghost-and-spec)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomalies #01 and #10 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true SubquarterGhost/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh SubquarterGhost
```

Verbatim `#print axioms` output (`SubquarterGhost/VerifyAxioms.lean`):
```text
'SubquarterGhost.Erdos160.colorClass_3apFree_on_twoThirds' depends on axioms: [propext, Quot.sound]
'SubquarterGhost.Erdos160.erdos160_pigeonhole_transfer' depends on axioms: [propext, Quot.sound]
'SubquarterGhost.Erdos160.erdos160_exact_factor_lower_bound' depends on axioms: [propext, Quot.sound]
'SubquarterGhost.Erdos160.exponent_hierarchy_exact' does not depend on any axioms
'SubquarterGhost.Erdos160.subquarter_scale_dominates_2_11' depends on axioms: [propext, Quot.sound]
'SubquarterGhost.Rankin17.rankin_pigeonhole_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubquarterGhost.Rankin17.rankin_k17_constructive' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubquarterGhost.Rankin17.r17_rankin_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubquarterGhost.Rankin17.not_large_subquarter_17' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubquarterGhost.Rankin17.subquarter_ghost_collapse_3_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubquarterGhost.AntiCheat142.k0_vacuous_no_free_set' depends on axioms: [propext, Quot.sound]
'SubquarterGhost.AntiCheat142.k1_exact_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubquarterGhost.AntiCheat142.k2_exact_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubquarterGhost.AntiCheat142.unconstrained_asymptotic_trivially_satisfied' depends on axioms: [propext, Quot.sound]
'SubquarterGhost.AntiCheat142.canonical_erdos142_families_are_tierA' does not depend on any axioms
'SubquarterGhost.AntiCheat142.mazzanti_bruteforce_fails_tierB' depends on axioms: [propext, Quot.sound]
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `SubquarterGhost.lean` and `SubquarterGhost/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_subquarter_ghost_and_spec.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
