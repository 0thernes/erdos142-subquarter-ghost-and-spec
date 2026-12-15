# Independent Replication Protocol — `SubquarterGhost`

## Prerequisites
- Lean 4 toolchain: `leanprover/lean4:v4.35.0` (zero Mathlib required!)
- Independent Rust kernel (optional, bundled with Lean 4.35.0 multi-kernel tools): `leanexport` + `nanoda_bin`
- Tectonic (for PDF rebuild): `tectonic -X compile paper/main.tex --outdir paper/build`

## 1. Build and Multi-Kernel Verify Lean 4 Proofs
```bash
lake build && lake env lean -DwarningAsError=true SubquarterGhost/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh SubquarterGhost
```
Expected result: exit code `0`, zero warnings, zero `sorry`, axioms strictly within:
`Strictly within [propext, Classical.choice, Quot.sound] (Erdos160Transfer & AntiCheatSpec142 Tier A/B use ZERO Classical.choice)`.

## 2. Run Independent Non-Lean Oracle
```bash
python3 scripts/verify_subquarter_oracle.py
```

## 3. Verify Cryptographic Checksums
```bash
sha256sum -c CHECKSUMS.sha256
```
