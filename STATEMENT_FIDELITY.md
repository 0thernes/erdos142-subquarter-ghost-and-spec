# Statement Fidelity Audit — `SubquarterGhost`

This audit confirms that every Lean 4 theorem statement in `SubquarterGhost` and `lean/Challenge.lean` faithfully encodes the intended mathematical statement in `paper/main.tex` without vacuous hypotheses, division-by-zero junk values, or hidden axioms.

- `rankin_k17_constructive` outputs an explicit `Nodup` list `S` with every element `< 2^q` and explicit 17-AP-freeness (`forall a d, 0 < d -> (forall i < 17, a + i*d in S) -> False`) with ZERO unproved Rankin axioms.
- `Large L k` (`exists A > 0, exists B, forall n >= B, 2^(L n / A) * r k n <= n`) uses exact integer arithmetic matching the standard density-defect formulation.
- `IsValidE160Coloring N k c` requires every 4-AP `(a, a+d, a+2d, a+3d)` in `[1, N]` (`d > 0`) to contain at least 3 distinct colors, matching the literal statement of Erdős Problem #160.

## Palomar Challenge / Solution Target Alignment
All targets declared with `sorry` in `lean/Challenge.lean` are discharged cleanly in `lean/Solution.lean` with `-DwarningAsError=true` and zero `sorry`:
- `PalomarChallenge.erdos160_exact_factor_lower_bound`
- `PalomarChallenge.rankin_k17_constructive`
- `PalomarChallenge.subquarter_ghost_collapse_3_16`
- `PalomarChallenge.anticheat_spec_double_separation`
