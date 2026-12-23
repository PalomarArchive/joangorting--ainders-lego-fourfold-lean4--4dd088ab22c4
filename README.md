# Fourfold Is Enough & No-Scale-3 — Lean 4.36.0 Formalization

Machine-checked Lean `v4.36.0` (Palomar-grade, `module` mode) formalization of **Joshua S. Gans** (September 2026), *Fourfold Is Enough: Connected LEGO Models from One Brick Type* (`arXiv:2609.09205`), building on the LEGO brick combinatorics framework of **Søren Eilers** (*Amer. Math. Monthly*, 2016) and **N. G. de Bruijn** (*Amer. Math. Monthly*, 1969). Companion formalization to our machine-checked LEGO growth constant bounds (`10.5281/zenodo.25549178`, `aiXiv:2612.09086`).

## Formalized Results (`namespace LegoFourfold`)

All seven target theorems are specified in `Challenge.lean` (importing Mathlib `v4.36.0` only) and proved in `Solution.lean` with **0 `sorry`**, **0 `native_decide`**, **0 custom axioms** (standard axioms `[propext, Classical.choice, Quot.sound]` only). `Comparator` (`comparator.json`) verifies agreement of all seven selected theorem statements between `Challenge.lean` and `Solution.lean` under the permitted axioms.

1. **`LegoFourfold.fourfold_is_enough`** (*Theorem 1*): Every finite face-connected voxel model $M \subset \mathbb{Z}^3$ of volume $V = |M|$ admits an exact fourfold enlargement built from $8V$ upright $2 \times 4 \times 1$ LEGO bricks whose vertical-contact graph is connected (proved via a local four-layer `ownerBrick` construction in `LegoFourfold/Fourfold.lean`).
2. **`LegoFourfold.fourfold_sharp_real`** (*Theorem 1 Sharpness — Single-Cube Obstruction*): For every real enlargement factor $0 < s < 4$ and shift $(x_0, y_0, z_0) \in \mathbb{R}^3$, no upright $2 \times 4 \times 1$ brick has its closed real box contained in the shifted real cube $[x_0, x_0 + s] \times [y_0, y_0 + s] \times [z_0, z_0 + s]$.
3. **`LegoFourfold.fourfold_ground_supported`** (*Section 2 Build-Order Corollary*): For every face-connected ground-supported model, there exists a connected $8V$-brick fourfold assembly lying at $z \ge 0$ in which every nonground brick ($z > 0$) contacts a brick immediately below ($z' = z - 1$).
4. **`LegoFourfold.scale_two_iff_domino`** (*Section 3 Scale-2 Characterization*): For any finite 2D footprint $P \subset \mathbb{Z}^2$, $2P$ is $2 \times 4$-tileable if and only if $P$ is domino-tileable.
5. **`LegoFourfold.scale_three_implies_square22_and_domino`** (*Lemma 2 — Local Checkerboard Obstruction*): If $3P$ is $2 \times 4$-tileable, then $P$ admits an exact $2 \times 2$-square tiling and hence a domino tiling.
6. **`LegoFourfold.min_scale_in_one_two_four`** (*Theorem 3 — No-Scale-3*): For every finite nonempty voxel model $M$, geometric scale $4$ always works, scale $2$ works iff every horizontal slice is domino-tileable, scale $3$ implies scale $2$, and the minimum positive integer geometric tiling scale lies in $\{1, 2, 4\}$ (never $3$).
7. **`LegoFourfold.min_scale_witnesses_1_2_4`** (*Theorem 3 — Attainment*): Existence of finite face-connected models realizing each minimum geometric scale $1$, $2$, and $4$ (proved using explicit $4 \times 2 \times 1$, $2 \times 1 \times 1$, and $1 \times 1 \times 1$ block witnesses inside `LegoFourfold/NoScaleThree.lean`).

## Proof Architecture

- `LegoFourfold/Defs.lean`: Self-contained definitions matching `Challenge.lean`.
- `LegoFourfold/Fourfold.lean`:
  - Implements Gans's four-layer staggered construction via a local `ownerBrick` map on `scaleModel 4 M` (eliminating multi-family pairwise disjointness via a single closure invariant `ownerBrick_closed`), proving exact volume tiling, $8V$ brick count, full contact-graph connectivity, and ground-supported contact support (`fourfold_is_enough` and `fourfold_ground_supported`).
  - Separately proves real-scale sharpness (`fourfold_sharp_real`) by a direct geometric containment argument: in either brick orientation, the proof exhibits two points four units apart along a horizontal axis inside `b.realBox` (`(b.x, b.y, b.z)` and either `(b.x + 4, b.y, b.z)` or `(b.x, b.y + 4, b.z)`) and shows that a shifted real cube of side $0 < s < 4$ cannot contain both.
- `LegoFourfold/NoScaleThree.lean`: Proves the scale-2 characterization by lexicographic leftmost-lowest $2 \times 2$-grid alignment induction, Lemma 2 via 1D-factored local checkerboard sums over $3 \times 3$ blocks (`segSum_two`, `segSum_four`), horizontal slice decomposition of 3D geometric tilings, the `{1, 2, 4}` trichotomy, and explicit block witnesses for scales `1`, `2`, and `4`.

## Build & Multi-Kernel Verification

```bash
# Clean build with warnings as errors
lake --wfail build LegoFourfold Solution

# Fresh Lean kernel replay
lake env leanchecker --fresh -v Solution

# Comparator check of the 7 selected theorems (see comparator.json)
lake comparator comparator.json

# Export for independent Rust kernel verification (nanoda_bin + con-ron --verified)
lake env leanexport Solution -- \
  LegoFourfold.fourfold_is_enough LegoFourfold.fourfold_sharp_real \
  LegoFourfold.fourfold_ground_supported LegoFourfold.scale_two_iff_domino \
  LegoFourfold.scale_three_implies_square22_and_domino \
  LegoFourfold.min_scale_in_one_two_four LegoFourfold.min_scale_witnesses_1_2_4 \
  > solution_nanoda.ndjson
```

Full clean-room multi-kernel verification logs (`lake --wfail build`, `leanchecker --fresh`, `nanoda`, `con-ron --verified`, `Comparator`, concrete non-vacuity checks, negative controls, and blind-audit receipts) are archived in the companion GitHub Release / Zenodo verification bundle.

## License

MIT License (see `LICENSE`).
