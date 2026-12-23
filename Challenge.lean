/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation

@[expose] public section

namespace LegoFourfold

/-- A 2D lattice unit square `[x, x + 1] × [y, y + 1]` identified by its lower-left corner. -/
abbrev Cell := ℤ × ℤ

/-- A 3D lattice unit cube `[x, x + 1] × [y, y + 1] × [z, z + 1]` identified by its
lower-south-west corner. -/
abbrev Voxel := ℤ × ℤ × ℤ

/-- Two lattice unit cubes share a 2D face iff their `ℓ¹`-distance in `ℤ³` equals `1`. -/
def FaceAdj (u v : Voxel) : Prop :=
  |u.1 - v.1| + |u.2.1 - v.2.1| + |u.2.2 - v.2.2| = 1

/-- A finite voxel model is face-connected iff it is nonempty and any two of its cubes
are joined by a finite chain of face-adjacent cubes inside the model. -/
def FaceConnected (M : Finset Voxel) : Prop :=
  M.Nonempty ∧
  ∀ u ∈ M, ∀ v ∈ M,
    Relation.ReflTransGen (fun a b => a ∈ M ∧ b ∈ M ∧ FaceAdj a b) u v

/-- Every occupied column of `M` sits at `z ≥ 0` and extends without gaps down to `z = 0`. -/
def GroundSupported (M : Finset Voxel) : Prop :=
  ∀ c ∈ M, 0 ≤ c.2.2 ∧ (0 < c.2.2 → (c.1, c.2.1, c.2.2 - 1) ∈ M)

/-- Horizontal slice of a 3D voxel model `M` at source height `z`. -/
def slice (M : Finset Voxel) (z : ℤ) : Finset Cell :=
  (M.filter (fun c => c.2.2 = z)).image (fun c => (c.1, c.2.1))

/-- Uniform integer `s`-fold enlargement of a 2D footprint `P`: each unit square `(a, b) ∈ P`
expands to the `s × s` block `[s*a, s*(a+1)) × [s*b, s*(b+1))`. -/
def scaleFootprint (s : ℕ) (P : Finset Cell) : Finset Cell :=
  P.biUnion (fun c =>
    (Finset.range s ×ˢ Finset.range s).image
      (fun d => ((s : ℤ) * c.1 + (d.1 : ℤ), (s : ℤ) * c.2 + (d.2 : ℤ))))

/-- Uniform integer `s`-fold enlargement of a 3D voxel model `M`: each unit cube `(a, b, c) ∈ M`
expands to the `s × s × s` block `[s*a, s*(a+1)) × [s*b, s*(b+1)) × [s*c, s*(c+1))`. -/
def scaleModel (s : ℕ) (M : Finset Voxel) : Finset Voxel :=
  M.biUnion (fun v =>
    ((Finset.range s ×ˢ Finset.range s) ×ˢ Finset.range s).image
      (fun d => ((s : ℤ) * v.1 + (d.1.1 : ℤ),
                 (s : ℤ) * v.2.1 + (d.1.2 : ℤ),
                 (s : ℤ) * v.2.2 + (d.2 : ℤ))))

/-- An upright `2 × 4 × 1` LEGO brick in `ℤ³`.
`orient = false` (east–west) occupies `[x, x + 4) × [y, y + 2) × [z, z + 1)`.
`orient = true` (north–south) occupies `[x, x + 2) × [y, y + 4) × [z, z + 1)`. -/
@[ext]
structure Brick where
  x : ℤ
  y : ℤ
  z : ℤ
  orient : Bool
  deriving DecidableEq, Repr

namespace Brick

/-- Horizontal X-length of a brick (`4` if east–west, `2` if north–south). -/
def lxNat (b : Brick) : ℕ := if b.orient then 2 else 4

/-- Horizontal Y-length of a brick (`2` if east–west, `4` if north–south). -/
def lyNat (b : Brick) : ℕ := if b.orient then 4 else 2

/-- Horizontal footprint of `b` as a set of `8` unit squares in `ℤ²`. -/
def footprint (b : Brick) : Finset Cell :=
  (Finset.range b.lxNat ×ˢ Finset.range b.lyNat).image
    (fun d => (b.x + (d.1 : ℤ), b.y + (d.2 : ℤ)))

/-- The `8` unit cubes occupied by `b` in `ℤ³`. -/
def cells (b : Brick) : Finset Voxel :=
  (Finset.range b.lxNat ×ˢ Finset.range b.lyNat).image
    (fun d => (b.x + (d.1 : ℤ), b.y + (d.2 : ℤ), b.z))

/-- The closed Euclidean box `[x, x + lx] × [y, y + ly] × [z, z + 1] ⊆ ℝ³` of `b`. -/
def realBox (b : Brick) : Set (ℝ × ℝ × ℝ) :=
  {p | (b.x : ℝ) ≤ p.1 ∧ p.1 ≤ (b.x : ℝ) + (b.lxNat : ℝ) ∧
       (b.y : ℝ) ≤ p.2.1 ∧ p.2.1 ≤ (b.y : ℝ) + (b.lyNat : ℝ) ∧
       (b.z : ℝ) ≤ p.2.2 ∧ p.2.2 ≤ (b.z : ℝ) + 1}

/-- Two upright bricks are in contact iff they lie in consecutive height layers (`|z₁ - z₂| = 1`)
and their horizontal footprints overlap in at least one unit square. -/
def Contact (a b : Brick) : Prop :=
  |a.z - b.z| = 1 ∧ (a.footprint ∩ b.footprint).Nonempty

end Brick

/-- A closed axis-aligned real cube `[x₀, x₀ + s] × [y₀, y₀ + s] × [z₀, z₀ + s] ⊆ ℝ³`. -/
def realCube (x₀ y₀ z₀ s : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | x₀ ≤ p.1 ∧ p.1 ≤ x₀ + s ∧
       y₀ ≤ p.2.1 ∧ p.2.1 ≤ y₀ + s ∧
       z₀ ≤ p.2.2 ∧ p.2.2 ≤ z₀ + s}

/-- `B` is an exact tiling of voxel region `V` by pairwise disjoint upright `2 × 4 × 1` bricks. -/
def IsBrickTiling (B : Finset Brick) (V : Finset Voxel) : Prop :=
  (∀ a ∈ B, ∀ b ∈ B, a ≠ b → Disjoint a.cells b.cells) ∧
  B.biUnion Brick.cells = V

/-- `B` is a nonempty assembly whose brick-contact graph is connected. -/
def ConnectedAssembly (B : Finset Brick) : Prop :=
  B.Nonempty ∧
  ∀ a ∈ B, ∀ b ∈ B,
    Relation.ReflTransGen (fun u v => u ∈ B ∧ v ∈ B ∧ Brick.Contact u v) a b

/-- A 2D `2 × 4` rectangle (`orient = false`: `4 × 2`; `orient = true`: `2 × 4`). -/
@[ext]
structure Rect24 where
  x : ℤ
  y : ℤ
  orient : Bool
  deriving DecidableEq, Repr

namespace Rect24

/-- Horizontal X-length (`4` if east–west, `2` if north–south). -/
def lxNat (r : Rect24) : ℕ := if r.orient then 2 else 4

/-- Horizontal Y-length (`2` if east–west, `4` if north–south). -/
def lyNat (r : Rect24) : ℕ := if r.orient then 4 else 2

/-- The `8` unit squares covered by `r` in `ℤ²`. -/
def cells (r : Rect24) : Finset Cell :=
  (Finset.range r.lxNat ×ˢ Finset.range r.lyNat).image
    (fun d => (r.x + (d.1 : ℤ), r.y + (d.2 : ℤ)))

end Rect24

/-- `Q` admits an exact tiling by pairwise disjoint `2 × 4` rectangles (both orientations). -/
def Tileable24 (Q : Finset Cell) : Prop :=
  ∃ T : Finset Rect24,
    (∀ r₁ ∈ T, ∀ r₂ ∈ T, r₁ ≠ r₂ → Disjoint r₁.cells r₂.cells) ∧
    T.biUnion Rect24.cells = Q

/-- A 2D domino (`orient = false`: `2 × 1`; `orient = true`: `1 × 2`). -/
@[ext]
structure Domino where
  x : ℤ
  y : ℤ
  orient : Bool
  deriving DecidableEq, Repr

namespace Domino

/-- The `2` unit squares covered by `d` in `ℤ²`. -/
def cells (d : Domino) : Finset Cell :=
  if d.orient then {(d.x, d.y), (d.x, d.y + 1)} else {(d.x, d.y), (d.x + 1, d.y)}

end Domino

/-- `P` admits an exact tiling by pairwise disjoint dominoes (`1 × 2` or `2 × 1`). -/
def DominoTileable (P : Finset Cell) : Prop :=
  ∃ D : Finset Domino,
    (∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ → Disjoint d₁.cells d₂.cells) ∧
    D.biUnion Domino.cells = P

/-- A 2D `2 × 2` square `[x, x + 2) × [y, y + 2)`. -/
@[ext]
structure Square22 where
  x : ℤ
  y : ℤ
  deriving DecidableEq, Repr

namespace Square22

/-- The `4` unit squares covered by `sq` in `ℤ²`. -/
def cells (sq : Square22) : Finset Cell :=
  {(sq.x, sq.y), (sq.x + 1, sq.y), (sq.x, sq.y + 1), (sq.x + 1, sq.y + 1)}

end Square22

/-- `P` admits an exact tiling by pairwise disjoint `2 × 2` squares. -/
def Square22Tileable (P : Finset Cell) : Prop :=
  ∃ S : Finset Square22,
    (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Disjoint s₁.cells s₂.cells) ∧
    S.biUnion Square22.cells = P

/-- The `s`-fold enlargement of 3D voxel model `M` admits a geometric tiling by upright
`2 × 4 × 1` bricks (without requiring connectivity). -/
def ModelTileableAt (s : ℕ) (M : Finset Voxel) : Prop :=
  ∃ B : Finset Brick, IsBrickTiling B (scaleModel s M)

/-- The minimum positive integer scale `s` at which `M` admits a geometric tiling by upright
`2 × 4 × 1` bricks. -/
noncomputable def minTilingScale (M : Finset Voxel) : ℕ :=
  sInf {s : ℕ | 0 < s ∧ ModelTileableAt s M}


/-- **Theorem 1 (Gans 2026, Fourfold Is Enough):** Every finite face-connected voxel model `M`
of volume `V = M.card` admits an exact fourfold enlargement made from `8 * V` upright
`2 × 4 × 1` LEGO bricks whose brick-contact graph is connected. -/
theorem fourfold_is_enough (M : Finset Voxel) (hM : FaceConnected M) :
    ∃ B : Finset Brick,
      IsBrickTiling B (scaleModel 4 M) ∧ ConnectedAssembly B ∧ B.card = 8 * M.card := by
  sorry

/-- **Theorem 1 Sharpness (Gans 2026):** No positive real enlargement factor `s < 4` works for
every face-connected model: even a single source cube enlarged by `s < 4` cannot contain
a single upright `2 × 4 × 1` brick in `ℝ³`. -/
theorem fourfold_sharp_real (s : ℝ) (hs0 : 0 < s) (hs4 : s < 4) (x₀ y₀ z₀ : ℝ) :
    ¬ ∃ b : Brick, b.realBox ⊆ realCube x₀ y₀ z₀ s := by
  sorry

/-- **Build-Order Corollary (Gans 2026, Section 2):** If a face-connected model `M` is
ground-supported (every occupied column extends without gaps to `z = 0`), then the connected
fourfold assembly `B` sits at `z ≥ 0` and every nonground brick `b ∈ B` (`0 < b.z`) has a
supporting brick `b' ∈ B` immediately below (`b'.z = b.z - 1`) in contact with `b`. -/
theorem fourfold_ground_supported (M : Finset Voxel) (hM : FaceConnected M)
    (hG : GroundSupported M) :
    ∃ B : Finset Brick,
      IsBrickTiling B (scaleModel 4 M) ∧
      ConnectedAssembly B ∧
      B.card = 8 * M.card ∧
      (∀ b ∈ B, 0 ≤ b.z) ∧
      (∀ b ∈ B, 0 < b.z → ∃ b' ∈ B, b'.z = b.z - 1 ∧ Brick.Contact b' b) := by
  sorry

/-- **Scale-2 Characterization (Gans 2026, Section 3):** A doubled 2D footprint `2P` can be
tiled by `2 × 4` rectangles if and only if `P` can be tiled by dominoes. -/
theorem scale_two_iff_domino (P : Finset Cell) :
    Tileable24 (scaleFootprint 2 P) ↔ DominoTileable P := by
  sorry

/-- **Lemma 2 (Gans 2026, Local Checkerboard Obstruction):** If a tripled 2D footprint `3P`
can be tiled by `2 × 4` rectangles, then `P` can be tiled by `2 × 2` squares and hence
by dominoes. -/
theorem scale_three_implies_square22_and_domino (P : Finset Cell) :
    Tileable24 (scaleFootprint 3 P) → Square22Tileable P ∧ DominoTileable P := by
  sorry

/-- **Theorem 3 (Gans 2026, No-Scale-3):** For any finite nonempty voxel model `M`, scale `4`
always works geometrically, scale `2` works iff every horizontal slice is domino-tileable,
scale `3` implies scale `2`, and the minimum positive integer tiling scale lies in `{1, 2, 4}`
(never `3`). -/
theorem min_scale_in_one_two_four (M : Finset Voxel) (hM : M.Nonempty) :
    ModelTileableAt 4 M ∧
    (ModelTileableAt 2 M ↔ ∀ z : ℤ, DominoTileable (slice M z)) ∧
    (ModelTileableAt 3 M → ModelTileableAt 2 M) ∧
    minTilingScale M ∈ ({1, 2, 4} : Finset ℕ) ∧
    minTilingScale M ≠ 3 := by
  sorry

/-- **Attainment of All Three Scales (Gans 2026, Figure 3):** Each value in `{1, 2, 4}` is
realized as the minimum positive integer geometric tiling scale of an explicit finite
face-connected voxel model. -/
theorem min_scale_witnesses_1_2_4 :
    (∃ M₁ : Finset Voxel, FaceConnected M₁ ∧ minTilingScale M₁ = 1) ∧
    (∃ M₂ : Finset Voxel, FaceConnected M₂ ∧ minTilingScale M₂ = 2) ∧
    (∃ M₄ : Finset Voxel, FaceConnected M₄ ∧ minTilingScale M₄ = 4) := by
  sorry

end LegoFourfold
