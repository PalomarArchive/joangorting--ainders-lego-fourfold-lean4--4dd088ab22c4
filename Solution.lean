/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoFourfold.Defs
import LegoFourfold.Fourfold
import LegoFourfold.NoScaleThree

@[expose] public section

namespace LegoFourfold

/-- **Theorem 1 (Gans 2026, Fourfold Is Enough).** -/
theorem fourfold_is_enough (M : Finset Voxel) (hM : FaceConnected M) :
    ∃ B : Finset Brick,
      IsBrickTiling B (scaleModel 4 M) ∧ ConnectedAssembly B ∧ B.card = 8 * M.card :=
  Fourfold.fourfold_is_enough M hM

/-- **Theorem 1 Sharpness (Gans 2026).** -/
theorem fourfold_sharp_real (s : ℝ) (hs0 : 0 < s) (hs4 : s < 4) (x₀ y₀ z₀ : ℝ) :
    ¬ ∃ b : Brick, b.realBox ⊆ realCube x₀ y₀ z₀ s :=
  Fourfold.fourfold_sharp_real s hs0 hs4 x₀ y₀ z₀

/-- **Build-Order Corollary (Gans 2026, Section 2).** -/
theorem fourfold_ground_supported (M : Finset Voxel) (hM : FaceConnected M)
    (hG : GroundSupported M) :
    ∃ B : Finset Brick,
      IsBrickTiling B (scaleModel 4 M) ∧
      ConnectedAssembly B ∧
      B.card = 8 * M.card ∧
      (∀ b ∈ B, 0 ≤ b.z) ∧
      (∀ b ∈ B, 0 < b.z → ∃ b' ∈ B, b'.z = b.z - 1 ∧ Brick.Contact b' b) :=
  Fourfold.fourfold_ground_supported M hM hG

/-- **Scale-2 Characterization (Gans 2026, Section 3).** -/
theorem scale_two_iff_domino (P : Finset Cell) :
    Tileable24 (scaleFootprint 2 P) ↔ DominoTileable P :=
  NoScaleThree.scale_two_iff_domino P

/-- **Lemma 2 (Gans 2026, Local Checkerboard Obstruction).** -/
theorem scale_three_implies_square22_and_domino (P : Finset Cell) :
    Tileable24 (scaleFootprint 3 P) → Square22Tileable P ∧ DominoTileable P :=
  NoScaleThree.scale_three_implies_square22_and_domino P

/-- **Theorem 3 (Gans 2026, No-Scale-3).** -/
theorem min_scale_in_one_two_four (M : Finset Voxel) (hM : M.Nonempty) :
    ModelTileableAt 4 M ∧
    (ModelTileableAt 2 M ↔ ∀ z : ℤ, DominoTileable (slice M z)) ∧
    (ModelTileableAt 3 M → ModelTileableAt 2 M) ∧
    minTilingScale M ∈ ({1, 2, 4} : Finset ℕ) ∧
    minTilingScale M ≠ 3 :=
  NoScaleThree.min_scale_in_one_two_four M hM

/-- **Attainment of All Three Scales (Gans 2026, Figure 3).** -/
theorem min_scale_witnesses_1_2_4 :
    (∃ M₁ : Finset Voxel, FaceConnected M₁ ∧ minTilingScale M₁ = 1) ∧
    (∃ M₂ : Finset Voxel, FaceConnected M₂ ∧ minTilingScale M₂ = 2) ∧
    (∃ M₄ : Finset Voxel, FaceConnected M₄ ∧ minTilingScale M₄ = 4) :=
  NoScaleThree.min_scale_witnesses_1_2_4

end LegoFourfold
