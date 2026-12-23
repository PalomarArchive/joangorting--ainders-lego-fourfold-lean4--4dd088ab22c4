/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoFourfold.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace LegoFourfold.Fourfold

/-! ## Elementary membership and cardinality lemmas -/

lemma mem_brick_footprint {b : Brick} {p : Cell} :
    p ∈ b.footprint ↔
      b.x ≤ p.1 ∧ p.1 < b.x + (b.lxNat : ℤ) ∧
      b.y ≤ p.2 ∧ p.2 < b.y + (b.lyNat : ℤ) := by
  unfold Brick.footprint
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨dx, dy, ⟨hdx, hdy⟩, h⟩
    subst h
    dsimp only
    omega
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    refine ⟨(p.1 - b.x).toNat, (p.2 - b.y).toNat, ⟨by omega, by omega⟩, ?_⟩
    ext <;> dsimp <;> omega

public lemma mem_brick_cells {b : Brick} {q : Voxel} :
    q ∈ b.cells ↔
      b.x ≤ q.1 ∧ q.1 < b.x + (b.lxNat : ℤ) ∧
      b.y ≤ q.2.1 ∧ q.2.1 < b.y + (b.lyNat : ℤ) ∧
      q.2.2 = b.z := by
  unfold Brick.cells
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨dx, dy, ⟨hdx, hdy⟩, h⟩
    subst h
    dsimp only
    omega
  · rintro ⟨hx1, hx2, hy1, hy2, hz⟩
    refine ⟨(q.1 - b.x).toNat, (q.2.1 - b.y).toNat, ⟨by omega, by omega⟩, ?_⟩
    rcases q with ⟨qx, qy, qz⟩
    dsimp at hx1 hx2 hy1 hy2 hz
    ext <;> dsimp <;> omega

public lemma brick_cells_card (b : Brick) : b.cells.card = 8 := by
  unfold Brick.cells
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_range, Finset.card_range]
    unfold Brick.lxNat Brick.lyNat
    cases b.orient <;> decide
  · intro d₁ d₂ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    rcases Prod.mk.inj h2 with ⟨h2, _⟩
    ext <;> omega

/-- Dividing `s * u + r` by `s` recovers `u` whenever `0 ≤ r < s`. -/
public lemma block_ediv {s r : ℕ} (hr : r < s) (u : ℤ) :
    ((s : ℤ) * u + (r : ℤ)) / (s : ℤ) = u := by
  have hsZ : (0 : ℤ) < (s : ℤ) := by omega
  rw [add_comm, Int.add_mul_ediv_left _ _ (ne_of_gt hsZ),
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg r) (by omega), zero_add]

/-- Euclidean decompositions `s * u + r` with `0 ≤ r < s` have a unique quotient `u`. -/
public lemma block_quot_unique {s r₁ r₂ : ℕ} (hr₁ : r₁ < s) (hr₂ : r₂ < s) {u₁ u₂ : ℤ}
    (h : (s : ℤ) * u₁ + (r₁ : ℤ) = (s : ℤ) * u₂ + (r₂ : ℤ)) : u₁ = u₂ := by
  rw [← block_ediv hr₁ u₁, h, block_ediv hr₂ u₂]

public lemma mem_scaleModel {s : ℕ} (hs : 0 < s) {M : Finset Voxel} {q : Voxel} :
    q ∈ scaleModel s M ↔ (q.1 / (s : ℤ), q.2.1 / (s : ℤ), q.2.2 / (s : ℤ)) ∈ M := by
  unfold scaleModel
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  have hsZ : (0 : ℤ) < (s : ℤ) := Int.natCast_pos.mpr hs
  constructor
  · rintro ⟨a, b, c, hM, dx, dy, dz, ⟨⟨hdx, hdy⟩, hdz⟩, hq⟩
    rcases q with ⟨qx, qy, qz⟩
    rcases Prod.mk.inj hq with ⟨h1, h2⟩
    rcases Prod.mk.inj h2 with ⟨h2, h3⟩
    have ha : qx / (s : ℤ) = a := by
      rw [← h1, block_ediv hdx]
    have hb : qy / (s : ℤ) = b := by
      rw [← h2, block_ediv hdy]
    have hc : qz / (s : ℤ) = c := by
      rw [← h3, block_ediv hdz]
    simpa [ha, hb, hc] using hM
  · intro hM
    rcases q with ⟨qx, qy, qz⟩
    refine ⟨qx / (s : ℤ), qy / (s : ℤ), qz / (s : ℤ), hM,
      (qx % (s : ℤ)).toNat, (qy % (s : ℤ)).toNat, (qz % (s : ℤ)).toNat, ?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · have h1 := Int.emod_nonneg qx (ne_of_gt hsZ)
        have h2 := Int.emod_lt_of_pos qx hsZ
        omega
      · have h1 := Int.emod_nonneg qy (ne_of_gt hsZ)
        have h2 := Int.emod_lt_of_pos qy hsZ
        omega
      · have h1 := Int.emod_nonneg qz (ne_of_gt hsZ)
        have h2 := Int.emod_lt_of_pos qz hsZ
        omega
    · have hx1 := Int.emod_nonneg qx (ne_of_gt hsZ)
      have hy1 := Int.emod_nonneg qy (ne_of_gt hsZ)
      have hz1 := Int.emod_nonneg qz (ne_of_gt hsZ)
      have hx := Int.mul_ediv_add_emod qx (s : ℤ)
      have hy := Int.mul_ediv_add_emod qy (s : ℤ)
      have hz := Int.mul_ediv_add_emod qz (s : ℤ)
      ext <;> dsimp <;> omega

lemma card_scaleModel (s : ℕ) (M : Finset Voxel) :
    (scaleModel s M).card = s ^ 3 * M.card := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have h0 : scaleModel 0 M = ∅ := by
      ext q
      simp [scaleModel]
    simp [h0]
  · unfold scaleModel
    rw [Finset.card_biUnion]
    · have hblock : ∀ v ∈ M,
          (((Finset.range s ×ˢ Finset.range s) ×ˢ Finset.range s).image
            (fun d => ((s : ℤ) * v.1 + (d.1.1 : ℤ),
                       (s : ℤ) * v.2.1 + (d.1.2 : ℤ),
                       (s : ℤ) * v.2.2 + (d.2 : ℤ)))).card = s ^ 3 := by
        intro v _
        rw [Finset.card_image_of_injective]
        · simp [Finset.card_product, pow_three, mul_assoc]
        · intro d₁ d₂ h
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          rcases Prod.mk.inj h2 with ⟨h2, h3⟩
          rcases d₁ with ⟨⟨a₁, b₁⟩, c₁⟩
          rcases d₂ with ⟨⟨a₂, b₂⟩, c₂⟩
          dsimp at h1 h2 h3
          ext <;> dsimp <;> omega
      rw [Finset.sum_congr rfl hblock, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro v₁ _ v₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro q hq1 hq2
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists] at hq1 hq2
      rcases hq1 with ⟨dx₁, dy₁, dz₁, ⟨⟨hx₁, hy₁⟩, hz₁⟩, rfl⟩
      rcases hq2 with ⟨dx₂, dy₂, dz₂, ⟨⟨hx₂, hy₂⟩, hz₂⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨e1, e2⟩
      rcases Prod.mk.inj e2 with ⟨e2, e3⟩
      apply hne
      rcases v₁ with ⟨a₁, b₁, c₁⟩
      rcases v₂ with ⟨a₂, b₂, c₂⟩
      dsimp at e1 e2 e3
      exact Prod.ext (block_quot_unique hx₂ hx₁ e1).symm
        (Prod.ext (block_quot_unique hy₂ hy₁ e2).symm (block_quot_unique hz₂ hz₁ e3).symm)

/-! ## Theorem 1 Sharpness (Real scale `s < 4`) -/

public theorem fourfold_sharp_real (s : ℝ) (_hs0 : 0 < s) (hs4 : s < 4) (x₀ y₀ z₀ : ℝ) :
    ¬ ∃ b : Brick, b.realBox ⊆ realCube x₀ y₀ z₀ s := by
  rintro ⟨b, hsub⟩
  have h0 : ((b.x : ℝ), (b.y : ℝ), (b.z : ℝ)) ∈ b.realBox := by
    refine ⟨le_rfl, ?_, le_rfl, ?_, le_rfl, by linarith⟩
    · have : (0 : ℝ) ≤ (b.lxNat : ℝ) := Nat.cast_nonneg _
      linarith
    · have : (0 : ℝ) ≤ (b.lyNat : ℝ) := Nat.cast_nonneg _
      linarith
  have hc0 := hsub h0
  cases ho : b.orient
  · have hlx : (b.lxNat : ℝ) = 4 := by simp [Brick.lxNat, ho]
    have h1 : ((b.x : ℝ) + 4, (b.y : ℝ), (b.z : ℝ)) ∈ b.realBox := by
      refine ⟨by linarith, by rw [hlx], le_rfl, ?_, le_rfl, by linarith⟩
      have : (0 : ℝ) ≤ (b.lyNat : ℝ) := Nat.cast_nonneg _
      linarith
    have hc1 := hsub h1
    dsimp [realCube] at hc0 hc1
    linarith
  · have hly : (b.lyNat : ℝ) = 4 := by simp [Brick.lyNat, ho]
    have h1 : ((b.x : ℝ), (b.y : ℝ) + 4, (b.z : ℝ)) ∈ b.realBox := by
      refine ⟨le_rfl, ?_, by linarith, by rw [hly], le_rfl, by linarith⟩
      have : (0 : ℝ) ≤ (b.lxNat : ℝ) := Nat.cast_nonneg _
      linarith
    have hc1 := hsub h1
    dsimp [realCube] at hc0 hc1
    linarith

/-! ## Explicit 4-Layer Owner-Brick Construction -/

/-- Canonical brick owning fine voxel `q = (px, py, pz)` in the 4-fold enlargement of `M`.
- Layer `pz % 4 = 0`: two east–west (`4 × 2`) bricks per `4 × 4` block.
- Layer `pz % 4 = 1`: two north–south (`2 × 4`) bricks per `4 × 4` block.
- Layer `pz % 4 = 2`: row-bridging staggered strip (end-caps where row terminates,
  pair of east–west `4 × 2` bridges across every occupied east–west source boundary).
- Layer `pz % 4 = 3`: column-bridging staggered strip (rotated 90°). -/
def ownerBrick (M : Finset Voxel) (q : Voxel) : Brick :=
  let a := q.1 / 4
  let rx := q.1 % 4
  let b := q.2.1 / 4
  let ry := q.2.1 % 4
  let c := q.2.2 / 4
  let rz := q.2.2 % 4
  if rz = 0 then
    if ry < 2 then ⟨4 * a, 4 * b, 4 * c, false⟩
    else ⟨4 * a, 4 * b + 2, 4 * c, false⟩
  else if rz = 1 then
    if rx < 2 then ⟨4 * a, 4 * b, 4 * c + 1, true⟩
    else ⟨4 * a + 2, 4 * b, 4 * c + 1, true⟩
  else if rz = 2 then
    if rx < 2 then
      if (a - 1, b, c) ∈ M then
        if ry < 2 then ⟨4 * (a - 1) + 2, 4 * b, 4 * c + 2, false⟩
        else ⟨4 * (a - 1) + 2, 4 * b + 2, 4 * c + 2, false⟩
      else
        ⟨4 * a, 4 * b, 4 * c + 2, true⟩
    else
      if (a + 1, b, c) ∈ M then
        if ry < 2 then ⟨4 * a + 2, 4 * b, 4 * c + 2, false⟩
        else ⟨4 * a + 2, 4 * b + 2, 4 * c + 2, false⟩
      else
        ⟨4 * a + 2, 4 * b, 4 * c + 2, true⟩
  else
    if ry < 2 then
      if (a, b - 1, c) ∈ M then
        if rx < 2 then ⟨4 * a, 4 * (b - 1) + 2, 4 * c + 3, true⟩
        else ⟨4 * a + 2, 4 * (b - 1) + 2, 4 * c + 3, true⟩
      else
        ⟨4 * a, 4 * b, 4 * c + 3, false⟩
    else
      if (a, b + 1, c) ∈ M then
        if rx < 2 then ⟨4 * a, 4 * b + 2, 4 * c + 3, true⟩
        else ⟨4 * a + 2, 4 * b + 2, 4 * c + 3, true⟩
      else
        ⟨4 * a, 4 * b + 2, 4 * c + 3, false⟩

/-- The fourfold brick assembly of `M`: all owner bricks of fine voxels in `scaleModel 4 M`. -/
public def fourfoldBricks (M : Finset Voxel) : Finset Brick :=
  (scaleModel 4 M).image (ownerBrick M)

lemma mem_cells_ownerBrick (M : Finset Voxel) (q : Voxel) :
    q ∈ (ownerBrick M q).cells := by
  rcases q with ⟨qx, qy, qz⟩
  rw [mem_brick_cells]
  unfold ownerBrick
  dsimp only
  split_ifs <;> simp [Brick.lxNat, Brick.lyNat] <;> omega

lemma ownerBrick_z (M : Finset Voxel) (q : Voxel) :
    (ownerBrick M q).z = q.2.2 := by
  have h := (mem_brick_cells.mp (mem_cells_ownerBrick M q)).2.2.2.2
  exact h.symm

lemma ownerBrick_closed (M : Finset Voxel) {p q : Voxel}
    (hp : p ∈ scaleModel 4 M) (hq : q ∈ (ownerBrick M p).cells) :
    q ∈ scaleModel 4 M ∧ ownerBrick M q = ownerBrick M p := by
  rw [mem_scaleModel (by decide : 0 < 4)] at hp ⊢
  rw [mem_brick_cells] at hq
  rcases p with ⟨px, py, pz⟩
  rcases q with ⟨qx, qy, qz⟩
  dsimp only at hp hq ⊢
  unfold ownerBrick at hq ⊢
  dsimp only at hq ⊢
  split_ifs at hq <;>
    simp only [Brick.lxNat, Brick.lyNat, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_ofNat] at hq
  all_goals
    rcases hq with ⟨hx1, hx2, hy1, hy2, hz⟩
  all_goals
    (have hqz : qz / 4 = pz / 4 := by omega)
    (have hrz : qz % 4 = pz % 4 := by omega)
  -- Now handle each branch cleanly: either same source voxel or adjacent occupied bridge voxel
  · -- rz = 0, ry < 2
    have hqx : qx / 4 = px / 4 := by omega
    have hqy : qy / 4 = py / 4 := by omega
    refine ⟨by simpa [hqx, hqy, hqz] using hp, ?_⟩
    simp only [hqx, hqy, hqz, hrz]; split_ifs <;> first | rfl | omega
  · -- rz = 0, ry ≥ 2
    have hqx : qx / 4 = px / 4 := by omega
    have hqy : qy / 4 = py / 4 := by omega
    refine ⟨by simpa [hqx, hqy, hqz] using hp, ?_⟩
    simp only [hqx, hqy, hqz, hrz]; split_ifs <;> first | rfl | omega
  · -- rz = 1, rx < 2
    have hqx : qx / 4 = px / 4 := by omega
    have hqy : qy / 4 = py / 4 := by omega
    refine ⟨by simpa [hqx, hqy, hqz] using hp, ?_⟩
    simp only [hqx, hqy, hqz, hrz]; split_ifs <;> first | rfl | omega
  · -- rz = 1, rx ≥ 2
    have hqx : qx / 4 = px / 4 := by omega
    have hqy : qy / 4 = py / 4 := by omega
    refine ⟨by simpa [hqx, hqy, hqz] using hp, ?_⟩
    simp only [hqx, hqy, hqz, hrz]; split_ifs <;> first | rfl | omega
  · -- rz = 2, rx < 2, (a-1,b,c) ∈ M, ry < 2 (bridge spanning a-1 right half and a left half)
    have hqy : qy / 4 = py / 4 := by omega
    by_cases hleft : qx < 4 * (px / 4)
    · have hqx : qx / 4 = px / 4 - 1 := by omega
      have hrx : ¬ qx % 4 < 2 := by omega
      have hry : qy % 4 < 2 := by omega
      refine ⟨by simpa [hqx, hqy, hqz] using ‹(px / 4 - 1, py / 4, pz / 4) ∈ M›, ?_⟩
      have hnext : (qx / 4 + 1, qy / 4, qz / 4) ∈ M := by
        have : qx / 4 + 1 = px / 4 := by omega
        simpa [this, hqy, hqz] using hp
      simp only [hrz, hrx, hry, hnext, ↓reduceIte]
      split_ifs
      ext <;> dsimp <;> omega
    · have hqx : qx / 4 = px / 4 := by omega
      have hrx : qx % 4 < 2 := by omega
      have hry : qy % 4 < 2 := by omega
      refine ⟨by simpa [hqx, hqy, hqz] using hp, ?_⟩
      simp only [hqx, hqy, hqz, hrz, hrx, hry, ‹(px / 4 - 1, py / 4, pz / 4) ∈ M›, ↓reduceIte]
      split_ifs
      rfl
  · -- rz = 2, rx < 2, (a-1,b,c) ∈ M, ry ≥ 2
    have hqy : qy / 4 = py / 4 := by omega
    by_cases hleft : qx < 4 * (px / 4)
    · have hqx : qx / 4 = px / 4 - 1 := by omega
      have hrx : ¬ qx % 4 < 2 := by omega
      have hry : ¬ qy % 4 < 2 := by omega
      refine ⟨by simpa [hqx, hqy, hqz] using ‹(px / 4 - 1, py / 4, pz / 4) ∈ M›, ?_⟩
      have hnext : (qx / 4 + 1, qy / 4, qz / 4) ∈ M := by
        have : qx / 4 + 1 = px / 4 := by omega
        simpa [this, hqy, hqz] using hp
      simp only [hrz, hrx, hry, hnext, ↓reduceIte]
      split_ifs
      ext <;> dsimp <;> omega
    · have hqx : qx / 4 = px / 4 := by omega
      have hrx : qx % 4 < 2 := by omega
      have hry : ¬ qy % 4 < 2 := by omega
      refine ⟨by simpa [hqx, hqy, hqz] using hp, ?_⟩
      simp only [hqx, hqy, hqz, hrz, hrx, hry, ‹(px / 4 - 1, py / 4, pz / 4) ∈ M›, ↓reduceIte]
      split_ifs
      rfl
  · -- rz = 2, rx < 2, (a-1,b,c) ∉ M (left end-cap)
    have hqx : qx / 4 = px / 4 := by omega
    have hqy : qy / 4 = py / 4 := by omega
    refine ⟨by simpa [hqx, hqy, hqz] using hp, ?_⟩
    simp only [hqx, hqy, hqz, hrz, ‹(px / 4 - 1, py / 4, pz / 4) ∉ M›, ↓reduceIte]
    split_ifs <;> first | rfl | omega
  · -- rz = 2, rx ≥ 2, (a+1,b,c) ∈ M, ry < 2 (bridge spanning a right half and a+1 left half)
    have hqy : qy / 4 = py / 4 := by omega
    by_cases hright : qx < 4 * (px / 4) + 4
    · have hqx : qx / 4 = px / 4 := by omega
      have hrx : ¬ qx % 4 < 2 := by omega
      have hry : qy % 4 < 2 := by omega
      refine ⟨by simpa [hqx, hqy, hqz] using hp, ?_⟩
      simp only [hqx, hqy, hqz, hrz, hrx, hry, ‹(px / 4 + 1, py / 4, pz / 4) ∈ M›, ↓reduceIte]
      split_ifs
      rfl
    · have hqx : qx / 4 = px / 4 + 1 := by omega
      have hrx : qx % 4 < 2 := by omega
      have hry : qy % 4 < 2 := by omega
      refine ⟨by simpa [hqx, hqy, hqz] using ‹(px / 4 + 1, py / 4, pz / 4) ∈ M›, ?_⟩
      have hprev : (qx / 4 - 1, qy / 4, qz / 4) ∈ M := by
        have : qx / 4 - 1 = px / 4 := by omega
        simpa [this, hqy, hqz] using hp
      simp only [hrz, hrx, hry, hprev, ↓reduceIte]
      split_ifs
      ext <;> dsimp <;> omega
  · -- rz = 2, rx ≥ 2, (a+1,b,c) ∈ M, ry ≥ 2
    have hqy : qy / 4 = py / 4 := by omega
    by_cases hright : qx < 4 * (px / 4) + 4
    · have hqx : qx / 4 = px / 4 := by omega
      have hrx : ¬ qx % 4 < 2 := by omega
      have hry : ¬ qy % 4 < 2 := by omega
      refine ⟨by simpa [hqx, hqy, hqz] using hp, ?_⟩
      simp only [hqx, hqy, hqz, hrz, hrx, hry, ‹(px / 4 + 1, py / 4, pz / 4) ∈ M›, ↓reduceIte]
      split_ifs
      rfl
    · have hqx : qx / 4 = px / 4 + 1 := by omega
      have hrx : qx % 4 < 2 := by omega
      have hry : ¬ qy % 4 < 2 := by omega
      refine ⟨by simpa [hqx, hqy, hqz] using ‹(px / 4 + 1, py / 4, pz / 4) ∈ M›, ?_⟩
      have hprev : (qx / 4 - 1, qy / 4, qz / 4) ∈ M := by
        have : qx / 4 - 1 = px / 4 := by omega
        simpa [this, hqy, hqz] using hp
      simp only [hrz, hrx, hry, hprev, ↓reduceIte]
      split_ifs
      ext <;> dsimp <;> omega
  · -- rz = 2, rx ≥ 2, (a+1,b,c) ∉ M (right end-cap)
    have hqx : qx / 4 = px / 4 := by omega
    have hqy : qy / 4 = py / 4 := by omega
    refine ⟨by simpa [hqx, hqy, hqz] using hp, ?_⟩
    simp only [hqx, hqy, hqz, hrz, ‹(px / 4 + 1, py / 4, pz / 4) ∉ M›, ↓reduceIte]
    split_ifs <;> first | rfl | omega
  · -- rz = 3, ry < 2, (a,b-1,c) ∈ M, rx < 2 (column bridge)
    have hqx : qx / 4 = px / 4 := by omega
    by_cases hbot : qy < 4 * (py / 4)
    · have hqy : qy / 4 = py / 4 - 1 := by omega
      have hry : ¬ qy % 4 < 2 := by omega
      have hrx : qx % 4 < 2 := by omega
      refine ⟨by simpa [hqx, hqy, hqz] using ‹(px / 4, py / 4 - 1, pz / 4) ∈ M›, ?_⟩
      have hnext : (qx / 4, qy / 4 + 1, qz / 4) ∈ M := by
        have : qy / 4 + 1 = py / 4 := by omega
        simpa [hqx, this, hqz] using hp
      simp only [hrz, hrx, hry, hnext, ↓reduceIte]
      split_ifs
      ext <;> dsimp <;> omega
    · have hqy : qy / 4 = py / 4 := by omega
      have hry : qy % 4 < 2 := by omega
      have hrx : qx % 4 < 2 := by omega
      refine ⟨by simpa [hqx, hqy, hqz] using hp, ?_⟩
      simp only [hqx, hqy, hqz, hrz, hrx, hry, ‹(px / 4, py / 4 - 1, pz / 4) ∈ M›, ↓reduceIte]
      split_ifs
      rfl
  · -- rz = 3, ry < 2, (a,b-1,c) ∈ M, rx ≥ 2
    have hqx : qx / 4 = px / 4 := by omega
    by_cases hbot : qy < 4 * (py / 4)
    · have hqy : qy / 4 = py / 4 - 1 := by omega
      have hry : ¬ qy % 4 < 2 := by omega
      have hrx : ¬ qx % 4 < 2 := by omega
      refine ⟨by simpa [hqx, hqy, hqz] using ‹(px / 4, py / 4 - 1, pz / 4) ∈ M›, ?_⟩
      have hnext : (qx / 4, qy / 4 + 1, qz / 4) ∈ M := by
        have : qy / 4 + 1 = py / 4 := by omega
        simpa [hqx, this, hqz] using hp
      simp only [hrz, hrx, hry, hnext, ↓reduceIte]
      split_ifs
      ext <;> dsimp <;> omega
    · have hqy : qy / 4 = py / 4 := by omega
      have hry : qy % 4 < 2 := by omega
      have hrx : ¬ qx % 4 < 2 := by omega
      refine ⟨by simpa [hqx, hqy, hqz] using hp, ?_⟩
      simp only [hqx, hqy, hqz, hrz, hrx, hry, ‹(px / 4, py / 4 - 1, pz / 4) ∈ M›, ↓reduceIte]
      split_ifs
      rfl
  · -- rz = 3, ry < 2, (a,b-1,c) ∉ M (bottom end-cap)
    have hqx : qx / 4 = px / 4 := by omega
    have hqy : qy / 4 = py / 4 := by omega
    refine ⟨by simpa [hqx, hqy, hqz] using hp, ?_⟩
    simp only [hqx, hqy, hqz, hrz, ‹(px / 4, py / 4 - 1, pz / 4) ∉ M›, ↓reduceIte]
    split_ifs <;> first | rfl | omega
  · -- rz = 3, ry ≥ 2, (a,b+1,c) ∈ M, rx < 2 (column bridge)
    have hqx : qx / 4 = px / 4 := by omega
    by_cases htop : qy < 4 * (py / 4) + 4
    · have hqy : qy / 4 = py / 4 := by omega
      have hry : ¬ qy % 4 < 2 := by omega
      have hrx : qx % 4 < 2 := by omega
      refine ⟨by simpa [hqx, hqy, hqz] using hp, ?_⟩
      simp only [hqx, hqy, hqz, hrz, hrx, hry, ‹(px / 4, py / 4 + 1, pz / 4) ∈ M›, ↓reduceIte]
      split_ifs
      rfl
    · have hqy : qy / 4 = py / 4 + 1 := by omega
      have hry : qy % 4 < 2 := by omega
      have hrx : qx % 4 < 2 := by omega
      refine ⟨by simpa [hqx, hqy, hqz] using ‹(px / 4, py / 4 + 1, pz / 4) ∈ M›, ?_⟩
      have hprev : (qx / 4, qy / 4 - 1, qz / 4) ∈ M := by
        have : qy / 4 - 1 = py / 4 := by omega
        simpa [hqx, this, hqz] using hp
      simp only [hrz, hrx, hry, hprev, ↓reduceIte]
      split_ifs
      ext <;> dsimp <;> omega
  · -- rz = 3, ry ≥ 2, (a,b+1,c) ∈ M, rx ≥ 2
    have hqx : qx / 4 = px / 4 := by omega
    by_cases htop : qy < 4 * (py / 4) + 4
    · have hqy : qy / 4 = py / 4 := by omega
      have hry : ¬ qy % 4 < 2 := by omega
      have hrx : ¬ qx % 4 < 2 := by omega
      refine ⟨by simpa [hqx, hqy, hqz] using hp, ?_⟩
      simp only [hqx, hqy, hqz, hrz, hrx, hry, ‹(px / 4, py / 4 + 1, pz / 4) ∈ M›, ↓reduceIte]
      split_ifs
      rfl
    · have hqy : qy / 4 = py / 4 + 1 := by omega
      have hry : qy % 4 < 2 := by omega
      have hrx : ¬ qx % 4 < 2 := by omega
      refine ⟨by simpa [hqx, hqy, hqz] using ‹(px / 4, py / 4 + 1, pz / 4) ∈ M›, ?_⟩
      have hprev : (qx / 4, qy / 4 - 1, qz / 4) ∈ M := by
        have : qy / 4 - 1 = py / 4 := by omega
        simpa [hqx, this, hqz] using hp
      simp only [hrz, hrx, hry, hprev, ↓reduceIte]
      split_ifs
      ext <;> dsimp <;> omega
  · -- rz = 3, ry ≥ 2, (a,b+1,c) ∉ M (top end-cap)
    have hqx : qx / 4 = px / 4 := by omega
    have hqy : qy / 4 = py / 4 := by omega
    refine ⟨by simpa [hqx, hqy, hqz] using hp, ?_⟩
    simp only [hqx, hqy, hqz, hrz, ‹(px / 4, py / 4 + 1, pz / 4) ∉ M›, ↓reduceIte]
    split_ifs <;> first | rfl | omega

public lemma fourfoldBricks_isTiling (M : Finset Voxel) :
    IsBrickTiling (fourfoldBricks M) (scaleModel 4 M) := by
  constructor
  · intro b₁ hb₁ b₂ hb₂ hne
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [fourfoldBricks, Finset.mem_image] at hb₁ hb₂
    rcases hb₁ with ⟨p₁, hp₁, rfl⟩
    rcases hb₂ with ⟨p₂, hp₂, rfl⟩
    have e1 := (ownerBrick_closed M hp₁ hq1).2
    have e2 := (ownerBrick_closed M hp₂ hq2).2
    exact hne (e1.symm.trans e2)
  · ext q
    simp only [Finset.mem_biUnion, fourfoldBricks, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hq⟩
      exact (ownerBrick_closed M hp hq).1
    · intro hq
      exact ⟨ownerBrick M q, ⟨q, hq, rfl⟩, mem_cells_ownerBrick M q⟩

lemma fourfoldBricks_card (M : Finset Voxel) :
    (fourfoldBricks M).card = 8 * M.card := by
  have ht := fourfoldBricks_isTiling M
  have h1 : ((fourfoldBricks M).biUnion Brick.cells).card = (fourfoldBricks M).card * 8 := by
    rw [Finset.card_biUnion]
    · simp [brick_cells_card]
    · intro a ha b hb hne
      exact ht.1 a ha b hb hne
  have h2 : ((fourfoldBricks M).biUnion Brick.cells).card = 64 * M.card := by
    rw [ht.2, card_scaleModel]
    norm_num
  omega

/-! ## Connectivity of the Fourfold Assembly -/

private abbrev BStep (B : Finset Brick) (u v : Brick) : Prop :=
  u ∈ B ∧ v ∈ B ∧ Brick.Contact u v

lemma contact_symm {a b : Brick} (h : Brick.Contact a b) : Brick.Contact b a := by
  refine ⟨?_, ?_⟩
  · have := h.1; rw [abs_sub_comm]; exact this
  · rw [Finset.inter_comm]; exact h.2

lemma bstep_symm {B : Finset Brick} {u v : Brick} (h : BStep B u v) : BStep B v u :=
  ⟨h.2.1, h.1, contact_symm h.2.2⟩

lemma bpath_symm {B : Finset Brick} {u v : Brick}
    (h : Relation.ReflTransGen (BStep B) u v) :
    Relation.ReflTransGen (BStep B) v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.trans (.single (bstep_symm hstep)) ih

lemma ownerBrick_contact_vertical (M : Finset Voxel) {x y z z' : ℤ}
    (h1 : (x, y, z) ∈ scaleModel 4 M) (h2 : (x, y, z') ∈ scaleModel 4 M)
    (hz : z' = z + 1 := by omega) :
    BStep (fourfoldBricks M) (ownerBrick M (x, y, z)) (ownerBrick M (x, y, z')) := by
  subst hz
  refine ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2, ?_, ?_⟩
  · rw [ownerBrick_z, ownerBrick_z]; norm_num
  · refine ⟨(x, y), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · have hc := mem_brick_cells.mp (mem_cells_ownerBrick M (x, y, z))
      exact mem_brick_footprint.mpr ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
    · have hc := mem_brick_cells.mp (mem_cells_ownerBrick M (x, y, z + 1))
      exact mem_brick_footprint.mpr ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩

/-- Canonical anchor brick of source cube `c`: the bottom-front EW brick in layer 0. -/
def anchor (M : Finset Voxel) (c : Voxel) : Brick :=
  ownerBrick M (4 * c.1, 4 * c.2.1, 4 * c.2.2)

lemma scaleModel_of_mem {M : Finset Voxel} {a b c : ℤ} (hM : (a, b, c) ∈ M)
    {rx ry rz : ℤ} (hrx : 0 ≤ rx ∧ rx < 4) (hry : 0 ≤ ry ∧ ry < 4) (hrz : 0 ≤ rz ∧ rz < 4) :
    (4 * a + rx, 4 * b + ry, 4 * c + rz) ∈ scaleModel 4 M := by
  rw [mem_scaleModel (by decide : 0 < 4)]
  have hx : (4 * a + rx) / 4 = a := by omega
  have hy : (4 * b + ry) / 4 = b := by omega
  have hz : (4 * c + rz) / 4 = c := by omega
  simpa [hx, hy, hz] using hM

lemma ownerBrick_layer1_eq_y0 (M : Finset Voxel) (a b c rx ry : ℤ)
    (hrx : 0 ≤ rx ∧ rx < 4) (hry : 0 ≤ ry ∧ ry < 4) :
    ownerBrick M (4 * a + rx, 4 * b + ry, 4 * c + 1) =
    ownerBrick M (4 * a + rx, 4 * b, 4 * c + 1) := by
  unfold ownerBrick
  dsimp only
  have hx : (4 * a + rx) / 4 = a := by omega
  have hy : (4 * b + ry) / 4 = b := by omega
  have hy0 : (4 * b) / 4 = b := by omega
  have hz : (4 * c + 1) / 4 = c := by omega
  have hrz : (4 * c + 1) % 4 = 1 := by omega
  simp only [hx, hy, hy0, hz, hrz]
  split_ifs <;> first | rfl | omega

lemma ownerBrick_layer0_eq_x0 (M : Finset Voxel) (a b c rx : ℤ)
    (hrx : 0 ≤ rx ∧ rx < 4) :
    ownerBrick M (4 * a + rx, 4 * b, 4 * c) = anchor M (a, b, c) := by
  unfold anchor ownerBrick
  dsimp only
  have hx : (4 * a + rx) / 4 = a := by omega
  have hx0 : (4 * a) / 4 = a := by omega
  have hy0 : (4 * b) / 4 = b := by omega
  have hry0 : (4 * b) % 4 = 0 := by omega
  have hz0 : (4 * c) / 4 = c := by omega
  have hrz0 : (4 * c) % 4 = 0 := by omega
  simp only [hx, hx0, hy0, hry0, hz0, hrz0]
  split_ifs <;> rfl

/-- Every fine voxel inside source block `c ∈ M` has its owner brick connected to `anchor M c`. -/
lemma ownerBrick_connects_anchor (M : Finset Voxel) {q : Voxel} (hq : q ∈ scaleModel 4 M) :
    Relation.ReflTransGen (BStep (fourfoldBricks M))
      (ownerBrick M q) (anchor M (q.1 / 4, q.2.1 / 4, q.2.2 / 4)) := by
  rcases q with ⟨qx, qy, qz⟩
  set a := qx / 4
  set b := qy / 4
  set c := qz / 4
  set rx := qx % 4
  set ry := qy % 4
  set rz := qz % 4
  have hM : (a, b, c) ∈ M := (mem_scaleModel (by decide : 0 < 4)).mp hq
  have hrx : 0 ≤ rx ∧ rx < 4 := ⟨by omega, by omega⟩
  have hry : 0 ≤ ry ∧ ry < 4 := ⟨by omega, by omega⟩
  have hqx : qx = 4 * a + rx := by omega
  have hqy : qy = 4 * b + ry := by omega
  have hqz : qz = 4 * c + rz := by omega
  have hm0 : (4 * a + rx, 4 * b + ry, 4 * c) ∈ scaleModel 4 M := by
    simpa using scaleModel_of_mem hM hrx hry (rz := 0) (by decide)
  have hm1 : (4 * a + rx, 4 * b + ry, 4 * c + 1) ∈ scaleModel 4 M :=
    scaleModel_of_mem hM hrx hry ⟨by omega, by omega⟩
  have hm2 : (4 * a + rx, 4 * b + ry, 4 * c + 2) ∈ scaleModel 4 M :=
    scaleModel_of_mem hM hrx hry ⟨by omega, by omega⟩
  have hm3 : (4 * a + rx, 4 * b + ry, 4 * c + 3) ∈ scaleModel 4 M :=
    scaleModel_of_mem hM hrx hry ⟨by omega, by omega⟩
  have hm1_y0 : (4 * a + rx, 4 * b, 4 * c + 1) ∈ scaleModel 4 M := by
    simpa using scaleModel_of_mem hM hrx (ry := 0) (rz := 1) (by decide) (by decide)
  have hm0_y0 : (4 * a + rx, 4 * b, 4 * c) ∈ scaleModel 4 M := by
    simpa using scaleModel_of_mem hM hrx (ry := 0) (rz := 0) (by decide) (by decide)
  -- Layer 1 connects to anchor (via y = 4*b down to layer 0)
  have h1_to_anc : Relation.ReflTransGen (BStep (fourfoldBricks M))
      (ownerBrick M (4 * a + rx, 4 * b + ry, 4 * c + 1)) (anchor M (a, b, c)) := by
    rw [ownerBrick_layer1_eq_y0 M a b c rx ry hrx hry,
        ← ownerBrick_layer0_eq_x0 M a b c rx hrx]
    exact .single (bstep_symm (ownerBrick_contact_vertical M hm0_y0 hm1_y0))
  have hrz_cases : rz = 0 ∨ rz = 1 ∨ rz = 2 ∨ rz = 3 := by omega
  rw [hqx, hqy, hqz]
  rcases hrz_cases with h0 | h1 | h2 | h3
  · rw [h0, add_zero]
    exact Relation.ReflTransGen.trans (.single (ownerBrick_contact_vertical M hm0 hm1)) h1_to_anc
  · rw [h1]; exact h1_to_anc
  · rw [h2]
    have h21 := bstep_symm (ownerBrick_contact_vertical M hm1 hm2)
    exact Relation.ReflTransGen.trans (.single h21) h1_to_anc
  · rw [h3]
    have h32 := bstep_symm (ownerBrick_contact_vertical M hm2 hm3)
    have h21 := bstep_symm (ownerBrick_contact_vertical M hm1 hm2)
    exact Relation.ReflTransGen.trans (.single h32) (Relation.ReflTransGen.trans (.single h21) h1_to_anc)

/-- A face-adjacent pair differs by one unit step along exactly one coordinate axis. -/
lemma faceAdj_cases {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ} (h : FaceAdj (a₁, b₁, c₁) (a₂, b₂, c₂)) :
    (a₂ = a₁ + 1 ∧ b₂ = b₁ ∧ c₂ = c₁) ∨ (a₁ = a₂ + 1 ∧ b₂ = b₁ ∧ c₂ = c₁) ∨
    (a₂ = a₁ ∧ b₂ = b₁ + 1 ∧ c₂ = c₁) ∨ (a₂ = a₁ ∧ b₁ = b₂ + 1 ∧ c₂ = c₁) ∨
    (a₂ = a₁ ∧ b₂ = b₁ ∧ c₂ = c₁ + 1) ∨ (a₂ = a₁ ∧ b₂ = b₁ ∧ c₁ = c₂ + 1) := by
  have h' : |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| = 1 := h
  have ha := abs_nonneg (a₁ - a₂)
  have hb := abs_nonneg (b₁ - b₂)
  have hc := abs_nonneg (c₁ - c₂)
  have hsplit : (|a₁ - a₂| = 1 ∧ |b₁ - b₂| = 0 ∧ |c₁ - c₂| = 0) ∨
      (|a₁ - a₂| = 0 ∧ |b₁ - b₂| = 1 ∧ |c₁ - c₂| = 0) ∨
      (|a₁ - a₂| = 0 ∧ |b₁ - b₂| = 0 ∧ |c₁ - c₂| = 1) := by
    generalize |a₁ - a₂| = x at *
    generalize |b₁ - b₂| = y at *
    generalize |c₁ - c₂| = z at *
    omega
  simp only [abs_eq (zero_le_one' ℤ), abs_eq_zero] at hsplit
  rcases hsplit with ⟨h1 | h1, h2, h3⟩ | ⟨h1, h2 | h2, h3⟩ | ⟨h1, h2, h3 | h3⟩
  · exact .inr (.inl ⟨by omega, by omega, by omega⟩)
  · exact .inl ⟨by omega, by omega, by omega⟩
  · exact .inr (.inr (.inr (.inl ⟨by omega, by omega, by omega⟩)))
  · exact .inr (.inr (.inl ⟨by omega, by omega, by omega⟩))
  · exact .inr (.inr (.inr (.inr (.inr ⟨by omega, by omega, by omega⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, by omega⟩))))

/-- Adjacent source cubes `c₁, c₂ ∈ M` have their canonical anchors connected in `fourfoldBricks M`. -/
lemma anchor_connects_adj (M : Finset Voxel) {u v : Voxel}
    (hu : u ∈ M) (hv : v ∈ M) (hadj : FaceAdj u v) :
    Relation.ReflTransGen (BStep (fourfoldBricks M)) (anchor M u) (anchor M v) := by
  -- Helper for positive-step cases in each of the 3 coordinate directions
  have hX : ∀ {a b c : ℤ}, (a, b, c) ∈ M → (a + 1, b, c) ∈ M →
      Relation.ReflTransGen (BStep (fourfoldBricks M)) (anchor M (a, b, c)) (anchor M (a + 1, b, c)) := by
    intro a b c h1 h2
    have hp1 : (4 * a + 3, 4 * b, 4 * c + 2) ∈ scaleModel 4 M := by
      simpa using scaleModel_of_mem h1 (rx := 3) (ry := 0) (rz := 2)
          (by decide) (by decide) (by decide)
    have hp2 : (4 * (a + 1), 4 * b, 4 * c + 2) ∈ scaleModel 4 M := by
      simpa using scaleModel_of_mem h2 (rx := 0) (ry := 0) (rz := 2)
          (by decide) (by decide) (by decide)
    have heq : ownerBrick M (4 * a + 3, 4 * b, 4 * c + 2) =
               ownerBrick M (4 * (a + 1), 4 * b, 4 * c + 2) := by
      unfold ownerBrick
      dsimp only
      have ha1 : (4 * a + 3) / 4 = a := by omega
      have hr1 : (4 * a + 3) % 4 = 3 := by omega
      have ha2 : (4 * (a + 1)) / 4 = a + 1 := by omega
      have hr2 : (4 * (a + 1)) % 4 = 0 := by omega
      have hb : (4 * b) / 4 = b := by omega
      have hrb : (4 * b) % 4 = 0 := by omega
      have hc : (4 * c + 2) / 4 = c := by omega
      have hrc : (4 * c + 2) % 4 = 2 := by omega
      have h1' : (a + 1 - 1, b, c) ∈ M := by simpa using h1
      simp only [ha1, hr1, ha2, hr2, hb, hrb, hc, hrc, h2, h1', ↓reduceIte]
      split_ifs <;> first | omega | (congr 1; omega)
    have c1 := ownerBrick_connects_anchor M hp1
    have c2 := ownerBrick_connects_anchor M hp2
    have hq1 : ((4 * a + 3) / 4, (4 * b) / 4, (4 * c + 2) / 4) = (a, b, c) := by
      ext <;> dsimp <;> omega
    have hq2 : ((4 * (a + 1)) / 4, (4 * b) / 4, (4 * c + 2) / 4) = (a + 1, b, c) := by
      ext <;> dsimp <;> omega
    rw [hq1] at c1
    rw [hq2, ← heq] at c2
    exact Relation.ReflTransGen.trans (bpath_symm c1) c2
  have hY : ∀ {a b c : ℤ}, (a, b, c) ∈ M → (a, b + 1, c) ∈ M →
      Relation.ReflTransGen (BStep (fourfoldBricks M)) (anchor M (a, b, c)) (anchor M (a, b + 1, c)) := by
    intro a b c h1 h2
    have hp1 : (4 * a, 4 * b + 3, 4 * c + 3) ∈ scaleModel 4 M := by
      simpa using scaleModel_of_mem h1 (rx := 0) (ry := 3) (rz := 3)
          (by decide) (by decide) (by decide)
    have hp2 : (4 * a, 4 * (b + 1), 4 * c + 3) ∈ scaleModel 4 M := by
      simpa using scaleModel_of_mem h2 (rx := 0) (ry := 0) (rz := 3)
          (by decide) (by decide) (by decide)
    have heq : ownerBrick M (4 * a, 4 * b + 3, 4 * c + 3) =
               ownerBrick M (4 * a, 4 * (b + 1), 4 * c + 3) := by
      unfold ownerBrick
      dsimp only
      have ha : (4 * a) / 4 = a := by omega
      have hra : (4 * a) % 4 = 0 := by omega
      have hb1 : (4 * b + 3) / 4 = b := by omega
      have hrb1 : (4 * b + 3) % 4 = 3 := by omega
      have hb2 : (4 * (b + 1)) / 4 = b + 1 := by omega
      have hrb2 : (4 * (b + 1)) % 4 = 0 := by omega
      have hc : (4 * c + 3) / 4 = c := by omega
      have hrc : (4 * c + 3) % 4 = 3 := by omega
      have h1' : (a, b + 1 - 1, c) ∈ M := by simpa using h1
      simp only [ha, hra, hb1, hrb1, hb2, hrb2, hc, hrc, h2, h1', ↓reduceIte]
      split_ifs <;> first | omega | (congr 1; omega)
    have c1 := ownerBrick_connects_anchor M hp1
    have c2 := ownerBrick_connects_anchor M hp2
    have hq1 : ((4 * a) / 4, (4 * b + 3) / 4, (4 * c + 3) / 4) = (a, b, c) := by
      ext <;> dsimp <;> omega
    have hq2 : ((4 * a) / 4, (4 * (b + 1)) / 4, (4 * c + 3) / 4) = (a, b + 1, c) := by
      ext <;> dsimp <;> omega
    rw [hq1] at c1
    rw [hq2, ← heq] at c2
    exact Relation.ReflTransGen.trans (bpath_symm c1) c2
  have hZ : ∀ {a b c : ℤ}, (a, b, c) ∈ M → (a, b, c + 1) ∈ M →
      Relation.ReflTransGen (BStep (fourfoldBricks M)) (anchor M (a, b, c)) (anchor M (a, b, c + 1)) := by
    intro a b c h1 h2
    have hp1 : (4 * a, 4 * b, 4 * c + 3) ∈ scaleModel 4 M := by
      simpa using scaleModel_of_mem h1 (rx := 0) (ry := 0) (rz := 3)
          (by decide) (by decide) (by decide)
    have hp2 : (4 * a, 4 * b, 4 * c + 3 + 1) ∈ scaleModel 4 M := by
      have : 4 * c + 3 + 1 = 4 * (c + 1) := by omega
      rw [this]
      simpa using scaleModel_of_mem h2 (rx := 0) (ry := 0) (rz := 0)
          (by decide) (by decide) (by decide)
    have c1 := ownerBrick_connects_anchor M hp1
    have hq1 : ((4 * a) / 4, (4 * b) / 4, (4 * c + 3) / 4) = (a, b, c) := by
      ext <;> dsimp <;> omega
    rw [hq1] at c1
    have hstep := ownerBrick_contact_vertical M hp1 hp2
    have hanc2 : ownerBrick M (4 * a, 4 * b, 4 * c + 3 + 1) = anchor M (a, b, c + 1) := by
      have hc : 4 * c + 3 + 1 = 4 * (c + 1) := by omega
      rw [hc]
      rfl
    rw [hanc2] at hstep
    exact Relation.ReflTransGen.trans (bpath_symm c1) (.single hstep)
  rcases u with ⟨a₁, b₁, c₁⟩
  rcases v with ⟨a₂, b₂, c₂⟩
  have hcases := faceAdj_cases hadj
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hX hu hv
  · exact bpath_symm (hX hv hu)
  · exact hY hu hv
  · exact bpath_symm (hY hv hu)
  · exact hZ hu hv
  · exact bpath_symm (hZ hv hu)

lemma fourfoldBricks_connected (M : Finset Voxel) (hM : FaceConnected M) :
    ConnectedAssembly (fourfoldBricks M) := by
  constructor
  · rcases hM.1 with ⟨⟨a, b, c⟩, hc⟩
    refine ⟨anchor M (a, b, c), Finset.mem_image_of_mem _ ?_⟩
    simpa using scaleModel_of_mem hc (rx := 0) (ry := 0) (rz := 0)
          (by decide) (by decide) (by decide)
  · intro b₁ hb₁ b₂ hb₂
    simp only [fourfoldBricks, Finset.mem_image] at hb₁ hb₂
    rcases hb₁ with ⟨p₁, hp₁, rfl⟩
    rcases hb₂ with ⟨p₂, hp₂, rfl⟩
    set u := (p₁.1 / 4, p₁.2.1 / 4, p₁.2.2 / 4)
    set v := (p₂.1 / 4, p₂.2.1 / 4, p₂.2.2 / 4)
    have hu : u ∈ M := (mem_scaleModel (by decide : 0 < 4)).mp hp₁
    have hv : v ∈ M := (mem_scaleModel (by decide : 0 < 4)).mp hp₂
    have hpath : ∀ w, Relation.ReflTransGen (fun a b => a ∈ M ∧ b ∈ M ∧ FaceAdj a b) u w →
        Relation.ReflTransGen (BStep (fourfoldBricks M)) (anchor M u) (anchor M w) := by
      intro w hw
      induction hw with
      | refl => exact .refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.trans ih (anchor_connects_adj M hstep.1 hstep.2.1 hstep.2.2)
    have hanc := hpath v (hM.2 u hu v hv)
    exact Relation.ReflTransGen.trans (ownerBrick_connects_anchor M hp₁)
      (Relation.ReflTransGen.trans hanc (bpath_symm (ownerBrick_connects_anchor M hp₂)))

/-! ## Theorem 1 and Ground-Supported Build-Order Corollary -/

public theorem fourfold_is_enough (M : Finset Voxel) (hM : FaceConnected M) :
    ∃ B : Finset Brick,
      IsBrickTiling B (scaleModel 4 M) ∧ ConnectedAssembly B ∧ B.card = 8 * M.card :=
  ⟨fourfoldBricks M, fourfoldBricks_isTiling M, fourfoldBricks_connected M hM,
   fourfoldBricks_card M⟩

public theorem fourfold_ground_supported (M : Finset Voxel) (hM : FaceConnected M)
    (hG : GroundSupported M) :
    ∃ B : Finset Brick,
      IsBrickTiling B (scaleModel 4 M) ∧
      ConnectedAssembly B ∧
      B.card = 8 * M.card ∧
      (∀ b ∈ B, 0 ≤ b.z) ∧
      (∀ b ∈ B, 0 < b.z → ∃ b' ∈ B, b'.z = b.z - 1 ∧ Brick.Contact b' b) := by
  refine ⟨fourfoldBricks M, fourfoldBricks_isTiling M, fourfoldBricks_connected M hM,
    fourfoldBricks_card M, ?_, ?_⟩
  · intro b hb
    simp only [fourfoldBricks, Finset.mem_image] at hb
    rcases hb with ⟨p, hp, rfl⟩
    rw [ownerBrick_z]
    have hpM : (p.1 / 4, p.2.1 / 4, p.2.2 / 4) ∈ M := (mem_scaleModel (by decide : 0 < 4)).mp hp
    have hz0 : 0 ≤ p.2.2 / 4 := (hG _ hpM).1
    omega
  · intro b hb hbz
    simp only [fourfoldBricks, Finset.mem_image] at hb
    rcases hb with ⟨⟨px, py, pz⟩, hp, rfl⟩
    rw [ownerBrick_z] at hbz
    dsimp only at hbz
    have hpM : (px / 4, py / 4, pz / 4) ∈ M := (mem_scaleModel (by decide : 0 < 4)).mp hp
    have hbelow : (px, py, pz - 1) ∈ scaleModel 4 M := by
      rw [mem_scaleModel (by decide : 0 < 4)]
      change (px / 4, py / 4, (pz - 1) / 4) ∈ M
      by_cases hrem : pz % 4 = 0
      · have hpos : 0 < pz / 4 := by omega
        have hdiv : (pz - 1) / 4 = pz / 4 - 1 := by omega
        rw [hdiv]
        exact (hG _ hpM).2 hpos
      · have hdiv : (pz - 1) / 4 = pz / 4 := by omega
        rw [hdiv]
        exact hpM
    have hstep := ownerBrick_contact_vertical M hbelow hp
    refine ⟨ownerBrick M (px, py, pz - 1), hstep.1, ?_, ?_⟩
    · rw [ownerBrick_z, ownerBrick_z]
    · exact hstep.2.2

end LegoFourfold.Fourfold
