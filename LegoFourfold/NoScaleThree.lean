/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoFourfold.Defs
import LegoFourfold.Fourfold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

namespace LegoFourfold.NoScaleThree

/-! ## Elementary 2D membership and cardinality lemmas -/

lemma mem_rect24_cells {r : Rect24} {p : Cell} :
    p ∈ r.cells ↔
      r.x ≤ p.1 ∧ p.1 < r.x + (r.lxNat : ℤ) ∧
      r.y ≤ p.2 ∧ p.2 < r.y + (r.lyNat : ℤ) := by
  unfold Rect24.cells
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨dx, dy, ⟨hdx, hdy⟩, h⟩
    subst h
    dsimp only
    omega
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    refine ⟨(p.1 - r.x).toNat, (p.2 - r.y).toNat, ⟨by omega, by omega⟩, ?_⟩
    ext <;> dsimp <;> omega

lemma card_rect24_cells (r : Rect24) : r.cells.card = 8 := by
  unfold Rect24.cells
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_range, Finset.card_range]
    unfold Rect24.lxNat Rect24.lyNat
    cases r.orient <;> decide
  · intro d₁ d₂ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    ext <;> omega

lemma mem_scaleFootprint {s : ℕ} (hs : 0 < s) {P : Finset Cell} {p : Cell} :
    p ∈ scaleFootprint s P ↔ (p.1 / (s : ℤ), p.2 / (s : ℤ)) ∈ P := by
  unfold scaleFootprint
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  have hsZ : (0 : ℤ) < (s : ℤ) := Int.natCast_pos.mpr hs
  constructor
  · rintro ⟨a, b, hP, dx, dy, ⟨hdx, hdy⟩, hp⟩
    rcases p with ⟨px, py⟩
    rcases Prod.mk.inj hp with ⟨h1, h2⟩
    have ha : px / (s : ℤ) = a := by
      rw [← h1, Fourfold.block_ediv hdx]
    have hb : py / (s : ℤ) = b := by
      rw [← h2, Fourfold.block_ediv hdy]
    simpa [ha, hb] using hP
  · intro hP
    rcases p with ⟨px, py⟩
    refine ⟨px / (s : ℤ), py / (s : ℤ), hP,
      (px % (s : ℤ)).toNat, (py % (s : ℤ)).toNat, ?_, ?_⟩
    · have hx1 := Int.emod_nonneg px (ne_of_gt hsZ)
      have hx2 := Int.emod_lt_of_pos px hsZ
      have hy1 := Int.emod_nonneg py (ne_of_gt hsZ)
      have hy2 := Int.emod_lt_of_pos py hsZ
      exact ⟨by omega, by omega⟩
    · have hx1 := Int.emod_nonneg px (ne_of_gt hsZ)
      have hy1 := Int.emod_nonneg py (ne_of_gt hsZ)
      have hx := Int.mul_ediv_add_emod px (s : ℤ)
      have hy := Int.mul_ediv_add_emod py (s : ℤ)
      ext <;> dsimp <;> omega

lemma card_scaleFootprint (s : ℕ) (P : Finset Cell) :
    (scaleFootprint s P).card = s ^ 2 * P.card := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have h0 : scaleFootprint 0 P = ∅ := by
      ext p
      simp [scaleFootprint]
    simp [h0]
  · unfold scaleFootprint
    rw [Finset.card_biUnion]
    · have hblock : ∀ c ∈ P,
          ((Finset.range s ×ˢ Finset.range s).image
            (fun d => ((s : ℤ) * c.1 + (d.1 : ℤ), (s : ℤ) * c.2 + (d.2 : ℤ)))).card = s ^ 2 := by
        intro c _
        rw [Finset.card_image_of_injective]
        · simp [Finset.card_product, sq]
        · intro d₁ d₂ h
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          ext <;> omega
      rw [Finset.sum_congr rfl hblock, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro c₁ _ c₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists] at hp1 hp2
      rcases hp1 with ⟨dx₁, dy₁, ⟨hx₁, hy₁⟩, rfl⟩
      rcases hp2 with ⟨dx₂, dy₂, ⟨hx₂, hy₂⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨e1, e2⟩
      apply hne
      exact Prod.ext (Fourfold.block_quot_unique hx₂ hx₁ e1).symm
        (Fourfold.block_quot_unique hy₂ hy₁ e2).symm

lemma tileable24_card_dvd {Q : Finset Cell} (h : Tileable24 Q) : 8 ∣ Q.card := by
  rcases h with ⟨T, hdisj, hunion⟩
  rw [← hunion, Finset.card_biUnion (fun a ha b hb hne => hdisj a ha b hb hne)]
  simp [card_rect24_cells]

lemma mem_domino_cells {d : Domino} {c : Cell} :
    c ∈ d.cells ↔
      (d.orient = false ∧ (c = (d.x, d.y) ∨ c = (d.x + 1, d.y))) ∨
      (d.orient = true ∧ (c = (d.x, d.y) ∨ c = (d.x, d.y + 1))) := by
  unfold Domino.cells
  cases d.orient <;> simp

lemma mem_square22_cells {sq : Square22} {c : Cell} :
    c ∈ sq.cells ↔ sq.x ≤ c.1 ∧ c.1 < sq.x + 2 ∧ sq.y ≤ c.2 ∧ c.2 < sq.y + 2 := by
  unfold Square22.cells
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases c with ⟨cx, cy⟩
  constructor
  · rintro (h | h | h | h) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> omega
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    have : (cx = sq.x ∧ cy = sq.y) ∨ (cx = sq.x + 1 ∧ cy = sq.y) ∨
           (cx = sq.x ∧ cy = sq.y + 1) ∨ (cx = sq.x + 1 ∧ cy = sq.y + 1) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

lemma square22Tileable_implies_dominoTileable {P : Finset Cell} (h : Square22Tileable P) :
    DominoTileable P := by
  rcases h with ⟨S, hdisj, hunion⟩
  let splitSq : Square22 → Finset Domino := fun sq =>
    {⟨sq.x, sq.y, false⟩, ⟨sq.x, sq.y + 1, false⟩}
  have hsub : ∀ sq, ∀ d ∈ splitSq sq, d.cells ⊆ sq.cells := by
    intro sq d hd c hc
    simp only [splitSq, Finset.mem_insert, Finset.mem_singleton] at hd
    rw [mem_square22_cells]
    rcases hd with rfl | rfl <;> simp [Domino.cells] at hc <;>
      rcases hc with rfl | rfl <;> dsimp only <;> omega
  refine ⟨S.biUnion splitSq, ?_, ?_⟩
  · intro d₁ hd₁ d₂ hd₂ hne
    rcases Finset.mem_biUnion.mp hd₁ with ⟨s₁, hs₁, h1⟩
    rcases Finset.mem_biUnion.mp hd₂ with ⟨s₂, hs₂, h2⟩
    by_cases hseq : s₁ = s₂
    · subst hseq
      rw [Finset.disjoint_left]
      rintro ⟨cx, cy⟩ hc1 hc2
      simp only [splitSq, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact hne rfl
      · simp [Domino.cells] at hc1 hc2
        omega
      · simp [Domino.cells] at hc1 hc2
        omega
      · exact hne rfl
    · exact Disjoint.mono (hsub s₁ d₁ h1) (hsub s₂ d₂ h2) (hdisj s₁ hs₁ s₂ hs₂ hseq)
  · rw [Finset.biUnion_biUnion, ← hunion]
    apply Finset.biUnion_congr rfl
    intro sq _
    ext c
    simp only [splitSq, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
               exists_eq_or_imp, exists_eq_left, Domino.cells, Square22.cells,
               Bool.false_eq_true, ↓reduceIte]
    tauto

/-! ## Section 3: Scale-2 Characterization (`2P` tileable ↔ `P` domino-tileable) -/

lemma double_domino_cells (d : Domino) :
    (⟨2 * d.x, 2 * d.y, d.orient⟩ : Rect24).cells = scaleFootprint 2 d.cells := by
  ext ⟨px, py⟩
  rw [mem_rect24_cells, mem_scaleFootprint (by decide : 0 < 2), mem_domino_cells]
  unfold Rect24.lxNat Rect24.lyNat
  cases d.orient <;> simp <;> constructor <;> intro h <;> omega

lemma domino_implies_scale_two {P : Finset Cell} (h : DominoTileable P) :
    Tileable24 (scaleFootprint 2 P) := by
  rcases h with ⟨D, hdisj, hunion⟩
  let dbl : Domino → Rect24 := fun d => ⟨2 * d.x, 2 * d.y, d.orient⟩
  refine ⟨D.image dbl, ?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hne
    simp only [Finset.mem_image] at hr₁ hr₂
    rcases hr₁ with ⟨d₁, hd₁, rfl⟩
    rcases hr₂ with ⟨d₂, hd₂, rfl⟩
    have hdne : d₁ ≠ d₂ := fun heq => hne (by rw [heq])
    rw [double_domino_cells, double_domino_cells, Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_scaleFootprint (by decide : 0 < 2)] at hp1 hp2
    exact Finset.disjoint_left.mp (hdisj d₁ hd₁ d₂ hd₂ hdne) hp1 hp2
  · rw [Finset.image_biUnion]
    ext p
    simp only [Finset.mem_biUnion, dbl, double_domino_cells, mem_scaleFootprint (by decide : 0 < 2)]
    rw [← hunion, Finset.mem_biUnion]

lemma scale_two_implies_domino_aux :
    ∀ (n : ℕ) (P : Finset Cell), P.card = n → Tileable24 (scaleFootprint 2 P) → DominoTileable P := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hcard hT
    rcases P.eq_empty_or_nonempty with rfl | hPne
    · exact ⟨∅, by simp, by simp⟩
    · rcases hT with ⟨T, hdisj, hunion⟩
      set Q := scaleFootprint 2 P
      have hQne : Q.Nonempty := by
        rcases hPne with ⟨⟨a, b⟩, hab⟩
        refine ⟨(2 * a, 2 * b), ?_⟩
        rw [mem_scaleFootprint (by decide : 0 < 2)]
        have ha : (2 * a) / 2 = a := by omega
        have hb : (2 * b) / 2 = b := by omega
        simpa [ha, hb] using hab
      -- Pick leftmost occupied x₀, then lowest occupied y₀ in column x₀
      have hXne : (Q.image Prod.fst).Nonempty := hQne.image Prod.fst
      set x₀ := (Q.image Prod.fst).min' hXne
      have hx₀_le : ∀ p ∈ Q, x₀ ≤ p.1 := fun p hp =>
        Finset.min'_le _ p.1 (Finset.mem_image_of_mem Prod.fst hp)
      have hcol_ne : (Q.filter (fun p => p.1 = x₀)).Nonempty := by
        have hx₀_mem : x₀ ∈ Q.image Prod.fst := Finset.min'_mem _ hXne
        rcases Finset.mem_image.mp hx₀_mem with ⟨p, hp, hpx⟩
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpx⟩⟩
      have hYne : ((Q.filter (fun p => p.1 = x₀)).image Prod.snd).Nonempty := hcol_ne.image Prod.snd
      set y₀ := ((Q.filter (fun p => p.1 = x₀)).image Prod.snd).min' hYne
      have hy₀_le : ∀ p ∈ Q, p.1 = x₀ → y₀ ≤ p.2 := fun p hp hpx =>
        Finset.min'_le _ p.2 (Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.mpr ⟨hp, hpx⟩))
      have hp₀_mem : (x₀, y₀) ∈ Q := by
        have hy₀_mem := Finset.min'_mem _ hYne
        rcases Finset.mem_image.mp hy₀_mem with ⟨p, hp, hpy⟩
        rcases Finset.mem_filter.mp hp with ⟨hpQ, hpx⟩
        have : p = (x₀, y₀) := Prod.ext hpx hpy
        rwa [← this]
      -- Both x₀ and y₀ must be even because Q = 2P is a union of 2×2 blocks
      have hp₀P : (x₀ / 2, y₀ / 2) ∈ P := (mem_scaleFootprint (by decide : 0 < 2)).mp hp₀_mem
      have hx₀_even : x₀ % 2 = 0 := by
        have hmem : (2 * (x₀ / 2), y₀) ∈ Q := by
          rw [mem_scaleFootprint (by decide : 0 < 2)]
          have : (2 * (x₀ / 2)) / 2 = x₀ / 2 := by omega
          simpa [this] using hp₀P
        have hle := hx₀_le _ hmem
        dsimp only at hle
        omega
      have hy₀_even : y₀ % 2 = 0 := by
        have hmem : (x₀, 2 * (y₀ / 2)) ∈ Q := by
          rw [mem_scaleFootprint (by decide : 0 < 2)]
          have : (2 * (y₀ / 2)) / 2 = y₀ / 2 := by omega
          simpa [this] using hp₀P
        have hle := hy₀_le _ hmem rfl
        dsimp only at hle
        omega
      -- Let r ∈ T be the tile covering (x₀, y₀); its lower-left corner must be (x₀, y₀)
      have hp₀_biU : (x₀, y₀) ∈ T.biUnion Rect24.cells := hunion.symm ▸ hp₀_mem
      rcases Finset.mem_biUnion.mp hp₀_biU with ⟨r, hrT, hp₀r⟩
      have hr_sub : r.cells ⊆ Q := by
        intro p hp
        rw [← hunion]
        exact Finset.mem_biUnion.mpr ⟨r, hrT, hp⟩
      have hr_corner : (r.x, r.y) ∈ r.cells := by
        rw [mem_rect24_cells]
        unfold Rect24.lxNat Rect24.lyNat
        cases r.orient <;> simp
      have hp₀r' := mem_rect24_cells.mp hp₀r
      dsimp only at hp₀r'
      have hrx : r.x = x₀ := by
        have hle := hx₀_le (r.x, r.y) (hr_sub hr_corner)
        dsimp only at hle
        omega
      have hry : r.y = y₀ := by
        have hle := hy₀_le (r.x, r.y) (hr_sub hr_corner) hrx
        dsimp only at hle
        omega
      -- Define the corresponding source domino d₀
      let d₀ : Domino := ⟨x₀ / 2, y₀ / 2, r.orient⟩
      have hr_eq : r = ⟨2 * d₀.x, 2 * d₀.y, d₀.orient⟩ := by
        ext <;> dsimp [d₀] <;> omega
      have hrcells : r.cells = scaleFootprint 2 d₀.cells := by
        rw [hr_eq, double_domino_cells]
      have hd₀_sub : d₀.cells ⊆ P := by
        intro c hc
        have h2c : (2 * c.1, 2 * c.2) ∈ scaleFootprint 2 d₀.cells := by
          rw [mem_scaleFootprint (by decide : 0 < 2)]
          have h1 : (2 * c.1) / 2 = c.1 := by omega
          have h2 : (2 * c.2) / 2 = c.2 := by omega
          simpa [h1, h2] using hc
        have hQ2c : (2 * c.1, 2 * c.2) ∈ Q := hr_sub (hrcells ▸ h2c)
        rw [mem_scaleFootprint (by decide : 0 < 2)] at hQ2c
        have h1 : (2 * c.1) / 2 = c.1 := by omega
        have h2 : (2 * c.2) / 2 = c.2 := by omega
        simpa [h1, h2] using hQ2c
      -- Remove d₀ from P and r from T, and recurse
      set P' := P \ d₀.cells
      have hP'card : P'.card < n := by
        rw [← hcard]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
        intro heq
        have hmem : (d₀.x, d₀.y) ∈ d₀.cells := by
          rw [mem_domino_cells]; cases d₀.orient <;> simp
        have hinP : (d₀.x, d₀.y) ∈ P := hd₀_sub hmem
        rw [← heq] at hinP
        exact (Finset.mem_sdiff.mp hinP).2 hmem
      have hT' : Tileable24 (scaleFootprint 2 P') := by
        refine ⟨T.erase r, ?_, ?_⟩
        · intro r₁ hr₁ r₂ hr₂ hne
          exact hdisj r₁ (Finset.mem_of_mem_erase hr₁) r₂ (Finset.mem_of_mem_erase hr₂) hne
        · ext p
          simp only [Finset.mem_biUnion, Finset.mem_erase, mem_scaleFootprint (by decide : 0 < 2),
                     Finset.mem_sdiff, P']
          constructor
          · rintro ⟨r', ⟨hne, hr'T⟩, hpr'⟩
            have hpQ : p ∈ Q := by
              rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨r', hr'T, hpr'⟩
            have hpP : (p.1 / 2, p.2 / 2) ∈ P := (mem_scaleFootprint (by decide : 0 < 2)).mp hpQ
            refine ⟨hpP, fun hpd => ?_⟩
            have hpr : p ∈ r.cells := by
              rw [hrcells, mem_scaleFootprint (by decide : 0 < 2)]; exact hpd
            exact Finset.disjoint_left.mp (hdisj r' hr'T r hrT hne) hpr' hpr
          · rintro ⟨hpP, hpnd⟩
            have hpQ : p ∈ Q := (mem_scaleFootprint (by decide : 0 < 2)).mpr hpP
            rw [← hunion] at hpQ
            rcases Finset.mem_biUnion.mp hpQ with ⟨r', hr'T, hpr'⟩
            refine ⟨r', ⟨?_, hr'T⟩, hpr'⟩
            rintro rfl
            rw [hrcells, mem_scaleFootprint (by decide : 0 < 2)] at hpr'
            exact hpnd hpr'
      rcases ih P'.card hP'card P' rfl hT' with ⟨D', hD'disj, hD'union⟩
      have hd₀_disj : ∀ d ∈ D', Disjoint d₀.cells d.cells := by
        intro d hd
        have hsub : d.cells ⊆ P' := by
          intro c hc
          rw [← hD'union]
          exact Finset.mem_biUnion.mpr ⟨d, hd, hc⟩
        rw [Finset.disjoint_left]
        intro c hc0 hcd
        exact (Finset.mem_sdiff.mp (hsub hcd)).2 hc0
      refine ⟨insert d₀ D', ?_, ?_⟩
      · intro d₁ hd₁ d₂ hd₂ hne
        simp only [Finset.mem_insert] at hd₁ hd₂
        rcases hd₁ with rfl | hd₁ <;> rcases hd₂ with rfl | hd₂
        · exact absurd rfl hne
        · exact hd₀_disj d₂ hd₂
        · exact (hd₀_disj d₁ hd₁).symm
        · exact hD'disj d₁ hd₁ d₂ hd₂ hne
      · rw [Finset.biUnion_insert, hD'union]
        exact Finset.union_sdiff_of_subset hd₀_sub

public theorem scale_two_iff_domino (P : Finset Cell) :
    Tileable24 (scaleFootprint 2 P) ↔ DominoTileable P :=
  ⟨scale_two_implies_domino_aux P.card P rfl, domino_implies_scale_two⟩

/-! ## Lemma 2: Local Checkerboard Obstruction (`3P` tileable → `2×2`-square & domino tileable) -/

/-- 1D alternating sign `(-1)^k`. -/
def cbSign (k : ℤ) : ℤ := if k % 2 = 0 then 1 else -1

/-- 2D checkerboard weight `(-1)^{x + y}`. -/
def cbWeight (p : Cell) : ℤ := cbSign (p.1 + p.2)

lemma cbSign_ne_zero (k : ℤ) : cbSign k ≠ 0 := by
  unfold cbSign; split_ifs <;> norm_num

lemma cbWeight_eq_mul (x y : ℤ) : cbWeight (x, y) = cbSign x * cbSign y := by
  unfold cbWeight cbSign
  split_ifs <;> omega

lemma cbWeight_ne_zero (p : Cell) : cbWeight p ≠ 0 := by
  unfold cbWeight; exact cbSign_ne_zero _

/-- The `3 × 3` block of fine squares belonging to source cell `c`. -/
def block3 (c : Cell) : Finset Cell := scaleFootprint 3 {c}

lemma mem_block3 {c p : Cell} :
    p ∈ block3 c ↔ 3 * c.1 ≤ p.1 ∧ p.1 < 3 * c.1 + 3 ∧ 3 * c.2 ≤ p.2 ∧ p.2 < 3 * c.2 + 3 := by
  unfold block3
  rw [mem_scaleFootprint (by decide : 0 < 3), Finset.mem_singleton]
  rcases c with ⟨a, b⟩
  rcases p with ⟨px, py⟩
  constructor
  · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; dsimp only at h1 h2; omega
  · rintro ⟨hx1, hx2, hy1, hy2⟩; ext <;> dsimp <;> omega

/-- 1D checkerboard sum of the intersection of interval `[u, u + L)` with 3-block `[3a, 3a + 3)`. -/
def segSum (u : ℤ) (L : ℕ) (a : ℤ) : ℤ :=
  ∑ d ∈ Finset.range 3,
    if u ≤ 3 * a + (d : ℤ) ∧ 3 * a + (d : ℤ) < u + (L : ℤ) then cbSign (3 * a + (d : ℤ)) else 0

lemma segSum_two (u a : ℤ) :
    segSum u 2 a =
      if u % 3 = 2 ∧ (a = u / 3 ∨ a = u / 3 + 1) then cbSign (3 * a) else 0 := by
  unfold segSum cbSign
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
             Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero]
  split_ifs <;> omega

lemma segSum_four (u a : ℤ) :
    segSum u 4 a =
      if (u % 3 = 0 ∨ u % 3 = 2) ∧ (a = u / 3 ∨ a = u / 3 + 1) then cbSign (3 * a) else 0 := by
  unfold segSum cbSign
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
             Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero]
  split_ifs <;> omega

lemma sum_cbWeight_block3 (c : Cell) :
    ∑ p ∈ block3 c, cbWeight p = cbWeight (3 * c.1, 3 * c.2) := by
  have hblk : block3 c = (Finset.range 3 ×ˢ Finset.range 3).image
      (fun d : ℕ × ℕ => (3 * c.1 + (d.1 : ℤ), 3 * c.2 + (d.2 : ℤ))) := by
    ext ⟨px, py⟩
    rw [mem_block3]
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨hx1, hx2, hy1, hy2⟩
      refine ⟨(px - 3 * c.1).toNat, (py - 3 * c.2).toNat, ⟨by omega, by omega⟩, ?_⟩
      ext <;> dsimp <;> omega
    · rintro ⟨dx, dy, ⟨hdx, hdy⟩, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      omega
  rw [hblk, Finset.sum_image]
  · rw [Finset.sum_product]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
               Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero, cbWeight, cbSign]
    split_ifs <;> omega
  · intro d₁ _ d₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    ext <;> omega

lemma sum_cbWeight_inter_eq_mul (r : Rect24) (c : Cell) :
    ∑ p ∈ r.cells ∩ block3 c, cbWeight p = segSum r.x r.lxNat c.1 * segSum r.y r.lyNat c.2 := by
  have hset : r.cells ∩ block3 c = (block3 c).filter (fun p => p ∈ r.cells) := by
    ext p; simp [and_comm]
  rw [hset, Finset.sum_filter]
  have hblk : block3 c = (Finset.range 3 ×ˢ Finset.range 3).image
      (fun d : ℕ × ℕ => (3 * c.1 + (d.1 : ℤ), 3 * c.2 + (d.2 : ℤ))) := by
    ext ⟨px, py⟩
    rw [mem_block3]
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨hx1, hx2, hy1, hy2⟩
      refine ⟨(px - 3 * c.1).toNat, (py - 3 * c.2).toNat, ⟨by omega, by omega⟩, ?_⟩
      ext <;> dsimp <;> omega
    · rintro ⟨dx, dy, ⟨hdx, hdy⟩, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      omega
  rw [hblk, Finset.sum_image]
  · rw [Finset.sum_product]
    unfold segSum
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro dx _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro dy _
    rw [ite_zero_mul_ite_zero, cbWeight_eq_mul]
    exact if_congr (mem_rect24_cells.trans and_assoc.symm) rfl rfl
  · intro d₁ _ d₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    ext <;> omega

/-- A `2 × 4` rectangle is *contributing* iff its short side crosses a 3-block boundary as `1 + 1`
and its long side splits as `3 + 1` or `1 + 3`, so it meets four `3 × 3` blocks in a `2 × 2`
square with odd strips. -/
def IsContrib (r : Rect24) : Prop :=
  (r.orient = false ∧ (r.x % 3 = 0 ∨ r.x % 3 = 2) ∧ r.y % 3 = 2) ∨
  (r.orient = true  ∧ r.x % 3 = 2 ∧ (r.y % 3 = 0 ∨ r.y % 3 = 2))

instance (r : Rect24) : Decidable (IsContrib r) := by
  unfold IsContrib; infer_instance

/-- The `2 × 2` source square determined by a contributing tile `r`. -/
def sqOf (r : Rect24) : Square22 := ⟨r.x / 3, r.y / 3⟩

lemma sum_cbWeight_inter_rect24 (r : Rect24) (c : Cell) :
    ∑ p ∈ r.cells ∩ block3 c, cbWeight p =
      if IsContrib r ∧ c ∈ (sqOf r).cells then cbWeight (3 * c.1, 3 * c.2) else 0 := by
  rw [sum_cbWeight_inter_eq_mul, cbWeight_eq_mul]
  rcases c with ⟨a, b⟩
  have hsq : (a, b) ∈ (sqOf r).cells ↔ (a = r.x / 3 ∨ a = r.x / 3 + 1) ∧ (b = r.y / 3 ∨ b = r.y / 3 + 1) := by
    rw [mem_square22_cells]; dsimp [sqOf]; omega
  cases ho : r.orient
  · have hlx : r.lxNat = 4 := by simp [Rect24.lxNat, ho]
    have hly : r.lyNat = 2 := by simp [Rect24.lyNat, ho]
    rw [hlx, hly, segSum_four, segSum_two]
    have hc : IsContrib r ↔ (r.x % 3 = 0 ∨ r.x % 3 = 2) ∧ r.y % 3 = 2 := by
      simp [IsContrib, ho]
    simp only [hc, hsq, ite_zero_mul_ite_zero]
    exact if_congr and_and_and_comm rfl rfl
  · have hlx : r.lxNat = 2 := by simp [Rect24.lxNat, ho]
    have hly : r.lyNat = 4 := by simp [Rect24.lyNat, ho]
    rw [hlx, hly, segSum_two, segSum_four]
    have hc : IsContrib r ↔ r.x % 3 = 2 ∧ (r.y % 3 = 0 ∨ r.y % 3 = 2) := by
      simp [IsContrib, ho]
    simp only [hc, hsq, ite_zero_mul_ite_zero]
    exact if_congr and_and_and_comm rfl rfl

public theorem scale_three_implies_square22_and_domino (P : Finset Cell) :
    Tileable24 (scaleFootprint 3 P) → Square22Tileable P ∧ DominoTileable P := by
  intro hT
  have hSq : Square22Tileable P := by
    rcases hT with ⟨T, hdisj, hunion⟩
    -- Key counting identity: every c ∈ P belongs to (sqOf r).cells for a UNIQUE contributing r ∈ T
    have huniq : ∀ c ∈ P,
        (T.filter (fun r => IsContrib r ∧ c ∈ (sqOf r).cells)).card = 1 := by
      intro c hcP
      have hblk_sub : block3 c ⊆ scaleFootprint 3 P := by
        intro p hp
        rw [mem_scaleFootprint (by decide : 0 < 3)]
        have hp' := mem_block3.mp hp
        have hx : p.1 / 3 = c.1 := by omega
        have hy : p.2 / 3 = c.2 := by omega
        simpa [hx, hy] using hcP
      have hblk_eq : block3 c = T.biUnion (fun r => r.cells ∩ block3 c) := by
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · intro hp
          have hpU : p ∈ T.biUnion Rect24.cells := hunion.symm ▸ hblk_sub hp
          rcases Finset.mem_biUnion.mp hpU with ⟨r, hrT, hpr⟩
          exact ⟨r, hrT, hpr, hp⟩
        · rintro ⟨_, _, _, hp⟩
          exact hp
      have hsum1 : ∑ p ∈ block3 c, cbWeight p =
          ∑ r ∈ T, ∑ p ∈ r.cells ∩ block3 c, cbWeight p := by
        conv_lhs => rw [hblk_eq]
        rw [Finset.sum_biUnion]
        intro r₁ hr₁ r₂ hr₂ hne
        exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
          (hdisj r₁ hr₁ r₂ hr₂ hne)
      rw [sum_cbWeight_block3] at hsum1
      have hsum2 : (∑ r ∈ T, ∑ p ∈ r.cells ∩ block3 c, cbWeight p) =
          ((T.filter (fun r => IsContrib r ∧ c ∈ (sqOf r).cells)).card : ℤ) *
            cbWeight (3 * c.1, 3 * c.2) := by
        simp_rw [sum_cbWeight_inter_rect24, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum2] at hsum1
      have hne : cbWeight (3 * c.1, 3 * c.2) ≠ 0 := cbWeight_ne_zero _
      have hmul : (((T.filter (fun r => IsContrib r ∧ c ∈ (sqOf r).cells)).card : ℤ) - 1) *
          cbWeight (3 * c.1, 3 * c.2) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h0
      · omega
      · exact absurd h0 hne
    -- Every contributing r ∈ T has all 4 cells of sqOf r inside P
    have hsq_sub : ∀ r ∈ T, IsContrib r → (sqOf r).cells ⊆ P := by
      intro r hrT hrC c hc
      have hsum_ne : ∑ p ∈ r.cells ∩ block3 c, cbWeight p ≠ 0 := by
        rw [sum_cbWeight_inter_rect24, ite_eq_left ⟨hrC, hc⟩]
        exact cbWeight_ne_zero _
      have hne : (r.cells ∩ block3 c).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hsum_ne
        exact hsum_ne rfl
      rcases hne with ⟨p, hp⟩
      rcases Finset.mem_inter.mp hp with ⟨hpr, hpblk⟩
      have hp3P : p ∈ scaleFootprint 3 P := hunion ▸ Finset.mem_biUnion.mpr ⟨r, hrT, hpr⟩
      rw [mem_scaleFootprint (by decide : 0 < 3)] at hp3P
      have hpblk' := mem_block3.mp hpblk
      have hx : p.1 / 3 = c.1 := by omega
      have hy : p.2 / 3 = c.2 := by omega
      simpa [hx, hy] using hp3P
    -- Build the exact 2×2 square tiling S = (T.filter IsContrib).image sqOf
    refine ⟨(T.filter IsContrib).image sqOf, ?_, ?_⟩
    · intro s₁ hs₁ s₂ hs₂ hne
      simp only [Finset.mem_image, Finset.mem_filter] at hs₁ hs₂
      rcases hs₁ with ⟨r₁, ⟨hr₁T, hr₁C⟩, rfl⟩
      rcases hs₂ with ⟨r₂, ⟨hr₂T, hr₂C⟩, rfl⟩
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      have hcP : c ∈ P := hsq_sub r₁ hr₁T hr₁C hc1
      have hcard1 := huniq c hcP
      have hm1 : r₁ ∈ T.filter (fun r => IsContrib r ∧ c ∈ (sqOf r).cells) :=
        Finset.mem_filter.mpr ⟨hr₁T, hr₁C, hc1⟩
      have hm2 : r₂ ∈ T.filter (fun r => IsContrib r ∧ c ∈ (sqOf r).cells) :=
        Finset.mem_filter.mpr ⟨hr₂T, hr₂C, hc2⟩
      have hr12 : r₁ = r₂ := Finset.card_le_one.mp (le_of_eq hcard1) _ hm1 _ hm2
      exact hne (by rw [hr12])
    · ext c
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨_, ⟨r, ⟨hrT, hrC⟩, rfl⟩, hc⟩
        exact hsq_sub r hrT hrC hc
      · intro hcP
        have hpos : 0 < (T.filter (fun r => IsContrib r ∧ c ∈ (sqOf r).cells)).card := by
          rw [huniq c hcP]; decide
        rcases Finset.card_pos.mp hpos with ⟨r, hr⟩
        rcases Finset.mem_filter.mp hr with ⟨hrT, hrC, hc⟩
        exact ⟨sqOf r, ⟨r, ⟨hrT, hrC⟩, rfl⟩, hc⟩
  exact ⟨hSq, square22Tileable_implies_dominoTileable hSq⟩

/-! ## Theorem 3: Layer Decomposition, No-Scale-3, and Explicit Witnesses -/

lemma mem_slice {M : Finset Voxel} {z : ℤ} {c : Cell} :
    c ∈ slice M z ↔ (c.1, c.2, z) ∈ M := by
  unfold slice
  simp only [Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, z', ⟨hM, rfl⟩, h⟩
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact hM
  · intro hM
    exact ⟨c.1, c.2, z, ⟨hM, rfl⟩, rfl⟩

lemma modelTileableAt_iff_slices {s : ℕ} (hs : 0 < s) (M : Finset Voxel) :
    ModelTileableAt s M ↔ ∀ z : ℤ, Tileable24 (scaleFootprint s (slice M z)) := by
  have hsZ : (0 : ℤ) < (s : ℤ) := Int.natCast_pos.mpr hs
  constructor
  · rintro ⟨B, hdisj, hunion⟩ z
    let Bz := B.filter (fun b => b.z = (s : ℤ) * z)
    let toR : Brick → Rect24 := fun b => ⟨b.x, b.y, b.orient⟩
    refine ⟨Bz.image toR, ?_, ?_⟩
    · intro r₁ hr₁ r₂ hr₂ hne
      simp only [Finset.mem_image, Finset.mem_filter, Bz] at hr₁ hr₂
      rcases hr₁ with ⟨b₁, ⟨hb₁, hz₁⟩, rfl⟩
      rcases hr₂ with ⟨b₂, ⟨hb₂, hz₂⟩, rfl⟩
      have hbne : b₁ ≠ b₂ := fun h => hne (by rw [h])
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hc1 : (p.1, p.2, (s : ℤ) * z) ∈ b₁.cells := by
        rw [Fourfold.mem_brick_cells]
        have h1 := mem_rect24_cells.mp hp1
        exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, hz₁.symm⟩
      have hc2 : (p.1, p.2, (s : ℤ) * z) ∈ b₂.cells := by
        rw [Fourfold.mem_brick_cells]
        have h2 := mem_rect24_cells.mp hp2
        exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, hz₂.symm⟩
      exact Finset.disjoint_left.mp (hdisj b₁ hb₁ b₂ hb₂ hbne) hc1 hc2
    · ext p
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Bz,
                 mem_scaleFootprint hs, mem_slice]
      constructor
      · rintro ⟨_, ⟨b, ⟨hb, hbz⟩, rfl⟩, hpr⟩
        have hbc : (p.1, p.2, (s : ℤ) * z) ∈ b.cells := by
          rw [Fourfold.mem_brick_cells]
          have hr := mem_rect24_cells.mp hpr
          exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, hbz.symm⟩
        have hM : (p.1, p.2, (s : ℤ) * z) ∈ scaleModel s M :=
          hunion ▸ Finset.mem_biUnion.mpr ⟨b, hb, hbc⟩
        rw [Fourfold.mem_scaleModel hs] at hM
        have hzdiv : ((s : ℤ) * z) / (s : ℤ) = z := Int.mul_ediv_cancel_left z (ne_of_gt hsZ)
        simpa [hzdiv] using hM
      · intro hM
        have hsc : (p.1, p.2, (s : ℤ) * z) ∈ scaleModel s M := by
          rw [Fourfold.mem_scaleModel hs]
          have hzdiv : ((s : ℤ) * z) / (s : ℤ) = z := Int.mul_ediv_cancel_left z (ne_of_gt hsZ)
          simpa [hzdiv] using hM
        rw [← hunion] at hsc
        rcases Finset.mem_biUnion.mp hsc with ⟨b, hb, hbc⟩
        have hbc' := Fourfold.mem_brick_cells.mp hbc
        refine ⟨toR b, ⟨b, ⟨hb, hbc'.2.2.2.2.symm⟩, rfl⟩, ?_⟩
        rw [mem_rect24_cells]
        exact ⟨hbc'.1, hbc'.2.1, hbc'.2.2.1, hbc'.2.2.2.1⟩
  · intro hall
    classical
    choose T hTdisj hTunion using hall
    let Zs : Finset ℤ := M.image (fun v => v.2.2)
    let layerB : ℤ → Finset Brick := fun z =>
      (T z ×ˢ Finset.range s).image (fun p => ⟨p.1.x, p.1.y, (s : ℤ) * z + (p.2 : ℤ), p.1.orient⟩)
    refine ⟨Zs.biUnion layerB, ?_, ?_⟩
    · intro b₁ hb₁ b₂ hb₂ hne
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Finset.mem_range,
                 layerB, Prod.exists] at hb₁ hb₂
      rcases hb₁ with ⟨z₁, _, r₁, d₁, ⟨hr₁, hd₁⟩, rfl⟩
      rcases hb₂ with ⟨z₂, _, r₂, d₂, ⟨hr₂, hd₂⟩, rfl⟩
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rw [Fourfold.mem_brick_cells] at hq1 hq2
      have hzeq : (s : ℤ) * z₁ + (d₁ : ℤ) = (s : ℤ) * z₂ + (d₂ : ℤ) :=
        hq1.2.2.2.2.symm.trans hq2.2.2.2.2
      have hz12 : z₁ = z₂ := Fourfold.block_quot_unique hd₁ hd₂ hzeq
      subst hz12
      have hd12 : d₁ = d₂ := by omega
      subst hd12
      have hrne : r₁ ≠ r₂ := fun h => hne (by rw [h])
      have hp1 : (q.1, q.2.1) ∈ r₁.cells := by
        rw [mem_rect24_cells]
        exact ⟨hq1.1, hq1.2.1, hq1.2.2.1, hq1.2.2.2.1⟩
      have hp2 : (q.1, q.2.1) ∈ r₂.cells := by
        rw [mem_rect24_cells]
        exact ⟨hq2.1, hq2.2.1, hq2.2.2.1, hq2.2.2.2.1⟩
      exact Finset.disjoint_left.mp (hTdisj z₁ r₁ hr₁ r₂ hr₂ hrne) hp1 hp2
    · ext ⟨qx, qy, qz⟩
      rw [Fourfold.mem_scaleModel hs]
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Finset.mem_range,
                 layerB, Zs, Prod.exists]
      constructor
      · rintro ⟨_, ⟨z, _, r, d, ⟨hr, hd⟩, rfl⟩, hq⟩
        rw [Fourfold.mem_brick_cells] at hq
        have hpr : (qx, qy) ∈ r.cells := by
          rw [mem_rect24_cells]
          exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1⟩
        have hsc : (qx, qy) ∈ scaleFootprint s (slice M z) :=
          hTunion z ▸ Finset.mem_biUnion.mpr ⟨r, hr, hpr⟩
        rw [mem_scaleFootprint hs, mem_slice] at hsc
        have hqz : qz / (s : ℤ) = z := by
          have hz' : qz = (s : ℤ) * z + (d : ℤ) := hq.2.2.2.2
          rw [hz', Fourfold.block_ediv hd]
        simpa [hqz] using hsc
      · intro hM
        set z := qz / (s : ℤ)
        set d := (qz % (s : ℤ)).toNat
        have hd_lt : d < s := by
          have h1 := Int.emod_nonneg qz (ne_of_gt hsZ)
          have h2 := Int.emod_lt_of_pos qz hsZ
          omega
        have hqz_eq : (s : ℤ) * z + (d : ℤ) = qz := by
          have h1 := Int.emod_nonneg qz (ne_of_gt hsZ)
          have h2 : (s : ℤ) * z + qz % (s : ℤ) = qz := Int.mul_ediv_add_emod qz (s : ℤ)
          omega
        have hsc : (qx, qy) ∈ scaleFootprint s (slice M z) := by
          rw [mem_scaleFootprint hs, mem_slice]; exact hM
        rw [← hTunion z] at hsc
        rcases Finset.mem_biUnion.mp hsc with ⟨r, hr, hpr⟩
        have hpr' := mem_rect24_cells.mp hpr
        refine ⟨⟨r.x, r.y, (s : ℤ) * z + (d : ℤ), r.orient⟩,
                ⟨z, ⟨qx / (s : ℤ), qy / (s : ℤ), z, hM, rfl⟩,
                 r, d, ⟨hr, hd_lt⟩, rfl⟩, ?_⟩
        rw [Fourfold.mem_brick_cells]
        exact ⟨hpr'.1, hpr'.2.1, hpr'.2.2.1, hpr'.2.2.2, hqz_eq.symm⟩

public theorem min_scale_in_one_two_four (M : Finset Voxel) (_hM : M.Nonempty) :
    ModelTileableAt 4 M ∧
    (ModelTileableAt 2 M ↔ ∀ z : ℤ, DominoTileable (slice M z)) ∧
    (ModelTileableAt 3 M → ModelTileableAt 2 M) ∧
    minTilingScale M ∈ ({1, 2, 4} : Finset ℕ) ∧
    minTilingScale M ≠ 3 := by
  have h4 : ModelTileableAt 4 M := ⟨Fourfold.fourfoldBricks M, Fourfold.fourfoldBricks_isTiling M⟩
  have h2iff : ModelTileableAt 2 M ↔ ∀ z : ℤ, DominoTileable (slice M z) := by
    rw [modelTileableAt_iff_slices (by decide : 0 < 2)]
    exact forall_congr' (fun z => scale_two_iff_domino (slice M z))
  have h3to2 : ModelTileableAt 3 M → ModelTileableAt 2 M := by
    intro h3
    rw [modelTileableAt_iff_slices (by decide : 0 < 3)] at h3
    rw [h2iff]
    intro z
    exact (scale_three_implies_square22_and_domino (slice M z) (h3 z)).2
  let S : Set ℕ := {s : ℕ | 0 < s ∧ ModelTileableAt s M}
  have h4S : 4 ∈ S := ⟨by decide, h4⟩
  have hSne : S.Nonempty := ⟨4, h4S⟩
  have hmem : minTilingScale M ∈ S := Nat.sInf_mem hSne
  have hle4 : minTilingScale M ≤ 4 := Nat.sInf_le h4S
  have hpos : 0 < minTilingScale M := hmem.1
  have hne3 : minTilingScale M ≠ 3 := by
    intro heq
    have h3 : ModelTileableAt 3 M := heq ▸ hmem.2
    have h2S : 2 ∈ S := ⟨by decide, h3to2 h3⟩
    have hle2 : minTilingScale M ≤ 2 := Nat.sInf_le h2S
    omega
  have hset : minTilingScale M ∈ ({1, 2, 4} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact ⟨h4, h2iff, h3to2, hset, hne3⟩

/-! ## Explicit Face-Connected Witnesses for Scales 1, 2, and 4 -/

private lemma scaleModel_one (M : Finset Voxel) : scaleModel 1 M = M := by
  ext ⟨x, y, z⟩
  rw [Fourfold.mem_scaleModel (by decide : 0 < 1)]
  simp

/-- `FaceAdj` with absolute values unfolded to `max`, the form understood by `omega`. -/
private lemma faceAdj_iff {u v : Voxel} :
    FaceAdj u v ↔ max (u.1 - v.1) (-(u.1 - v.1)) + max (u.2.1 - v.2.1) (-(u.2.1 - v.2.1)) +
      max (u.2.2 - v.2.2) (-(u.2.2 - v.2.2)) = 1 := by
  simp only [FaceAdj, abs_eq_max_neg]

private lemma faceAdj_symm {u v : Voxel} (h : FaceAdj u v) : FaceAdj v u := by
  rw [faceAdj_iff] at h ⊢
  omega

public theorem min_scale_witnesses_1_2_4 :
    (∃ M₁ : Finset Voxel, FaceConnected M₁ ∧ minTilingScale M₁ = 1) ∧
    (∃ M₂ : Finset Voxel, FaceConnected M₂ ∧ minTilingScale M₂ = 2) ∧
    (∃ M₄ : Finset Voxel, FaceConnected M₄ ∧ minTilingScale M₄ = 4) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Witness M₁: a single 4×2×1 brick block (minimum scale 1)
    let b₀ : Brick := ⟨0, 0, 0, false⟩
    let M₁ : Finset Voxel := b₀.cells
    have hM₁_mem : ∀ v : Voxel, v ∈ M₁ ↔ 0 ≤ v.1 ∧ v.1 < 4 ∧ 0 ≤ v.2.1 ∧ v.2.1 < 2 ∧ v.2.2 = 0 := by
      intro v
      simpa [M₁, b₀, Brick.lxNat, Brick.lyNat] using Fourfold.mem_brick_cells (b := b₀) (q := v)
    have hfc1 : FaceConnected M₁ := by
      refine ⟨⟨(0, 0, 0), (hM₁_mem _).mpr (by dsimp only; omega)⟩, ?_⟩
      -- Connect every voxel in M₁ to (0, 0, 0) via x → 0 then y → 0
      have hto0 : ∀ v ∈ M₁,
          Relation.ReflTransGen (fun a c => a ∈ M₁ ∧ c ∈ M₁ ∧ FaceAdj a c) v (0, 0, 0) := by
        intro ⟨vx, vy, vz⟩ hv
        have h := (hM₁_mem _).mp hv
        dsimp only at h
        have hcases : (vx = 0 ∨ vx = 1 ∨ vx = 2 ∨ vx = 3) ∧ (vy = 0 ∨ vy = 1) ∧ vz = 0 := by omega
        rcases hcases with ⟨hx, hy, rfl⟩
        have hstep : ∀ (x₁ y₁ x₂ y₂ : ℤ),
            (x₁, y₁, 0) ∈ M₁ → (x₂, y₂, 0) ∈ M₁ → FaceAdj (x₁, y₁, 0) (x₂, y₂, 0) →
            Relation.ReflTransGen (fun a c => a ∈ M₁ ∧ c ∈ M₁ ∧ FaceAdj a c) (x₁, y₁, 0) (x₂, y₂, 0) :=
          fun _ _ _ _ h1 h2 ha => .single ⟨h1, h2, ha⟩
        have hto_x0 : ∀ y : ℤ, 0 ≤ y → y < 2 →
            Relation.ReflTransGen (fun a c => a ∈ M₁ ∧ c ∈ M₁ ∧ FaceAdj a c) (vx, y, 0) (0, y, 0) := by
          intro y hy0 hy1
          rcases hx with rfl | rfl | rfl | rfl
          · exact .refl
          · exact hstep 1 y 0 y ((hM₁_mem _).mpr (by dsimp only; omega)) ((hM₁_mem _).mpr (by dsimp only; omega)) (by rw [faceAdj_iff]; dsimp only; omega)
          · exact .trans
              (hstep 2 y 1 y ((hM₁_mem _).mpr (by dsimp only; omega)) ((hM₁_mem _).mpr (by dsimp only; omega)) (by rw [faceAdj_iff]; dsimp only; omega))
              (hstep 1 y 0 y ((hM₁_mem _).mpr (by dsimp only; omega)) ((hM₁_mem _).mpr (by dsimp only; omega)) (by rw [faceAdj_iff]; dsimp only; omega))
          · exact .trans
              (hstep 3 y 2 y ((hM₁_mem _).mpr (by dsimp only; omega)) ((hM₁_mem _).mpr (by dsimp only; omega)) (by rw [faceAdj_iff]; dsimp only; omega))
              (.trans
                (hstep 2 y 1 y ((hM₁_mem _).mpr (by dsimp only; omega)) ((hM₁_mem _).mpr (by dsimp only; omega)) (by rw [faceAdj_iff]; dsimp only; omega))
                (hstep 1 y 0 y ((hM₁_mem _).mpr (by dsimp only; omega)) ((hM₁_mem _).mpr (by dsimp only; omega)) (by rw [faceAdj_iff]; dsimp only; omega)))
        have hy_to_0 :
            Relation.ReflTransGen (fun a c => a ∈ M₁ ∧ c ∈ M₁ ∧ FaceAdj a c) (0, vy, 0) (0, 0, 0) := by
          rcases hy with rfl | rfl
          · exact .refl
          · exact hstep 0 1 0 0 ((hM₁_mem _).mpr (by dsimp only; omega)) ((hM₁_mem _).mpr (by dsimp only; omega)) (by rw [faceAdj_iff]; dsimp only; omega)
        exact .trans (hto_x0 vy (by omega) (by omega)) hy_to_0
      have hsymm : ∀ {u v},
          Relation.ReflTransGen (fun a c => a ∈ M₁ ∧ c ∈ M₁ ∧ FaceAdj a c) u v →
          Relation.ReflTransGen (fun a c => a ∈ M₁ ∧ c ∈ M₁ ∧ FaceAdj a c) v u := by
        intro u v hp
        induction hp with
        | refl => exact .refl
        | tail _ hs ih =>
          exact .trans (.single ⟨hs.2.1, hs.1, faceAdj_symm hs.2.2⟩) ih
      intro u hu v hv
      exact .trans (hto0 u hu) (hsymm (hto0 v hv))
    have ht1 : ModelTileableAt 1 M₁ := by
      refine ⟨{b₀}, by simp, ?_⟩
      simp [scaleModel_one, M₁]
    have hmin1 : minTilingScale M₁ = 1 := by
      have hmem : minTilingScale M₁ ∈ {s : ℕ | 0 < s ∧ ModelTileableAt s M₁} :=
        Nat.sInf_mem ⟨1, by decide, ht1⟩
      have hle : minTilingScale M₁ ≤ 1 := Nat.sInf_le ⟨by decide, ht1⟩
      have hpos : 0 < minTilingScale M₁ := hmem.1
      omega
    exact ⟨M₁, hfc1, hmin1⟩
  · -- Witness M₂: a 2×1×1 domino block (minimum scale 2)
    let M₂ : Finset Voxel := {(0, 0, 0), (1, 0, 0)}
    have hfc2 : FaceConnected M₂ := by
      refine ⟨⟨(0, 0, 0), by simp [M₂]⟩, ?_⟩
      intro u hu v hv
      simp only [M₂, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact .refl
      · exact .single ⟨by simp [M₂], by simp [M₂], by unfold FaceAdj; norm_num⟩
      · exact .single ⟨by simp [M₂], by simp [M₂], by unfold FaceAdj; norm_num⟩
      · exact .refl
    have hnot1 : ¬ ModelTileableAt 1 M₂ := by
      rintro ⟨B, hdisj, hunion⟩
      have h1 : (B.biUnion Brick.cells).card = B.card * 8 := by
        rw [Finset.card_biUnion (fun a ha b hb hne => hdisj a ha b hb hne)]
        simp [Fourfold.brick_cells_card]
      have h2 : (scaleModel 1 M₂).card = 2 := by
        rw [scaleModel_one]; decide
      rw [hunion, h2] at h1
      omega
    have ht2 : ModelTileableAt 2 M₂ := by
      rw [(min_scale_in_one_two_four M₂ hfc2.1).2.1]
      intro z
      by_cases hz : z = 0
      · subst hz
        refine ⟨{⟨0, 0, false⟩}, by simp, ?_⟩
        rw [Finset.singleton_biUnion]
        ext ⟨x, y⟩
        rw [mem_slice, mem_domino_cells]
        simp [M₂]
      · have hempty : slice M₂ z = ∅ := by
          ext ⟨x, y⟩
          simp [mem_slice, M₂, hz]
        rw [hempty]
        exact ⟨∅, by simp, by simp⟩
    have hmin2 : minTilingScale M₂ = 2 := by
      have hmem : minTilingScale M₂ ∈ {s : ℕ | 0 < s ∧ ModelTileableAt s M₂} :=
        Nat.sInf_mem ⟨2, by decide, ht2⟩
      have hle : minTilingScale M₂ ≤ 2 := Nat.sInf_le ⟨by decide, ht2⟩
      have hpos : 0 < minTilingScale M₂ := hmem.1
      have hne1 : minTilingScale M₂ ≠ 1 := fun h => hnot1 (h ▸ hmem.2)
      omega
    exact ⟨M₂, hfc2, hmin2⟩
  · -- Witness M₄: a single 1×1×1 unit cube (minimum scale 4)
    let M₄ : Finset Voxel := {(0, 0, 0)}
    have hfc4 : FaceConnected M₄ := by
      refine ⟨⟨(0, 0, 0), by simp [M₄]⟩, ?_⟩
      intro u hu v hv
      simp only [M₄, Finset.mem_singleton] at hu hv
      subst hu; subst hv; exact .refl
    have hnot1 : ¬ ModelTileableAt 1 M₄ := by
      rintro ⟨B, hdisj, hunion⟩
      have h1 : (B.biUnion Brick.cells).card = B.card * 8 := by
        rw [Finset.card_biUnion (fun a ha b hb hne => hdisj a ha b hb hne)]
        simp [Fourfold.brick_cells_card]
      have h2 : (scaleModel 1 M₄).card = 1 := by
        rw [scaleModel_one]; decide
      rw [hunion, h2] at h1
      omega
    have hnot2 : ¬ ModelTileableAt 2 M₄ := by
      intro h2
      have h0 : Tileable24 (scaleFootprint 2 (slice M₄ 0)) :=
        (modelTileableAt_iff_slices (by decide : 0 < 2) M₄).mp h2 0
      have hdvd := tileable24_card_dvd h0
      have hsl : slice M₄ 0 = {(0, 0)} := by
        ext ⟨x, y⟩; simp [mem_slice, M₄]
      rw [hsl, card_scaleFootprint] at hdvd
      norm_num at hdvd
    have hmain := min_scale_in_one_two_four M₄ hfc4.1
    have hmem : minTilingScale M₄ ∈ {s : ℕ | 0 < s ∧ ModelTileableAt s M₄} :=
      Nat.sInf_mem ⟨4, by decide, hmain.1⟩
    have hset := hmain.2.2.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hset
    have hmin4 : minTilingScale M₄ = 4 := by
      rcases hset with h1 | h2 | h4
      · exact absurd (h1 ▸ hmem.2) hnot1
      · exact absurd (h2 ▸ hmem.2) hnot2
      · exact h4
    exact ⟨M₄, hfc4, hmin4⟩

end LegoFourfold.NoScaleThree
