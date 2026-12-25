import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Heptagon.Covers

/-!
# From points of the plane to abstract signs

`S` is a finite set of points of the plane, no three on a line. One vertex `v` of its convex hull is taken as
the centre, and the other points are numbered in the order in which a ray from `v` meets them. For `i < j < k`
the triple is a *cup* if the middle point lies on the side of `v` of the line through the other two, and a cap
otherwise. (This is the same as sending `v` to infinity by a projective map and reading cups and caps there.)

Then
* the four-point rule holds,
* a cap together with `v` is a convex polygon, so without a convex 7-gon there is no 6-cap,
* a cup and a cap with the same first and last point are a convex polygon, so there is no `NoSeven` violation.

The result is `exists_signs`. Convexity and collinearity are Mathlib's `ConvexIndependent` and `Collinear`.
-/

open Finset Filter Topology

namespace Heptagon

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- No three points of `S` lie on a line. -/
def GeneralPosition (S : Finset Plane) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a, b, c} : Set Plane)

/-- `S` contains the vertices of a convex `k`-gon. -/
def HasConvex (k : ℕ) (S : Finset Plane) : Prop :=
  ∃ T ⊆ S, #T = k ∧ ConvexIndependent ℝ ((↑) : T → Plane)

theorem GeneralPosition.mono {S T : Finset Plane} (h : GeneralPosition S) (hT : T ⊆ S) : GeneralPosition T :=
  fun a ha b hb c hc => h a (hT ha) b (hT hb) c (hT hc)

theorem HasConvex.mono {k : ℕ} {S T : Finset Plane} (h : HasConvex k T) (hT : T ⊆ S) : HasConvex k S := by
  obtain ⟨U, hU, h1⟩ := h
  exact ⟨U, hU.trans hT, h1⟩

/-! ### The determinant of three points -/

/-- Twice the signed area of the triangle `a, b, c`; positive if they are in counterclockwise order. -/
def dt (a b c : Plane) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

theorem dt_rot (a b c : Plane) : dt a b c = dt b c a := by unfold dt; ring

theorem dt_swap (a b c : Plane) : dt a c b = - dt a b c := by unfold dt; ring

theorem dt_left (a b : Plane) : dt a b a = 0 := by unfold dt; ring

theorem dt_right (a b : Plane) : dt a b b = 0 := by unfold dt; ring

theorem collinear_of_dt {a b c : Plane} (hab : a ≠ b) (h : dt a b c = 0) :
    Collinear ℝ ({a, b, c} : Set Plane) := by
  have key : ∃ r : ℝ, c = r • (b - a) +ᵥ a := by
    unfold dt at h
    by_cases h0 : b 0 - a 0 = 0
    · have h1 : b 1 - a 1 ≠ 0 := by
        intro h1
        apply hab
        ext i
        fin_cases i
        · exact (sub_eq_zero.1 h0).symm
        · exact (sub_eq_zero.1 h1).symm
      have h2 : c 0 - a 0 = 0 := by
        have : (b 1 - a 1) * (c 0 - a 0) = 0 := by rw [h0] at h; linarith
        exact (mul_eq_zero.1 this).resolve_left h1
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · show c 0 = (c 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0
        rw [h0]; linarith
      · show c 1 = (c 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1
        rw [div_mul_cancel₀ _ h1]; ring
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · show c 0 = (c 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0
        rw [div_mul_cancel₀ _ h0]; ring
      · show c 1 = (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1
        have : (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) = c 1 - a 1 := by
          rw [div_mul_eq_mul_div, div_eq_iff h0]; linarith
        rw [this]; ring
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  refine ⟨b - a, fun p hp => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact key

theorem GeneralPosition.dt_ne {S : Finset Plane} (h : GeneralPosition S) {a b c : Plane} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : dt a b c ≠ 0 :=
  fun h0 => h a ha b hb c hc hab hac hbc (collinear_of_dt hab h0)

/-! ### Convex independence from lines -/

/-- `g` is an affine function of the coordinates. -/
def Aff (g : Plane → ℝ) : Prop := ∃ α β γ : ℝ, ∀ q, g q = α * q 0 + β * q 1 + γ

theorem aff_dt (a c : Plane) : Aff (dt a c) :=
  ⟨-(c 1 - a 1), c 0 - a 0, (c 1 - a 1) * a 0 - (c 0 - a 0) * a 1, fun q => by unfold dt; ring⟩

theorem Aff.neg {g : Plane → ℝ} (h : Aff g) : Aff fun q => - g q := by
  obtain ⟨α, β, γ, h⟩ := h
  exact ⟨-α, -β, -γ, fun q => by show - g q = _; rw [h]; ring⟩

/-- Every point of `T` is cut off from the others by a line. -/
def Separated (T : Finset Plane) : Prop :=
  ∀ p ∈ T, ∃ g, Aff g ∧ g p < 0 ∧ ∀ q ∈ T, q ≠ p → 0 ≤ g q

theorem Separated.mono {T U : Finset Plane} (h : Separated T) (hU : U ⊆ T) : Separated U := fun p hp => by
  obtain ⟨g, h1, h2, h3⟩ := h p (hU hp)
  exact ⟨g, h1, h2, fun q hq => h3 q (hU hq)⟩

theorem Separated.convexIndependent {T : Finset Plane} (h : Separated T) :
    ConvexIndependent ℝ ((↑) : T → Plane) := by
  have key : ConvexIndependent ℝ ((↑) : ↥(T : Set Plane) → Plane) := by
    rw [convexIndependent_set_iff_notMem_convexHull_sdiff]
    intro p hp hmem
    obtain ⟨g, ⟨α, β, γ, hg⟩, h1, h2⟩ := h p hp
    have hsub : (T : Set Plane) \ {p} ⊆ {q | 0 ≤ g q} := fun q hq => h2 q hq.1 hq.2
    have hconv : Convex ℝ {q | 0 ≤ g q} := by
      intro x hx y hy a b ha hb hab
      have hx' : 0 ≤ g x := hx
      have hy' : 0 ≤ g y := hy
      show 0 ≤ g (a • x + b • y)
      have e : g (a • x + b • y) = a * g x + b * g y := by
        have e0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
        have e1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
        have hb' : b = 1 - a := by linarith
        rw [hg, hg, hg, e0, e1, hb']
        ring
      rw [e]
      exact add_nonneg (mul_nonneg ha hx') (mul_nonneg hb hy')
    exact absurd (convexHull_min hsub hconv hmem) (not_le.2 h1)
  exact key

theorem Separated.hasConvex {k : ℕ} {S T : Finset Plane} (h : Separated T) (hT : T ⊆ S) (hk : k ≤ #T) :
    HasConvex k S := by
  obtain ⟨U, hU, hc⟩ := exists_subset_card_eq hk
  exact ⟨U, hU.trans hT, hc, (h.mono hU).convexIndependent⟩

/-- The value of an affine function at `q`, from its values at `a`, `z` and `v`. -/
theorem Aff.combine {g : Plane → ℝ} (h : Aff g) (v a z q : Plane) :
    dt v a z * g q = dt v q z * g a + dt v a q * g z - dt a q z * g v := by
  obtain ⟨α, β, γ, h⟩ := h
  rw [h, h, h, h]
  unfold dt
  ring

/-! ### Points around a centre -/

section Fan

variable {ι : Type*} [LinearOrder ι]

/-- The neighbours in `A` of an inner element `b`. -/
theorem exists_neighbours {A : Finset ι} {a b z : ι} (ha : a ∈ A) (hz : z ∈ A) (hab : a < b) (hbz : b < z) :
    ∃ a' ∈ A, ∃ c' ∈ A, a' < b ∧ b < c' ∧ ∀ q ∈ A, q ≠ b → q ≤ a' ∨ c' ≤ q := by
  obtain ⟨a', ha', h1⟩ := exists_last (D := A.filter (· < b)) ⟨a, mem_filter.2 ⟨ha, hab⟩⟩
  obtain ⟨c', hc', h2⟩ := exists_first (D := A.filter (b < ·)) ⟨z, mem_filter.2 ⟨hz, hbz⟩⟩
  obtain ⟨g1, g2⟩ := mem_filter.1 ha'
  obtain ⟨g3, g4⟩ := mem_filter.1 hc'
  refine ⟨a', g1, c', g3, g2, g4, fun q hq hqb => ?_⟩
  rcases lt_or_gt_of_ne hqb with h | h
  · exact Or.inl (h1 q (mem_filter.2 ⟨hq, h⟩))
  · exact Or.inr (h2 q (mem_filter.2 ⟨hq, h⟩))

variable {v : Plane} {p : ι → Plane}

/-- The first point of `C` is cut off by the line through `v` and the second one. -/
theorem first_sep (hf : ∀ i j, i < j → 0 < dt v (p i) (p j)) {C : Finset ι} {a z : ι} (hz : z ∈ C)
    (haz : a < z) (hal : ∀ q ∈ C, a ≤ q) :
    ∃ g, Aff g ∧ g (p a) < 0 ∧ 0 ≤ g v ∧ ∀ q ∈ C, q ≠ a → 0 ≤ g (p q) := by
  obtain ⟨c, hc, hcl⟩ := exists_first (D := C.erase a) ⟨z, mem_erase.2 ⟨haz.ne', hz⟩⟩
  have hac : a < c := lt_of_le_of_ne (hal c (mem_of_mem_erase hc)) (ne_of_mem_erase hc).symm
  refine ⟨dt v (p c), aff_dt _ _, ?_, (dt_left _ _).ge, fun q hq hqa => ?_⟩
  · rw [dt_swap]; exact neg_neg_of_pos (hf a c hac)
  · rcases (hcl q (mem_erase.2 ⟨hqa, hq⟩)).eq_or_lt with rfl | h
    · exact (dt_right _ _).ge
    · exact (hf c q h).le

/-- The last point of `C` is cut off by the line through `v` and the last but one. -/
theorem last_sep (hf : ∀ i j, i < j → 0 < dt v (p i) (p j)) {C : Finset ι} {a z : ι} (ha : a ∈ C)
    (haz : a < z) (hzl : ∀ q ∈ C, q ≤ z) :
    ∃ g, Aff g ∧ g (p z) < 0 ∧ 0 ≤ g v ∧ ∀ q ∈ C, q ≠ z → 0 ≤ g (p q) := by
  obtain ⟨c, hc, hcl⟩ := exists_last (D := C.erase z) ⟨a, mem_erase.2 ⟨haz.ne, ha⟩⟩
  have hcz : c < z := lt_of_le_of_ne (hzl c (mem_of_mem_erase hc)) (ne_of_mem_erase hc)
  refine ⟨fun q => - dt v (p c) q, (aff_dt _ _).neg, neg_neg_of_pos (hf c z hcz), ?_, fun q hq hqz => ?_⟩
  · show 0 ≤ - dt v (p c) v
    rw [dt_left, neg_zero]
  · show 0 ≤ - dt v (p c) (p q)
    rw [← dt_swap]
    rcases (hcl q (mem_erase.2 ⟨hqz, hq⟩)).eq_or_lt with rfl | h
    · exact (dt_right _ _).ge
    · exact (hf q c h).le

/-- An inner point of a cap is cut off by the line through its neighbours, with `v` on the other side. -/
theorem cap_sep (hf : ∀ i j, i < j → 0 < dt v (p i) (p j)) {B : Finset ι}
    (hB : ∀ i ∈ B, ∀ j ∈ B, ∀ k ∈ B, i < j → j < k → 0 < dt (p i) (p j) (p k)) {a b z : ι} (ha : a ∈ B)
    (hb : b ∈ B) (hz : z ∈ B) (hab : a < b) (hbz : b < z) :
    ∃ g, Aff g ∧ g (p b) < 0 ∧ 0 ≤ g v ∧ ∀ q ∈ B, q ≠ b → 0 ≤ g (p q) := by
  obtain ⟨a', ha', c', hc', h1, h2, h3⟩ := exists_neighbours ha hz hab hbz
  refine ⟨dt (p a') (p c'), aff_dt _ _, ?_, ?_, fun q hq hqb => ?_⟩
  · rw [dt_swap]; exact neg_neg_of_pos (hB a' ha' b hb c' hc' h1 h2)
  · rw [← dt_rot]; exact (hf a' c' (h1.trans h2)).le
  · rcases h3 q hq hqb with h | h
    · rcases h.eq_or_lt with rfl | h
      · exact (dt_left _ _).ge
      · rw [← dt_rot]; exact (hB q hq a' ha' c' hc' h (h1.trans h2)).le
    · rcases h.eq_or_lt with rfl | h
      · exact (dt_right _ _).ge
      · exact (hB a' ha' c' hc' q hq (h1.trans h2) h).le

/-- An inner point of a cup is cut off by the line through its neighbours, with `v` on the same side. -/
theorem cup_sep (hf : ∀ i j, i < j → 0 < dt v (p i) (p j)) {A : Finset ι}
    (hA : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i < j → j < k → dt (p i) (p j) (p k) < 0) {a b z : ι} (ha : a ∈ A)
    (hb : b ∈ A) (hz : z ∈ A) (hab : a < b) (hbz : b < z) :
    ∃ g, Aff g ∧ g (p b) < 0 ∧ g v ≤ 0 ∧ ∀ q ∈ A, q ≠ b → 0 ≤ g (p q) := by
  obtain ⟨a', ha', c', hc', h1, h2, h3⟩ := exists_neighbours ha hz hab hbz
  refine ⟨fun q => - dt (p a') (p c') q, (aff_dt _ _).neg, ?_, ?_, fun q hq hqb => ?_⟩
  · show - dt (p a') (p c') (p b) < 0
    rw [← dt_swap]; exact hA a' ha' b hb c' hc' h1 h2
  · show - dt (p a') (p c') v ≤ 0
    rw [← dt_rot]; exact neg_nonpos.2 (hf a' c' (h1.trans h2)).le
  · show 0 ≤ - dt (p a') (p c') (p q)
    rw [neg_nonneg]
    rcases h3 q hq hqb with h | h
    · rcases h.eq_or_lt with rfl | h
      · exact (dt_left _ _).le
      · rw [← dt_rot]; exact (hA q hq a' ha' c' hc' h (h1.trans h2)).le
    · rcases h.eq_or_lt with rfl | h
      · exact (dt_right _ _).le
      · exact (hA a' ha' c' hc' q hq (h1.trans h2) h).le

/-- **A cap and the centre form a convex polygon.** -/
theorem separated_cap (hf : ∀ i j, i < j → 0 < dt v (p i) (p j)) {C : Finset ι}
    (hC : ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k → 0 < dt (p i) (p j) (p k)) {a z : ι} (ha : a ∈ C)
    (hz : z ∈ C) (haz : a < z) (hal : ∀ q ∈ C, a ≤ q) (hzl : ∀ q ∈ C, q ≤ z) :
    Separated (insert v (C.image p)) := by
  intro x hx
  rcases mem_insert.1 hx with rfl | hx
  · refine ⟨fun q => - dt (p a) (p z) q, (aff_dt _ _).neg, ?_, fun q hq hqx => ?_⟩
    · show - dt (p a) (p z) x < 0
      rw [← dt_rot]; exact neg_neg_of_pos (hf a z haz)
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 ((mem_insert.1 hq).resolve_left hqx)
      show 0 ≤ - dt (p a) (p z) (p j)
      rw [← dt_swap]
      rcases (hal j hj).eq_or_lt with rfl | h1
      · exact le_of_eq (by unfold dt; ring)
      rcases (hzl j hj).eq_or_lt with rfl | h2
      · exact (dt_right _ _).ge
      exact (hC a ha j hj z hz h1 h2).le
  · obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
    have key : ∃ g, Aff g ∧ g (p b) < 0 ∧ 0 ≤ g v ∧ ∀ q ∈ C, q ≠ b → 0 ≤ g (p q) := by
      rcases (hal b hb).eq_or_lt with rfl | h1
      · exact first_sep hf hz haz hal
      rcases (hzl b hb).eq_or_lt with rfl | h2
      · exact last_sep hf ha haz hzl
      exact cap_sep hf hC ha hb hz h1 h2
    obtain ⟨g, g1, g2, g3, g4⟩ := key
    refine ⟨g, g1, g2, fun q hq hqb => ?_⟩
    rcases mem_insert.1 hq with rfl | hq
    · exact g3
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hq
      exact g4 j hj fun h => hqb (h ▸ rfl)

/-- **A cup and a cap with the same ends form a convex polygon.** -/
theorem separated_cup_cap (hf : ∀ i j, i < j → 0 < dt v (p i) (p j)) {A B : Finset ι}
    (hA : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i < j → j < k → dt (p i) (p j) (p k) < 0)
    (hB : ∀ i ∈ B, ∀ j ∈ B, ∀ k ∈ B, i < j → j < k → 0 < dt (p i) (p j) (p k)) {a z : ι} (haz : a < z)
    (haA : a ∈ A) (hzA : z ∈ A) (haB : a ∈ B) (hzB : z ∈ B) (hAl : ∀ q ∈ A, a ≤ q ∧ q ≤ z)
    (hBl : ∀ q ∈ B, a ≤ q ∧ q ≤ z) : Separated ((A ∪ B).image p) := by
  have hl : ∀ q ∈ A ∪ B, a ≤ q ∧ q ≤ z := fun q hq => (mem_union.1 hq).elim (hAl q) (hBl q)
  have haz' := hf a z haz
  intro x hx
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
  suffices key : ∃ g, Aff g ∧ g (p b) < 0 ∧ ∀ q ∈ A ∪ B, q ≠ b → 0 ≤ g (p q) by
    obtain ⟨g, g1, g2, g3⟩ := key
    refine ⟨g, g1, g2, fun q hq hqb => ?_⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hq
    exact g3 j hj fun h => hqb (h ▸ rfl)
  rcases (hl b hb).1.eq_or_lt with rfl | h1
  · obtain ⟨g, g1, g2, _, g4⟩ := first_sep hf (mem_union_left B hzA) haz fun q hq => (hl q hq).1
    exact ⟨g, g1, g2, g4⟩
  rcases (hl b hb).2.eq_or_lt with rfl | h2
  · obtain ⟨g, g1, g2, _, g4⟩ := last_sep hf (mem_union_left B haA) haz fun q hq => (hl q hq).2
    exact ⟨g, g1, g2, g4⟩
  rcases mem_union.1 hb with hb | hb
  · obtain ⟨g, g1, g2, g3, g4⟩ := cup_sep hf hA haA hb hzA h1 h2
    refine ⟨g, g1, g2, fun q hq hqb => ?_⟩
    rcases mem_union.1 hq with hq | hq
    · exact g4 q hq hqb
    rcases (hBl q hq).1.eq_or_lt with rfl | h3
    · exact g4 a haA hqb
    rcases (hBl q hq).2.eq_or_lt with rfl | h4
    · exact g4 q hzA hqb
    have e := g1.combine v (p a) (p z) (p q)
    have e1 := mul_nonneg (hf q z h4).le (g4 a haA h1.ne)
    have e2 := mul_nonneg (hf a q h3).le (g4 z hzA h2.ne')
    have e3 := mul_nonneg (hB a haB q hq z hzB h3 h4).le (neg_nonneg.2 g3)
    exact nonneg_of_mul_nonneg_right (by rw [e]; linarith) haz'
  · obtain ⟨g, g1, g2, g3, g4⟩ := cap_sep hf hB haB hb hzB h1 h2
    refine ⟨g, g1, g2, fun q hq hqb => ?_⟩
    rcases mem_union.1 hq with hq | hq
    swap
    · exact g4 q hq hqb
    rcases (hAl q hq).1.eq_or_lt with rfl | h3
    · exact g4 a haB hqb
    rcases (hAl q hq).2.eq_or_lt with rfl | h4
    · exact g4 q hzB hqb
    have e := g1.combine v (p a) (p z) (p q)
    have e1 := mul_nonneg (hf q z h4).le (g4 a haB h1.ne)
    have e2 := mul_nonneg (hf a q h3).le (g4 z hzB h2.ne')
    have e3 := mul_nonneg (neg_nonneg.2 (hA a haA q hq z hzA h3 h4).le) g3
    exact nonneg_of_mul_nonneg_right (by rw [e]; linarith) haz'

/-! ### The four-point rule -/

theorem sign_mid {r s t x m y : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (h : r * m = s * x + t * y) :
    ¬ (x < 0 ∧ ¬ m < 0 ∧ y < 0) ∧ ¬ (¬ x < 0 ∧ m < 0 ∧ ¬ y < 0) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have := mul_nonneg hr.le (not_lt.1 h2)
    have := mul_neg_of_pos_of_neg hs h1
    have := mul_neg_of_pos_of_neg ht h3
    linarith
  · rintro ⟨h1, h2, h3⟩
    have := mul_neg_of_pos_of_neg hr h2
    have := mul_nonneg hs.le (not_lt.1 h1)
    have := mul_nonneg ht.le (not_lt.1 h3)
    linarith

/-- Points numbered by their direction from `v` obey the four-point rule. -/
theorem fourPointRule_dt (hf : ∀ i j, i < j → 0 < dt v (p i) (p j)) :
    FourPointRule fun i j k => dt (p i) (p j) (p k) < 0 := by
  intro a b c d hab hbc hcd
  have ab := hf a b hab
  have bc := hf b c hbc
  have cd := hf c d hcd
  have ac := hf a c (hab.trans hbc)
  have bd := hf b d (hbc.trans hcd)
  have ad := hf a d (hab.trans (hbc.trans hcd))
  obtain ⟨h1, h2⟩ := sign_mid (x := dt (p a) (p b) (p c)) (m := dt (p a) (p b) (p d))
    (y := dt (p a) (p c) (p d)) ac ad ab (by unfold dt; ring)
  obtain ⟨h3, h4⟩ := sign_mid (x := dt (p a) (p b) (p c)) (m := dt (p a) (p b) (p d))
    (y := dt (p b) (p c) (p d)) bc bd ab (by unfold dt; ring)
  obtain ⟨h5, h6⟩ := sign_mid (x := dt (p a) (p b) (p c)) (m := dt (p a) (p c) (p d))
    (y := dt (p b) (p c) (p d)) bc cd ac (by unfold dt; ring)
  obtain ⟨h7, h8⟩ := sign_mid (x := dt (p a) (p b) (p d)) (m := dt (p a) (p c) (p d))
    (y := dt (p b) (p c) (p d)) bd cd ad (by unfold dt; ring)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end Fan

/-! ### The numbering -/

/-- A finite set has a point `v` and a linear function (here `x + ε y`) that is smallest only at `v`. -/
theorem exists_vertex {S : Finset Plane} (hS : S.Nonempty) :
    ∃ v ∈ S, ∃ ε : ℝ, ∀ q ∈ S, q ≠ v → 0 < (q 0 - v 0) + ε * (q 1 - v 1) := by
  obtain ⟨v, hv, hmin⟩ := S.exists_min_image (fun q => toLex (q 0, q 1)) hS
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ S, q ≠ v → 0 < (q 0 - v 0) + ε * (q 1 - v 1) := by
    refine (eventually_all_finset S).2 fun q hq => ?_
    rcases Prod.Lex.toLex_le_toLex.1 (hmin q hq) with h | ⟨h, h'⟩
    · have h : v 0 < q 0 := h
      have hc : ContinuousAt (fun ε : ℝ => (q 0 - v 0) + ε * (q 1 - v 1)) 0 := by fun_prop
      have h1 := (continuousAt_const (y := (0 : ℝ))).eventually_lt hc (by simpa using h)
      exact (h1.filter_mono nhdsWithin_le_nhds).mono fun ε hε _ => hε
    · have h : v 0 = q 0 := h
      have h' : v 1 ≤ q 1 := h'
      filter_upwards [self_mem_nhdsWithin] with ε hε hqv
      have h1 : v 1 ≠ q 1 := by
        intro h1
        apply hqv
        ext i
        fin_cases i
        · exact h.symm
        · exact h1.symm
      have h2 : 0 < q 1 - v 1 := sub_pos.2 (lt_of_le_of_ne h' h1)
      have h3 := mul_pos (show (0 : ℝ) < ε from hε) h2
      linarith
  obtain ⟨ε, hε⟩ := key.exists
  exact ⟨v, hv, ε, hε⟩

/-- A point `v` of `S` and a numbering of the others in counterclockwise order around `v`, all within a
half-plane. -/
theorem exists_fan {n : ℕ} {S : Finset Plane} (hS : GeneralPosition S) (hn : #S = n + 1) :
    ∃ v ∈ S, ∃ p : Fin n → Plane, (∀ i, p i ∈ S ∧ p i ≠ v) ∧ ∀ i j, i < j → 0 < dt v (p i) (p j) := by
  obtain ⟨v, hv, ε, hε⟩ := exists_vertex (card_pos.1 (by omega : 0 < #S))
  set X : Plane → ℝ := fun q => (q 0 - v 0) + ε * (q 1 - v 1) with hX
  set t : Plane → ℝ := fun q => (q 1 - v 1) / X q with ht
  have hpos : ∀ q ∈ S.erase v, 0 < X q := fun q hq => hε q (mem_of_mem_erase hq) (ne_of_mem_erase hq)
  have hdt : ∀ q r, dt v q r = (r 1 - v 1) * X q - (q 1 - v 1) * X r := fun q r => by
    simp only [hX]; unfold dt; ring
  have hinj : Set.InjOn t (S.erase v : Finset Plane) := by
    intro q hq r hr h
    by_contra hqr
    refine hS.dt_ne hv (mem_of_mem_erase hq) (mem_of_mem_erase hr) (ne_of_mem_erase hq).symm
      (ne_of_mem_erase hr).symm hqr ?_
    have h1 := (div_eq_div_iff (hpos q hq).ne' (hpos r hr).ne').1 h
    rw [hdt]; linarith
  have hcard : #((S.erase v).image t) = n := by
    rw [card_image_of_injOn hinj, card_erase_of_mem hv, hn]; rfl
  have hex : ∀ i : Fin n, ∃ q ∈ S.erase v, t q = ((S.erase v).image t).orderEmbOfFin hcard i := fun i =>
    mem_image.1 (orderEmbOfFin_mem _ hcard i)
  choose p hp hpt using hex
  refine ⟨v, hv, p, fun i => ⟨mem_of_mem_erase (hp i), ne_of_mem_erase (hp i)⟩, fun i j hij => ?_⟩
  have h1 : t (p i) < t (p j) := by
    rw [hpt, hpt]
    exact (((S.erase v).image t).orderEmbOfFin hcard).strictMono hij
  have h2 := (div_lt_div_iff₀ (hpos _ (hp i)) (hpos _ (hp j))).1 h1
  rw [hdt]; linarith

/-! ### The signs of a set of points -/

/-- The signs of `n` points of the plane, no three on a line and no two on a vertical line, numbered from left to
right: `t i` are the abscissae, `h i` the ordinates, and `cup i j k` says that the point `j` lies below the
segment from `i` to `k`. The published theorems about cups and caps speak about such signs. -/
def Planar {n : ℕ} (cup : Fin n → Fin n → Fin n → Prop) : Prop :=
  ∃ t h : Fin n → ℝ, StrictMono t ∧ ∀ i j k, i < j → j < k →
    (h j - h i) * (t k - t j) ≠ (h k - h j) * (t j - t i) ∧
    (cup i j k ↔ (h j - h i) * (t k - t j) < (h k - h j) * (t j - t i))

/-- Seen from the point `v`, the points `p i` have planar signs: the projective map that sends `v` to infinity. -/
theorem planar_of_fan {n : ℕ} {v : Plane} {p : Fin n → Plane} (hf : ∀ i j, i < j → 0 < dt v (p i) (p j))
    (hne : ∀ i j k, i < j → j < k → dt (p i) (p j) (p k) ≠ 0) :
    Planar fun i j k => dt (p i) (p j) (p k) < 0 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · refine ⟨fun i => ((i : ℕ) : ℝ), fun _ => 0, fun i j hij => Nat.cast_lt.2 hij, fun i j k hij hjk => ?_⟩
    have h1 : (i : ℕ) < j := hij
    have h2 : (j : ℕ) < k := hjk
    have := k.isLt
    omega
  set a : Plane := p ⟨0, by omega⟩ with ha
  set z : Plane := p ⟨n - 1, by omega⟩ with hz
  have h0 : ∀ i, 0 ≤ dt v a (p i) := fun i => by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · rw [show i = ⟨0, by omega⟩ from Fin.ext h, ← ha, dt_right]
    · exact (hf ⟨0, by omega⟩ i h).le
  have h1 : ∀ i, 0 ≤ dt v (p i) z := fun i => by
    rcases Nat.lt_or_ge (i : ℕ) (n - 1) with h | h
    · exact (hf i ⟨n - 1, by omega⟩ h).le
    · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by have := i.isLt; show (i : ℕ) = n - 1; omega), ← hz, dt_right]
  have hD : 0 < dt v a z := hf ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (by show 0 < n - 1; omega)
  set x : Fin n → ℝ := fun i => dt v a (p i) + dt v (p i) z with hx
  have hxp : ∀ i, 0 < x i := fun i => by
    refine lt_of_le_of_ne (add_nonneg (h0 i) (h1 i)) fun h => ?_
    have e1 : dt v a (p i) = 0 := le_antisymm (by linarith [h1 i, show x i = _ from rfl]) (h0 i)
    have e2 : dt v (p i) z = 0 := by linarith [show x i = dt v a (p i) + dt v (p i) z from rfl]
    rcases Nat.eq_zero_or_pos (i : ℕ) with h' | h'
    · rw [show i = ⟨0, by omega⟩ from Fin.ext h', ← ha] at e2
      exact hD.ne' e2
    · exact (hf ⟨0, by omega⟩ i h').ne' e1
  have key : ∀ i j, dt v a (p j) * x i - dt v a (p i) * x j = dt v a z * dt v (p i) (p j) := fun i j => by
    simp only [hx]; unfold dt; ring
  have key3 : ∀ i j k, dt v a z * dt (p i) (p j) (p k)
      = (dt v a (p j) * x i - dt v a (p i) * x j) + (dt v a (p k) * x j - dt v a (p j) * x k)
        - (dt v a (p k) * x i - dt v a (p i) * x k) := fun i j k => by
    rw [key, key, key]; unfold dt; ring
  have main : ∀ i j k, ((-1 / x j - -1 / x i) * (dt v a (p k) / x k - dt v a (p j) / x j)
      - (-1 / x k - -1 / x j) * (dt v a (p j) / x j - dt v a (p i) / x i)) * (x i * x j * x k)
        = dt v a z * dt (p i) (p j) (p k) := fun i j k => by
    have g1 := (hxp i).ne'
    have g2 := (hxp j).ne'
    have g3 := (hxp k).ne'
    rw [key3]; field_simp; ring
  refine ⟨fun i => dt v a (p i) / x i, fun i => -1 / x i, fun i j hij => ?_, fun i j k hij hjk => ?_⟩
  · show dt v a (p i) / x i < dt v a (p j) / x j
    rw [div_lt_div_iff₀ (hxp i) (hxp j)]
    linarith [key i j, mul_pos hD (hf i j hij)]
  · have hm := main i j k
    have hpos : 0 < x i * x j * x k := mul_pos (mul_pos (hxp i) (hxp j)) (hxp k)
    constructor
    · intro h
      rw [sub_eq_zero.2 h, zero_mul] at hm
      exact mul_ne_zero hD.ne' (hne i j k hij hjk) hm.symm
    · rw [← sub_neg (a := _ * _)]
      constructor
      · intro h
        by_contra h'
        have := mul_nonneg (not_lt.1 h') hpos.le
        rw [hm] at this
        linarith [mul_neg_of_pos_of_neg hD h]
      · intro h
        by_contra h'
        have := mul_neg_of_neg_of_pos h hpos
        rw [hm] at this
        linarith [mul_nonneg hD.le (not_lt.1 h')]

/-- **From points to signs.** A set of `n + 1` points of the plane, no three on a line and without a convex
7-gon, gives signs on `n` numbered points that obey the four-point rule and have neither a 6-cap nor a cup
and a cap with common ends that form a convex 7-gon. -/
theorem exists_signs {n : ℕ} {S : Finset Plane} (hS : GeneralPosition S) (hn : #S = n + 1)
    (h7 : ¬ HasConvex 7 S) :
    ∃ cup : Fin n → Fin n → Fin n → Prop, Planar cup ∧
      FourPointRule cup ∧ NoCup (col cup false) 6 univ ∧ NoSeven cup univ := by
  obtain ⟨v, hv, p, hp, hf⟩ := exists_fan hS hn
  have hinj : Function.Injective p := by
    intro i j h
    by_contra hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · have := hf i j h1
      rw [h, dt_right] at this
      exact lt_irrefl _ this
    · have := hf j i h1
      rw [h, dt_right] at this
      exact lt_irrefl _ this
  have hcapdt : ∀ B : Finset (Fin n), IsCap (fun i j k => dt (p i) (p j) (p k) < 0) B →
      ∀ i ∈ B, ∀ j ∈ B, ∀ k ∈ B, i < j → j < k → 0 < dt (p i) (p j) (p k) := by
    intro B hB i hi j hj k hk hij hjk
    exact lt_of_le_of_ne (not_lt.1 (hB i hi j hj k hk hij hjk))
      (hS.dt_ne (hp i).1 (hp j).1 (hp k).1 (hinj.ne hij.ne) (hinj.ne (hij.trans hjk).ne)
        (hinj.ne hjk.ne)).symm
  have himg : ∀ B : Finset (Fin n), B.image p ⊆ S := fun B x hx => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    exact (hp i).1
  refine ⟨fun i j k => dt (p i) (p j) (p k) < 0, planar_of_fan hf fun i j k hij hjk =>
    hS.dt_ne (hp i).1 (hp j).1 (hp k).1 (hinj.ne hij.ne) (hinj.ne (hij.trans hjk).ne) (hinj.ne hjk.ne),
    fourPointRule_dt hf, ?_, ?_⟩
  · intro C _ hC hC6
    obtain ⟨a, z, haz⟩ : ∃ a z, a ∈ C ∧ z ∈ C ∧ a < z ∧ (∀ q ∈ C, a ≤ q) ∧ ∀ q ∈ C, q ≤ z := by
      have hne : C.Nonempty := card_pos.1 (by omega)
      exact ⟨C.min' hne, C.max' hne, C.min'_mem hne, C.max'_mem hne,
        C.min'_lt_max'_of_card (by omega), fun q hq => C.min'_le q hq, fun q hq => C.le_max' q hq⟩
    obtain ⟨ha, hz, haz, hal, hzl⟩ := haz
    have hvC : v ∉ C.image p := fun h => by
      obtain ⟨i, _, h⟩ := mem_image.1 h
      exact (hp i).2 h
    refine h7 ((separated_cap hf (hcapdt C (isCap_col.1 hC)) ha hz haz hal hzl).hasConvex
      (insert_subset hv (himg C)) ?_)
    rw [card_insert_of_notMem hvC, card_image_of_injective _ hinj, hC6]
  · intro A _ B _ hA hB a z haz haA hzA haB hzB hAl hBl
    by_contra hcon
    refine h7 ((separated_cup_cap hf hA (hcapdt B hB) haz haA hzA haB hzB hAl hBl).hasConvex (himg _) ?_)
    have h2 : A ∩ B ⊆ {a, z} := by
      intro q hq
      obtain ⟨hqA, hqB⟩ := mem_inter.1 hq
      rw [mem_insert, mem_singleton]
      by_contra hne
      rw [not_or] at hne
      have h3 := lt_of_le_of_ne (hAl q hqA).1 (Ne.symm hne.1)
      have h4 := lt_of_le_of_ne (hAl q hqA).2 hne.2
      exact hB a haB q hqB z hzB h3 h4 (hA a haA q hqA z hzA h3 h4)
    have h3 := card_le_card h2
    rw [card_pair haz.ne] at h3
    have h4 := card_union_add_card_inter A B
    rw [card_image_of_injective _ hinj]
    omega

end Heptagon
