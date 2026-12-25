import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-! # Cups and caps of an abstract sign map -/

open Finset

namespace Heptagon
variable {P : Type*} [LinearOrder P]

/-- Among the signs of `xyz, xyw, xzw, yzw` there is at most one change. -/
def FourPointRule (R : P → P → P → Prop) : Prop := ∀ x y z w, x < y → y < z → z < w →
  ¬ (R x y z ∧ ¬ R x y w ∧ R x z w) ∧ ¬ (¬ R x y z ∧ R x y w ∧ ¬ R x z w) ∧
  ¬ (R x y z ∧ ¬ R x y w ∧ R y z w) ∧ ¬ (¬ R x y z ∧ R x y w ∧ ¬ R y z w) ∧
  ¬ (R x y z ∧ ¬ R x z w ∧ R y z w) ∧ ¬ (¬ R x y z ∧ R x z w ∧ ¬ R y z w) ∧
  ¬ (R x y w ∧ ¬ R x z w ∧ R y z w) ∧ ¬ (¬ R x y w ∧ R x z w ∧ ¬ R y z w)

def IsCup (R : P → P → P → Prop) (A : Finset P) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x < y → y < z → R x y z

def IsCap (R : P → P → P → Prop) (A : Finset P) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x < y → y < z → ¬ R x y z

def NoCup (R : P → P → P → Prop) (n : ℕ) (X : Finset P) : Prop :=
  ∀ A ⊆ X, IsCup R A → #A = n → False

theorem exists_last {D : Finset P} (h : D.Nonempty) : ∃ m ∈ D, ∀ a ∈ D, a ≤ m :=
  ⟨D.max' h, max'_mem _ _, fun _ ha => le_max' _ _ ha⟩

theorem exists_first {D : Finset P} (h : D.Nonempty) : ∃ m ∈ D, ∀ a ∈ D, m ≤ a :=
  ⟨D.min' h, min'_mem _ _, fun _ ha => min'_le _ _ ha⟩

variable {R : P → P → P → Prop}

theorem FourPointRule.ends {R : P → P → P → Prop} (hr : FourPointRule R) {x y z w : P} (xy : x < y)
    (yz : y < z) (zw : z < w) (a : R x y z) (d : R y z w) : R x y w ∧ R x z w := by
  obtain ⟨_, _, h3, _, h5, _⟩ := hr x y z w xy yz zw
  exact ⟨by_contra fun t => h3 ⟨a, t, d⟩, by_contra fun t => h5 ⟨a, t, d⟩⟩

theorem IsCup.insert_back {A : Finset P} (hA : IsCup R A) (hr : FourPointRule R) {p v b : P}
    (hp : p ∈ A) (hv : v ∈ A) (pv : p < v) (vb : v < b) (last : ∀ d ∈ A, d = v ∨ d ≤ p)
    (h : R p v b) : IsCup R (insert b A) := by
  have lt : ∀ d ∈ A, d < b := fun d hd => by
    rcases last d hd with rfl | t
    exacts [vb, (t.trans_lt pv).trans vb]
  have e1 : ∀ y ∈ A, y < v → R y v b := fun y hy yv => by
    rcases last y hy with rfl | t
    · exact absurd yv (lt_irrefl _)
    rcases eq_or_lt_of_le t with rfl | t
    · exact h
    · exact (hr.ends t pv vb (hA y hy p hp v hv t pv) h).2
  have e2 : ∀ x ∈ A, ∀ y ∈ A, x < y → R x y b := fun x hx y hy xy => by
    rcases last y hy with rfl | t
    · exact e1 x hx xy
    · have yv := t.trans_lt pv
      exact (hr.ends xy yv vb (hA x hx y hy v hv xy yv) (e1 y hy yv)).1
  intro x hx y hy z hz xy yz
  rcases mem_insert.mp hz with rfl | hz'
  · rcases mem_insert.mp hy with rfl | hy'
    · exact absurd yz (lt_irrefl _)
    rcases mem_insert.mp hx with rfl | hx'
    · exact absurd (xy.trans yz) (lt_irrefl _)
    exact e2 x hx' y hy' xy
  · rcases mem_insert.mp hy with rfl | hy'
    · exact absurd yz (lt_asymm (lt z hz'))
    rcases mem_insert.mp hx with rfl | hx'
    · exact absurd xy (lt_asymm (lt y hy'))
    exact hA x hx' y hy' z hz' xy yz

theorem IsCup.insert_front {A : Finset P} (hA : IsCup R A) (hr : FourPointRule R) {p v b : P}
    (hv : v ∈ A) (hb : b ∈ A) (vb : v < b) (pv : p < v) (first : ∀ d ∈ A, d = v ∨ b ≤ d)
    (h : R p v b) : IsCup R (insert p A) := by
  have lt : ∀ d ∈ A, p < d := fun d hd => by
    rcases first d hd with rfl | t
    exacts [pv, (pv.trans vb).trans_le t]
  have e1 : ∀ y ∈ A, v < y → R p v y := fun y hy vy => by
    rcases first y hy with rfl | t
    · exact absurd vy (lt_irrefl _)
    rcases eq_or_lt_of_le t with rfl | t
    · exact h
    · exact (hr.ends pv vb t h (hA v hv b hb y hy vb t)).1
  have e2 : ∀ x ∈ A, ∀ y ∈ A, x < y → R p x y := fun x hx y hy xy => by
    rcases first x hx with rfl | t
    · exact e1 y hy xy
    · have vx := vb.trans_le t
      exact (hr.ends pv vx xy (e1 x hx vx) (hA v hv x hx y hy vx xy)).2
  intro x hx y hy z hz xy yz
  rcases mem_insert.mp hx with rfl | hx'
  · rcases mem_insert.mp hy with rfl | hy'
    · exact absurd xy (lt_irrefl _)
    rcases mem_insert.mp hz with rfl | hz'
    · exact absurd (xy.trans yz) (lt_irrefl _)
    exact e2 y hy' z hz' yz
  · rcases mem_insert.mp hy with rfl | hy'
    · exact absurd xy (lt_asymm (lt x hx'))
    rcases mem_insert.mp hz with rfl | hz'
    · exact absurd yz (lt_asymm (lt y hy'))
    exact hA x hx' y hy' z hz' xy yz

section
variable {P : Type*} [LinearOrder P]

/-! ### Colours and convex 7-gons -/

/-- The signs of colour `c`: cups for `true`, caps for `false`. -/
def col (cup : P → P → P → Prop) (c : Bool) : P → P → P → Prop := fun x y z => (cup x y z ↔ c = true)

/-- No convex 7-gon: a cup and a cap with the same first and last point have at most 8 points together
(the two common points counted twice). -/
def NoSeven (cup : P → P → P → Prop) (Q : Finset P) : Prop :=
  ∀ A ⊆ Q, ∀ B ⊆ Q, IsCup cup A → IsCap cup B → ∀ a z, a < z → a ∈ A → z ∈ A → a ∈ B → z ∈ B →
    (∀ v ∈ A, a ≤ v ∧ v ≤ z) → (∀ v ∈ B, a ≤ v ∧ v ≤ z) → #A + #B ≤ 8

theorem IsCup.mono {R : P → P → P → Prop} {A B : Finset P} (h : IsCup R A) (hB : B ⊆ A) : IsCup R B :=
  fun x hx y hy z hz => h x (hB hx) y (hB hy) z (hB hz)

theorem FourPointRule.outer {R : P → P → P → Prop} (hr : FourPointRule R) {x y z w : P} (xy : x < y)
    (yz : y < z) (zw : z < w) (a : R x y z) (d : R y z w) : R x y w ∧ R x z w := hr.ends xy yz zw a d

theorem isCap_col {A : Finset P} : IsCup (col cup false) A ↔ IsCap cup A := by
  simp [IsCup, IsCap, col]

end

end Heptagon
