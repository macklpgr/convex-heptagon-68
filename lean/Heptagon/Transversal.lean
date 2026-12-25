import Heptagon.Plane

/-!
# From a transversal of 22 points to 68 points

`sixtyEight_of_transversal`: if 22 points meet every six-cup (Theorem 1 of the paper) and a set without six-cups,
six-caps and convex heptagons has at most 44 points (Theorem 1.3 of Rey González), then 68 points of the plane, no
three on a line, contain a convex heptagon. Both statements are hypotheses here. They are asked only for the signs of
67 points of the plane.
-/

open Finset

namespace Heptagon

theorem sixtyEight_of_transversal
    (transversal : ∀ cup : Fin 67 → Fin 67 → Fin 67 → Prop, Planar cup → NoCup (col cup false) 6 univ →
      NoSeven cup univ → ∃ T : Finset (Fin 67), #T ≤ 22 ∧ ∀ A, #A = 6 → IsCup cup A → ∃ v ∈ A, v ∈ T)
    (bound44 : ∀ (cup : Fin 67 → Fin 67 → Fin 67 → Prop) (K : Finset (Fin 67)), Planar cup →
      NoCup (col cup false) 6 K → NoCup cup 6 K → NoSeven cup K → #K ≤ 44)
    (S : Finset Plane) (hS : GeneralPosition S) (h68 : 68 ≤ #S) : HasConvex 7 S := by
  obtain ⟨U, hUS, hU⟩ := exists_subset_card_eq h68
  by_contra hcon
  obtain ⟨cup, hp, _, h6, h7⟩ := exists_signs (n := 67) (hS.mono hUS) hU fun h => hcon (h.mono hUS)
  obtain ⟨T, hT, hmeet⟩ := transversal cup hp h6 h7
  have hK : #(univ \ T) ≤ 44 := by
    refine bound44 cup _ hp (fun A hA => h6 A (hA.trans (subset_univ _))) (fun A hA hc h => ?_)
      fun A hA B hB => h7 A (hA.trans (subset_univ _)) B (hB.trans (subset_univ _))
    obtain ⟨v, hv, hvT⟩ := hmeet A h hc
    exact (mem_sdiff.1 (hA hv)).2 hvT
  have h1 := card_sdiff_add_card_eq_card (subset_univ T)
  rw [card_univ, Fintype.card_fin] at h1
  omega

end Heptagon

#print axioms Heptagon.sixtyEight_of_transversal
