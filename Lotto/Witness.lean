import Lotto.Basic
import Mathlib.Data.Fin.VecNotation

/-!
An additional direct check of witness-31.txt, using the same one-based numbers.
Theorem witness31_valid proves block sizes, inclusion and the universal draw condition.
-/

namespace Lotto
open Finset

def witness31 : Fin 6 → Finset ℕ := ![
  {1,6,7,8,9,10,11,12,13,14,15},
  {2,3,6,7,8,9,16,17,18,19,20},
  {4,5,6,7,8,9,16,17,18,19,20},
  {10,11,12,13,14,15,16,17,18,19,20},
  {1,2,3,4,5,10,11,12,13,14,15},
  {21,22,23,24,25,26,27,28,29,30,31}]

namespace Witness

private def A : Finset ℕ := {1}
private def B : Finset ℕ := {2,3}
private def C : Finset ℕ := {4,5}
private def X : Finset ℕ := {6,7,8,9}
private def Y : Finset ℕ := {10,11,12,13,14,15}
private def Z : Finset ℕ := {16,17,18,19,20}
private def R : Finset ℕ := {21,22,23,24,25,26,27,28,29,30,31}

private theorem part (D : Finset ℕ) {U V : Finset ℕ} (h : Disjoint U V) :
    (D ∩ (U ∪ V)).card = (D ∩ U).card + (D ∩ V).card := by
  rw [inter_union_distrib_left]
  exact card_union_of_disjoint (h.mono inter_subset_right inter_subset_right)

theorem cover (D : Finset ℕ) (hD : D ⊆ (range 32).erase 0) (hd : D.card = 6) :
    ∃ i, 3 ≤ (D ∩ witness31 i).card := by
  have eq : (range 32).erase 0 = A ∪ B ∪ C ∪ X ∪ Y ∪ Z ∪ R := by decide
  have ht := inter_eq_left.mpr hD
  rw [eq] at ht
  rw [← ht] at hd
  repeat rw [part D (by decide)] at hd
  have ha : (D ∩ A).card ≤ 1 := by
    apply (card_le_card inter_subset_right).trans
    decide
  by_contra! h
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  have h₅ := h 5
  rw [show witness31 0 = A ∪ X ∪ Y by decide] at h₀
  rw [show witness31 1 = B ∪ X ∪ Z by decide] at h₁
  rw [show witness31 2 = C ∪ X ∪ Z by decide] at h₂
  rw [show witness31 3 = Y ∪ Z by decide] at h₃
  rw [show witness31 4 = A ∪ B ∪ C ∪ Y by decide] at h₄
  rw [show witness31 5 = R by decide] at h₅
  repeat rw [part D (by decide)] at h₀
  repeat rw [part D (by decide)] at h₁
  repeat rw [part D (by decide)] at h₂
  repeat rw [part D (by decide)] at h₃
  repeat rw [part D (by decide)] at h₄
  omega

end Witness

theorem witness31_valid :
    (∀ i, witness31 i ⊆ (range 32).erase 0 ∧ (witness31 i).card = 11) ∧
    ∀ D : Finset ℕ, D ⊆ (range 32).erase 0 → D.card = 6 →
      ∃ i, 3 ≤ (D ∩ witness31 i).card := by
  exact ⟨by decide, Witness.cover⟩

end Lotto
