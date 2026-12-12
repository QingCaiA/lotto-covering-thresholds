import Lotto.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Range

/-!
The endpoint constructions in Section 2 of the main note and Section 1 of the
extension. Each membership type is allocated a fresh interval. The proof below
tracks the possible draw counts on those intervals as well as the block sizes.
-/

namespace Lotto
open Finset
namespace Construction

/-- Adding a new block on fresh points raises the draw size by two. -/
theorem extend {v k b m : ℕ} (h : Feasible v k b m) :
    Feasible (v+k) k (b+1) (m+2) := by
  obtain ⟨B, hsize, hcover⟩ := h
  let U := range (v+k) \ range v
  have hU : U.card = k := by
    unfold U
    rw [card_sdiff (range_mono (show v ≤ v+k by omega)), card_range, card_range]
    omega
  let B' : Fin (b+1) → Finset ℕ := Fin.lastCases U B
  refine ⟨B', ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [B'] using hU.le
    | cast i => simpa [B'] using hsize i
  intro D hD hd
  have eq : D ∩ U = D \ range v := by
    unfold U
    rw [← inter_sdiff_assoc, inter_eq_left.mpr hD]
  by_cases hnew : 3 ≤ (D \ range v).card
  · exact ⟨Fin.last b, by simpa [B', eq] using hnew⟩
  have hn : m ≤ (D ∩ range v).card := by
    have := card_sdiff_add_card_inter D (range v)
    omega
  obtain ⟨E, hE, em⟩ := exists_subset_card_eq hn
  obtain ⟨i, hi⟩ := hcover E (hE.trans inter_subset_right) em
  refine ⟨i.castSucc, ?_⟩
  simp only [B', Fin.lastCases_castSucc]
  exact hi.trans (card_le_card (inter_subset_inter (hE.trans inter_subset_left) (Subset.refl _)))

theorem extendMany {v k b m : ℕ} (h : Feasible v k b m) (j : ℕ) :
    Feasible (v+j*k) k (b+j) (m+2*j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Nat.succ_mul j k, Nat.mul_succ 2 j, ← Nat.add_assoc v, ← Nat.add_assoc m]
    exact extend ih

/-- Begin with fewer points than needed for a draw and no blocks, then
adjoin b separate blocks. -/
theorem small (k r b : ℕ) (hk : 3 ≤ k) (hb : b < r) :
    Feasible (b*(k-2)+2*r-1) k b (2*r) := by
  have empty : Feasible (2*(r-b)-1) k 0 (2*(r-b)) := by
    refine ⟨fun _ => ∅, fun i => Fin.elim0 i, ?_⟩
    intro D hD hd
    have := card_le_card hD
    rw [card_range] at this
    omega
  have eq : 2*(r-b)-1 + b*k = b*(k-2)+2*r-1 := by
    rw [Nat.mul_sub b k 2]
    have := Nat.mul_le_mul_left b (show 2 ≤ k by omega)
    omega
  simpa only [eq, Nat.zero_add, show 2*(r-b)+2*b = 2*r by omega] using extendMany empty b

theorem spare {v k b m : ℕ} (h : Feasible v k b m) :
    Feasible v k (b+1) m := by
  obtain ⟨B, hs, hc⟩ := h
  refine ⟨Fin.lastCases ∅ B, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using hs i
  intro D hd hm
  obtain ⟨i, hi⟩ := hc D hd hm
  exact ⟨i.castSucc, by simpa using hi⟩

/-- A design with block sizes f. To prove a predicate Q about the size and
block intersections of every draw it suffices to prove P Q arithmetically. -/
def Pattern (b v : ℕ) (f : Fin b → ℕ)
    (P : (ℕ → (Fin b → ℕ) → Prop) → Prop) : Prop :=
  ∃ B : Fin b → Finset ℕ, (∀ i, B i ⊆ range v) ∧ (∀ i, (B i).card = f i) ∧
    ∀ Q, P Q → ∀ D : Finset ℕ, D ⊆ range v → Q D.card (fun i => (D ∩ B i).card)

theorem start (b : ℕ) : Pattern b 0 (fun _ => 0) (fun Q => Q 0 (fun _ => 0)) := by
  refine ⟨fun _ => ∅, by simp, by simp, ?_⟩
  intro Q hQ D hD
  simp at hD
  simpa [hD] using hQ

variable {b v : ℕ} {f : Fin b → ℕ} {P : (ℕ → (Fin b → ℕ) → Prop) → Prop}

/-- Add t points shared by precisely the blocks indicated by flags. -/
theorem Pattern.add (h : Pattern b v f P) (t : ℕ) (flags : Fin b → Bool) :
    Pattern b (v+t) (fun i => f i + if flags i then t else 0)
      (fun Q => ∀ s ≤ t, P (fun d g => Q (d+s) (fun i => g i + if flags i then s else 0))) := by
  obtain ⟨B, hsub, hsize, hdraw⟩ := h
  let U := range (v+t) \ range v
  have sub : range v ⊆ range (v+t) := range_mono (by omega)
  have sz : U.card = t := by
    unfold U
    rw [card_sdiff sub, card_range, card_range]
    omega
  have dj (i : Fin b) : Disjoint (B i) U :=
    Disjoint.mono_left (hsub i) disjoint_sdiff_self_right
  let B' := fun i => if flags i then B i ∪ U else B i
  refine ⟨B', ?_, ?_, ?_⟩
  · intro i
    dsimp [B']
    split
    · exact union_subset ((hsub i).trans sub) sdiff_subset
    · exact (hsub i).trans sub
  · intro i
    cases e : flags i <;> simp [B', e, card_union_of_disjoint (dj i), hsize, sz]
  intro Q hQ D hD
  let s := (D ∩ U).card
  have hs : s ≤ t := (card_le_card inter_subset_right).trans_eq sz
  have hsum : (D ∩ range v).card + s = D.card := by
    unfold s U
    rw [← inter_sdiff_assoc, inter_eq_left.mpr hD, card_inter_add_card_sdiff]
  have hrow : (fun i => (D ∩ B' i).card) =
      (fun i => (D ∩ range v ∩ B i).card + if flags i then s else 0) := by
    funext i
    have dj' : Disjoint (D ∩ B i) (D ∩ U) :=
      (dj i).mono inter_subset_right inter_subset_right
    rw [inter_assoc, inter_eq_right.mpr (hsub i)]
    cases e : flags i <;> simp [B', e, inter_union_distrib_left, card_union_of_disjoint dj', s]
  rw [hrow, ← hsum]
  exact hdraw _ (hQ s hs) (D ∩ range v) inter_subset_right

theorem Pattern.finish {n k : ℕ} (h : Pattern b v f P) (hn : v = n)
    (hc : ∀ i, f i ≤ k) (hcovers : P (fun d g => d = 4 → ∃ i, 3 ≤ g i)) :
    Feasible n k b 4 := by
  subst n
  obtain ⟨B, _, hs, hd⟩ := h
  exact ⟨B, fun i => (hs i).trans_le (hc i), hd _ hcovers⟩

theorem three (k : ℕ) : Feasible ((3*k+1)/2) k 3 4 := by
  let q := k / 2
  let t := k % 2
  have h := start 3
    |>.add q ![true,true,false]
    |>.add q ![true,false,true]
    |>.add (q+t) ![false,true,true]
    |>.add t ![true,false,false]
  apply h.finish
  · unfold q t
    omega
  · intro i
    fin_cases i <;> simp [q,t] <;> omega
  · intro a ha b hb c hc d hd he
    by_contra! hn
    have h₀ := hn 0
    have h₁ := hn 1
    have h₂ := hn 2
    simp at h₀ h₁ h₂
    unfold t at ha
    omega

/-- Four blocks. The five multiplicities are in type order 12, 13, 14,
23, 234. Only the fourth type can give a degree-two point outside block 1. -/
theorem four (k : ℕ) : Feasible ((5*k+1)/3) k 4 4 := by
  obtain ⟨a,b,c,d,e,hn,hA,hB,hC,hD,hd⟩ :
      ∃ a b c d e : ℕ, a+b+c+d+e = (5*k+1)/3 ∧ a+b+c ≤ k ∧ a+d+e ≤ k ∧
        b+d+e ≤ k ∧ c+e ≤ k ∧ d ≤ 1 := by
    let q := k / 3
    by_cases h0 : k % 3 = 0
    · exact ⟨q,q,q,0,2*q, by unfold q; omega⟩
    by_cases h1 : k % 3 = 1
    · exact ⟨q,q,q+1,1,2*q, by unfold q; omega⟩
    exact ⟨q,q+1,q+1,0,2*q+1, by unfold q; omega⟩
  have h := start 4
    |>.add a ![true,true,false,false]
    |>.add b ![true,false,true,false]
    |>.add c ![true,false,false,true]
    |>.add d ![false,true,true,false]
    |>.add e ![false,true,true,true]
  apply h.finish
  · simpa using hn
  · intro i
    fin_cases i <;> simp <;> omega
  · intro s₅ _ s₄ h₄ s₃ _ s₂ _ s₁ _ he
    by_contra! hbad
    have h₀ := hbad 0
    have h₁ := hbad 1
    have h₂ := hbad 2
    have h₃ := hbad 3
    simp at h₀ h₁ h₂ h₃
    omega

/-- Five blocks. The type order is 15, 25, 35, 123, 145, 234.
Types 25 and 35 have the same multiplicity. -/
theorem five (k : ℕ) : Feasible ((9*k+1)/5) k 5 4 := by
  obtain ⟨o,q,a,b,c,hn,hA,hB,hD,hE,ho⟩ :
      ∃ o q a b c : ℕ, o+q+q+a+b+c = (9*k+1)/5 ∧ o+a+b ≤ k ∧
        q+a+c ≤ k ∧ b+c ≤ k ∧ o+q+q+b ≤ k ∧ o ≤ 1 := by
    let u := k / 5
    by_cases h0 : k % 5 = 0
    · exact ⟨0,u,2*u,3*u,2*u, by unfold u; omega⟩
    by_cases h1 : k % 5 = 1
    · exact ⟨1,u,2*u,3*u,2*u+1, by unfold u; omega⟩
    by_cases h2 : k % 5 = 2
    · exact ⟨0,u,2*u+1,3*u+1,2*u+1, by unfold u; omega⟩
    by_cases h3 : k % 5 = 3
    · exact ⟨0,u+1,2*u,3*u+1,2*u+2, by unfold u; omega⟩
    exact ⟨0,u+1,2*u+1,3*u+2,2*u+2, by unfold u; omega⟩
  have h := start 5
    |>.add o ![true,false,false,false,true]
    |>.add q ![false,true,false,false,true]
    |>.add q ![false,false,true,false,true]
    |>.add a ![true,true,true,false,false]
    |>.add b ![true,false,false,true,true]
    |>.add c ![false,true,true,true,false]
  apply h.finish
  · simpa using hn
  · intro i
    fin_cases i <;> simp <;> omega
  · intro s₆ _ s₅ _ s₄ _ s₃ _ s₂ _ s₁ h₁' he
    by_contra! hbad
    have h₀ := hbad 0
    have h₁ := hbad 1
    have h₂ := hbad 2
    have h₃ := hbad 3
    have h₄ := hbad 4
    simp at h₀ h₁ h₂ h₃ h₄
    omega

end Construction

open Construction

/-- Explicit upper bounds for all covered block budgets, including the
construction part of the extension without a lower bound of 100 on k. -/
theorem construct (k r b : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r) (_hb : 1 ≤ b) (hbr : b ≤ r+3) :
    Feasible (bound k r b) k b (2*r) := by
  unfold bound
  split
  · exact small k r b hk (by omega)
  split
  · have hm : (r-1)*2 ≤ (r-1)*k := Nat.mul_le_mul_left _ (by omega)
    have hv : (r-1)*(k-2) + 2*r - 1 = (r-1)*k + 1 := by
      rw [Nat.mul_sub (r-1) k 2]
      omega
    simpa only [hv, show r-1+1 = b by omega] using spare (small k r (r-1) hk (by omega))
  have hm : 4+2*(r-2) = 2*r := by omega
  split
  · simpa only [hm, show 3+(r-2) = b by omega, Nat.add_comm ((3*k+1)/2)]
      using extendMany (three k) (r-2)
  split
  · simpa only [hm, show 4+(r-2) = b by omega, Nat.add_comm ((5*k+1)/3)]
      using extendMany (four k) (r-2)
  · simpa only [hm, show 5+(r-2) = b by omega, Nat.add_comm ((9*k+1)/5)]
      using extendMany (five k) (r-2)

end Lotto
