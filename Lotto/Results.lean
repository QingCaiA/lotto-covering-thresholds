import Lotto.Construct
import Lotto.Five
import Lotto.Four
import Lotto.Symmetry
import Lotto.Encode
import Lotto.Cert5
import Lotto.Cert6
import Mathlib.Data.Fintype.EquivFin

/-! Final statements about finite sets of distinct, exact-size blocks. -/

namespace Lotto
open Finset

/-- At most b distinct k-subsets of {0,...,v-1} cover all m-subsets in three hits. -/
def AtMost (v k b m : ℕ) : Prop :=
  ∃ F : Finset (Finset ℕ), F.card ≤ b ∧
    (∀ A ∈ F, A ⊆ range v ∧ A.card = k) ∧
    ∀ D : Finset ℕ, D ⊆ range v → D.card = m → ∃ A ∈ F, 3 ≤ (D ∩ A).card

/-- The minimum number of blocks is exactly b. -/
def Minimum (v k b m : ℕ) : Prop :=
  AtMost v k b m ∧ ∀ t : ℕ, AtMost v k t m → b ≤ t

variable {v k r b m : ℕ}

theorem AtMost.mono {t : ℕ} (h : AtMost v k t m) (ht : t ≤ b) : AtMost v k b m := by
  obtain ⟨F, hn, hs, hc⟩ := h
  exact ⟨F, hn.trans ht, hs, hc⟩

theorem Covers.toSet (h : Covers v k b m) : AtMost v k b m := by
  obtain ⟨B, hs, hc⟩ := h
  refine ⟨univ.image B, card_image_le.trans (by simp), ?_, ?_⟩
  · intro A ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact hs i
  · intro D hd he
    obtain ⟨i, hi⟩ := hc D hd he
    exact ⟨B i, mem_image_of_mem B (mem_univ i), hi⟩

theorem AtMost.toList (h : AtMost v k b m) (hm : m ≤ v) : Covers v k b m := by
  classical
  obtain ⟨F, hn, hs, hc⟩ := h
  obtain ⟨A, ha, _⟩ := hc (range m) (range_mono hm) (card_range m)
  let e : ↥F ≃ Fin F.card := Fintype.equivFinOfCardEq (by simp)
  let B : Fin b → ↥F := fun i => if hi : i.val < F.card then e.symm ⟨i.val, hi⟩ else ⟨A, ha⟩
  refine ⟨fun i => (B i).val, fun i => hs _ (B i).property, ?_⟩
  intro D hd he
  obtain ⟨T, ht, hit⟩ := hc D hd he
  let x : ↥F := ⟨T, ht⟩
  let i : Fin b := ⟨(e x).val, lt_of_lt_of_le (e x).isLt hn⟩
  have eq : B i = x := by
    simp only [B, i, dif_pos (e x).isLt, Fin.eta, Equiv.symm_apply_apply]
  refine ⟨i, ?_⟩
  dsimp only
  rw [eq]
  exact hit

/-- Combining geometric reductions with the certified finite obstructions. -/
theorem first_forbidden (k r b : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r) (hb : 1 ≤ b)
    (hbr : b ≤ r+3) (hlarge : b ≤ r+2 ∨ 100 ≤ k) :
    ¬ Feasible (bound k r b + 1) k b (2*r) := by
  apply necessity k r b hk hr hb hbr hlarge (fourFour k hk) (fiveSix k hk)
  · intro h100 B h
    have hv : 9*k+2 ≤ 5*(bound k 2 5 + 1) := by norm_num [bound]; omega
    obtain ⟨C, hn, h1, h2⟩ := center h hv h100
    obtain ⟨c, hc, hx, hy⟩ := encodePair hn (uniqueFour hn (by omega)) h1 h2
    exact Search.fiveImpossible hc h100 hv hx hy
  · intro h100 B h hu
    have hv : 14*k+2 ≤ 5*(bound k 3 6 + 1) := by norm_num [bound]; omega
    obtain ⟨c, hc⟩ := encode h hu
    exact Search.sixImpossible hc h100 hv
  · rintro rfl
    exact sixEight

theorem achievable (hk : 3 ≤ k) (hr : 2 ≤ r) (hb : 1 ≤ b) (hbr : b ≤ r+3)
    (hkv : k ≤ v) (hv : v ≤ bound k r b) : AtMost v k b (2*r) :=
  (restrict hkv hv (construct k r b hk hr hb hbr)).toSet

/-- Theorem 1 in proof.md. The definition of bound spells out all four cases. -/
theorem threshold (hk : 3 ≤ k) (hr : 2 ≤ r) (hb : 1 ≤ b) (hbr : b ≤ r+2)
    (hkv : k ≤ v) (hm : 2*r ≤ v) :
    AtMost v k b (2*r) ↔ v ≤ bound k r b := by
  refine ⟨?_, achievable hk hr hb (by omega) hkv⟩
  intro h
  by_contra! hv
  exact first_forbidden k r b hk hr hb (by omega) (.inl hbr) (weak hv (h.toList hm))

/-- Theorem 2 in extension.md, including its one-sided statement for small k. -/
theorem extension_threshold (hk : 3 ≤ k) (hr : 2 ≤ r) (hkv : k ≤ v) (hm : 2*r ≤ v) :
    let G := (r-2)*k + (9*k+1)/5
    (v ≤ G → AtMost v k (r+3) (2*r)) ∧
    (100 ≤ k → (AtMost v k (r+3) (2*r) ↔ v ≤ G)) := by
  have eq : bound k r (r+3) = (r-2)*k + (9*k+1)/5 := by simp [bound]
  have f := achievable (b := r+3) hk hr (by omega) le_rfl hkv
  rw [eq] at f
  refine ⟨f, fun h100 => ⟨?_, f⟩⟩
  intro h
  by_contra! hv
  exact first_forbidden k r (r+3) hk hr (by omega) le_rfl (.inr h100)
    (weak (by rw [eq]; exact hv) (h.toList hm))

/-- Five blocks for six-point draws, with an explicit sharp endpoint. -/
theorem five_iff (hk : 3 ≤ k) (hkv : k ≤ v) (hm : 6 ≤ v) :
    AtMost v k 5 6 ↔ v ≤ (8*k+1)/3 := by
  rw [threshold (r := 3) (b := 5) hk (by decide) (by decide) (by decide) hkv hm]
  norm_num [bound]
  omega

theorem minimum_of_adjacent {t : ℕ} (upper : AtMost v k (t+1) m)
    (lower : ¬ AtMost v k t m) : Minimum v k (t+1) m := by
  refine ⟨upper, fun j hj => ?_⟩
  by_contra! lt
  exact lower (hj.mono (by omega))

/-- Consecutive thresholds agree at r-1 and r, so r never occurs. -/
theorem not_minimum_r (hk : 3 ≤ k) (hr : 2 ≤ r) (hkv : k ≤ v) (hm : 2*r ≤ v) :
    ¬ Minimum v k r (2*r) := by
  intro h
  have hv := (threshold hk hr (by omega : 1 ≤ r) (by omega) hkv hm).mp h.1
  have hprev : v ≤ bound k r (r-1) := by
    rw [show bound k r r = (r-1)*k+1 by simp [bound]] at hv
    rw [bound, if_pos (by omega : r-1 < r), Nat.mul_sub]
    have he := Nat.mul_le_mul_left (r-1) (show 2 ≤ k by omega)
    omega
  have := h.2 (r-1) (achievable hk hr (by omega) (by omega) hkv hprev)
  omega

theorem extra_interval (hk : 3 ≤ k) (hr : 2 ≤ r) (hkv : k ≤ v) (hm : 2*r ≤ v)
    (lo : bound k r (r+2) < v) (hi : v ≤ (r-2)*k+(9*k+1)/5) :
    Minimum v k (r+3) (2*r) := by
  exact minimum_of_adjacent (t := r+2) ((extension_threshold hk hr hkv hm).1 hi)
    (fun h => (not_le_of_gt lo) ((threshold hk hr (by omega) le_rfl hkv hm).mp h))

/-- The complete interval for the value five. -/
theorem five_minimum_iff (hk : 3 ≤ k) (hkv : k ≤ v) (hm : 6 ≤ v) :
    Minimum v k 5 6 ↔ (5*k+1)/2 < v ∧ v ≤ (8*k+1)/3 := by
  have h4 : AtMost v k 4 6 ↔ v ≤ (5*k+1)/2 := by
    rw [threshold (r := 3) (b := 4) hk (by decide) (by decide) (by decide) hkv hm]
    norm_num [bound]
    omega
  constructor
  · intro h
    exact ⟨lt_of_not_ge (fun he => (by decide : ¬ 5 ≤ 4) (h.2 4 (h4.mpr he))),
      (five_iff hk hkv hm).mp h.1⟩
  · rintro ⟨lo, hi⟩
    exact minimum_of_adjacent (t := 4) ((five_iff hk hkv hm).mpr hi)
      (fun h => (not_le_of_gt lo) (h4.mp h))

theorem six_interval (hk : 3 ≤ k) (hkv : k ≤ v) (hm : 6 ≤ v)
    (lo : (8*k+1)/3 < v) (hi : v ≤ (14*k+1)/5) : Minimum v k 6 6 := by
  refine minimum_of_adjacent (t := 5) ?_ (fun h => (not_le_of_gt lo) ((five_iff hk hkv hm).mp h))
  apply (extension_threshold (r := 3) hk (by decide) hkv hm).1
  omega

theorem minimum29 : Minimum 29 11 5 6 :=
  (five_minimum_iff (by decide) (by decide) (by decide)).mpr (by decide)

theorem minimum30 : Minimum 30 11 6 6 :=
  six_interval (by decide) (by decide) (by decide) (by decide) (by decide)

theorem minimum31 : Minimum 31 11 6 6 :=
  six_interval (by decide) (by decide) (by decide) (by decide) (by decide)

end Lotto
