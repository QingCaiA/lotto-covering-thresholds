import Lotto.Basic

/-! Exact block sizes, monotonicity and private points for draws of size four. -/
namespace Lotto
open Finset

/-- A list of b blocks of size k in the given universe. Repeats are allowed,
so a shorter nonempty list can be extended without changing coverage. -/
def Covers (v k b m : ℕ) : Prop :=
  ∃ B : Fin b → Finset ℕ, (∀ i, B i ⊆ range v ∧ (B i).card = k) ∧
    ∀ D : Finset ℕ, D ⊆ range v → D.card = m → ∃ i, 3 ≤ (D ∩ B i).card

theorem restrict {v w k b m : ℕ} (hkv : k ≤ v) (hvw : v ≤ w) (h : Feasible w k b m) :
    Covers v k b m := by
  obtain ⟨B, size, cover⟩ := h
  have hp : ∀ i, ∃ C, B i ∩ range v ⊆ C ∧ C ⊆ range v ∧ C.card = k := by
    intro i
    exact exists_subsuperset_card_eq inter_subset_right
      ((card_le_card inter_subset_left).trans (size i)) (by simpa using hkv)
  choose C hC hsub hcard using hp
  refine ⟨C, fun i => ⟨hsub i, hcard i⟩, ?_⟩
  intro D hD hs
  obtain ⟨i, hi⟩ := cover D (hD.trans (range_mono hvw)) hs
  refine ⟨i, hi.trans (card_le_card ?_)⟩
  intro x hx
  obtain ⟨hd, hb⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨hd, hC i (mem_inter.mpr ⟨hb, hD hd⟩)⟩

theorem weak {v w k b m : ℕ} (hvw : v ≤ w) (h : Covers w k b m) :
    Feasible v k b m := by
  obtain ⟨B, hs, hc⟩ := h
  exact ⟨B, fun i => (hs i).2.le, fun D hd => hc D (hd.trans (range_mono hvw))⟩

/-- At most one point of a block can be private when it has two outsiders. -/
theorem uniqueFour {v k b : ℕ} {B : Fin b → Finset ℕ} (h : Normal v k b 4 B)
    (hs : k + 2 ≤ v) : UniquePrivate v b B := by
  intro i
  by_contra! hm
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hm
  obtain ⟨xv, xs⟩ := mem_filter.mp hx
  obtain ⟨yv, ys⟩ := mem_filter.mp hy
  have xi : x ∈ B i := mem_support.mp (xs.symm ▸ mem_singleton_self i)
  have yi : y ∈ B i := mem_support.mp (ys.symm ▸ mem_singleton_self i)
  have hout : 2 ≤ (range v \ B i).card := by
    rw [card_sdiff (h.sub i), card_range, h.size]
    omega
  obtain ⟨D, hD, hd⟩ := exists_subset_card_eq hout
  have sx : x ∉ D := fun ht => (mem_sdiff.mp (hD ht)).2 xi
  have sy : y ∉ D := fun ht => (mem_sdiff.mp (hD ht)).2 yi
  let T := insert x (insert y D)
  have hT : T ⊆ range v := insert_subset xv (insert_subset yv (hD.trans sdiff_subset))
  have htc : T.card = 4 := by
    dsimp [T]
    rw [card_insert_of_not_mem (by simp [hxy, sx]), card_insert_of_not_mem sy, hd]
  obtain ⟨j, hj⟩ := h.cover T hT htc
  by_cases hji : j = i
  · subst j
    have hsub : T ∩ B i ⊆ ({x,y} : Finset ℕ) := by
      intro z hz
      obtain ⟨hz, hbi⟩ := mem_inter.mp hz
      rcases mem_insert.mp hz with rfl | hz
      · simp
      rcases mem_insert.mp hz with rfl | hz
      · simp
      · exact ((mem_sdiff.mp (hD hz)).2 hbi).elim
    have hbad := hj.trans (card_le_card hsub)
    rw [card_pair hxy] at hbad
    omega
  · have hsub : T ∩ B j ⊆ D := by
      intro z hz
      obtain ⟨hz, hbj⟩ := mem_inter.mp hz
      rcases mem_insert.mp hz with rfl | hz
      · have hq := mem_support.mpr hbj
        rw [xs, mem_singleton] at hq
        exact (hji hq).elim
      rcases mem_insert.mp hz with rfl | hz
      · have hq := mem_support.mpr hbj
        rw [ys, mem_singleton] at hq
        exact (hji hq).elim
      · exact hz
    have hbad := hj.trans (card_le_card hsub)
    omega

end Lotto
