import Lotto.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union

/-!
This file reduces the impossibility direction at the first forbidden size to
the small incidence problems. All restrictions and changes of labels are
performed on concrete finite sets. In particular we do not assume that a
cover is initially normalized or that it has an isolated block.
-/

namespace Lotto
open Finset

variable {v k b m : ℕ} {B : Fin b → Finset ℕ}

private theorem sumSupport (hs : ∀ i, B i ⊆ range v) (hk : ∀ i, (B i).card = k) :
    ∑ x ∈ range v, (support B x).card = b * k := by
  simp only [support, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _i : Fin b, k := by
      refine sum_congr rfl fun i _ => ?_
      rw [← card_filter (fun x => x ∈ B i), filter_mem_eq_inter,
        inter_eq_right.mpr (hs i), hk i]
    _ = b * k := by simp

theorem incidence (h : Normal v k b m B) :
    ∑ x ∈ range v, (support B x).card = b * k := sumSupport h.sub h.size

theorem privateLower (h : Normal v k b m B) :
    2 * v ≤ b * k + ((range v).filter fun x => (support B x).card = 1).card := by
  rw [← incidence h, card_filter, ← sum_add_distrib]
  have t : 2 * v = ∑ _x ∈ range v, 2 := by simp [Nat.mul_comm]
  rw [t]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨i, hi⟩ := h.used x hx
  have hpos : 0 < (support B x).card := card_pos.mpr ⟨i, mem_support.mpr hi⟩
  split <;> omega

theorem uniquePrivateCount (h : Normal v k b m B) (u : UniquePrivate v b B) :
    2 * v ≤ b * k + b := by
  refine (privateLower h).trans (Nat.add_le_add_left ?_ _)
  let P (i : Fin b) := (range v).filter fun x => support B x = {i}
  calc
    _ ≤ (univ.biUnion P).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hx, h1⟩ := mem_filter.mp hx
      obtain ⟨i, hi⟩ := card_eq_one.mp h1
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hx, hi⟩⟩
    _ ≤ ∑ i : Fin b, (P i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin b, 1 := sum_le_sum fun i _ => u i
    _ = b := by simp

private def Draws (v m : ℕ) {b : ℕ} (B : Fin b → Finset ℕ) : Prop :=
  ∀ D : Finset ℕ, D ⊆ range v → D.card = m → ∃ i, 3 ≤ (D ∩ B i).card

/-- Replacing one occurrence of a repeated point by a completely unused point
preserves the guarantee, including for draws containing both points. -/
private theorem swapCover (h : Draws v m B) (i : Fin b) {x y : ℕ}
    (hx : x ∈ range v) (unused : ∀ j, x ∉ B j) (hy : y ∈ B i) :
    Draws v m (fun j => if j = i then insert x ((B i).erase y) else B j) := by
  intro D hD hcard
  by_cases he : x ∈ D ∧ y ∈ D
  · obtain ⟨j, hj⟩ := h D hD hcard
    refine ⟨j, ?_⟩
    by_cases hji : j = i
    · subst j
      simp only [if_pos rfl]
      have hs : insert x ((D ∩ B i).erase y) ⊆ D ∩ insert x ((B i).erase y) := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨he.1, mem_insert_self _ _⟩
        obtain ⟨hne, hmem⟩ := mem_erase.mp hz
        obtain ⟨hd, hb⟩ := mem_inter.mp hmem
        exact mem_inter.mpr ⟨hd, mem_insert_of_mem (mem_erase.mpr ⟨hne, hb⟩)⟩
      have hne : x ∉ (D ∩ B i).erase y := fun q =>
        unused i (mem_inter.mp (mem_erase.mp q).2).2
      refine le_trans ?_ (card_le_card hs)
      rw [card_insert_of_not_mem hne, card_erase_of_mem (mem_inter.mpr ⟨he.2, hy⟩)]
      omega
    · simpa [hji] using hj
  have hw : m ≤ (insert x (D.erase y)).card := by
    by_cases hy' : y ∈ D
    · have hn : x ∉ D.erase y := fun z => he ⟨(mem_erase.mp z).2, hy'⟩
      rw [card_insert_of_not_mem hn, card_erase_of_mem hy']
      omega
    · rw [erase_eq_of_not_mem hy', ← hcard]
      exact card_le_card (subset_insert _ _)
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq hw
  have hv : T ⊆ range v :=
    hT.trans (insert_subset hx ((erase_subset y D).trans hD))
  obtain ⟨j, hj⟩ := h T hv ht
  refine ⟨j, hj.trans (card_le_card ?_)⟩
  intro z hz
  obtain ⟨htz, hbz⟩ := mem_inter.mp hz
  rcases mem_insert.mp (hT htz) with rfl | hz
  · exact (unused j hbz).elim
  obtain ⟨hne, hdz⟩ := mem_erase.mp hz
  refine mem_inter.mpr ⟨hdz, ?_⟩
  dsimp
  split
  · next eq =>
      subst j
      exact mem_insert_of_mem (mem_erase.mpr ⟨hne, hbz⟩)
  · exact hbz

private theorem normalizeExact (hvk : v ≤ b * k) (hs : ∀ i, B i ⊆ range v)
    (hk : ∀ i, (B i).card = k) (hc : Draws v m B) :
    ∃ C, Normal v k b m C := by
  classical
  suffices aux : ∀ n : ℕ, ∀ A : Fin b → Finset ℕ, (∀ i, A i ⊆ range v) →
      (∀ i, (A i).card = k) → Draws v m A → v ≤ (univ.biUnion A).card + n →
      ∃ C, Normal v k b m C by
    exact aux v B hs hk hc (Nat.le_add_left _ _)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A sub size cover hn
    by_cases hused : ∀ x ∈ range v, ∃ i, x ∈ A i
    · exact ⟨A, sub, size, hused, cover⟩
    push_neg at hused
    obtain ⟨x, hx, hxA⟩ := hused
    have hdup : ∃ y ∈ range v, 1 < (support A y).card := by
      by_contra! hno
      have hx0 : support A x = ∅ := by
        ext i
        simp [hxA i]
      have hlt : ∑ y ∈ range v, (support A y).card < ∑ _y ∈ range v, 1 :=
        sum_lt_sum hno ⟨x, hx, by simp [hx0]⟩
      rw [sumSupport sub size] at hlt
      simp at hlt
      omega
    obtain ⟨y, _, hdup⟩ := hdup
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hdup
    have hyi := mem_support.mp hi
    have hyj := mem_support.mp hj
    let C (l : Fin b) := if l = i then insert x ((A i).erase y) else A l
    have csub : ∀ l, C l ⊆ range v := by
      intro l
      dsimp [C]
      split
      · exact insert_subset hx ((erase_subset _ _).trans (sub i))
      · exact sub l
    have csize : ∀ l, (C l).card = k := by
      intro l
      dsimp [C]
      split
      · have hne : x ∉ (A i).erase y := fun h => hxA i (mem_erase.mp h).2
        rw [card_insert_of_not_mem hne, card_erase_of_mem hyi, size i]
        have hp := card_pos.mpr (show (A i).Nonempty from ⟨y, hyi⟩)
        rw [size i] at hp
        omega
      · exact size l
    have hinc : univ.biUnion A ⊂ univ.biUnion C := by
      have hs' : univ.biUnion A ⊆ univ.biUnion C := by
        intro z hz
        obtain ⟨l, _, hl⟩ := mem_biUnion.mp hz
        by_cases hli : l = i
        · subst l
          by_cases hzy : z = y
          · exact mem_biUnion.mpr ⟨j, mem_univ _, by simp [C, hij.symm, hzy, hyj]⟩
          · exact mem_biUnion.mpr ⟨i, mem_univ _, by simp [C, hzy, hl]⟩
        · exact mem_biUnion.mpr ⟨l, mem_univ _, by simp [C, hli, hl]⟩
      refine (ssubset_iff_of_subset hs').mpr ⟨x, ?_, ?_⟩
      · exact mem_biUnion.mpr ⟨i, mem_univ _, by simp [C]⟩
      · simpa [mem_biUnion] using hxA
    have hle : (univ.biUnion C).card ≤ v := by
      rw [← card_range v]
      exact card_le_card (biUnion_subset.mpr fun i _ => csub i)
    have hlt := card_lt_card hinc
    exact ih (n-1) (by omega) C csub csize (swapCover cover i hx hxA hyi) (by omega)

/-- Fill every block and cover the whole universe whenever enough slots exist. -/
theorem normal_of_feasible (hkv : k ≤ v) (hvk : v ≤ b * k) (h : Feasible v k b m) :
    ∃ B, Normal v k b m B := by
  obtain ⟨B, size, cover⟩ := h
  have hp : ∀ i, ∃ C, B i ∩ range v ⊆ C ∧ C ⊆ range v ∧ C.card = k := by
    intro i
    exact exists_subsuperset_card_eq inter_subset_right
      ((card_le_card inter_subset_left).trans (size i)) (by simpa using hkv)
  choose C hC hsub hcard using hp
  apply normalizeExact hvk hsub hcard
  intro D hD hs
  obtain ⟨i, hi⟩ := cover D hD hs
  refine ⟨i, hi.trans (card_le_card ?_)⟩
  intro x hx
  obtain ⟨hd, hb⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨hd, hC i (mem_inter.mpr ⟨hb, hD hd⟩)⟩

private theorem private_mem {x : ℕ} {i j : Fin b} (hx : support B x = {i}) :
    x ∈ B j ↔ j = i := by rw [← mem_support, hx, mem_singleton]

/-- Remove a block containing two private points and relabel its exterior. -/
theorem removePrivate {B : Fin (b+1) → Finset ℕ} (h : Normal v k (b+1) (m+2) B)
    (hu : ¬ UniquePrivate v (b+1) B) : Feasible (v-k) k b m := by
  unfold UniquePrivate at hu
  push_neg at hu
  obtain ⟨i, hi⟩ := hu
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hi
  obtain ⟨xv, xs⟩ := mem_filter.mp hx
  obtain ⟨yv, ys⟩ := mem_filter.mp hy
  have xi : x ∈ B i := (private_mem xs).mpr rfl
  have yi : y ∈ B i := (private_mem ys).mpr rfl
  let V := range v \ B i
  have hc : V.card = v-k := by dsimp [V]; rw [card_sdiff (h.sub i), card_range, h.size]
  let f (n : ℕ) := if ht : n < v-k then V.orderEmbOfFin hc ⟨n, ht⟩ else 0
  have hf : ∀ n ∈ range (v-k), f n ∈ V := by
    intro n hn
    dsimp [f]
    rw [dif_pos (mem_range.mp hn)]
    exact orderEmbOfFin_mem _ _ _
  have hinj : ∀ W ⊆ range (v-k), Set.InjOn f (↑W : Set ℕ) := by
    intro W hW a ha z hz eq
    change a ∈ W at ha
    change z ∈ W at hz
    dsimp [f] at eq
    rw [dif_pos (mem_range.mp (hW ha)), dif_pos (mem_range.mp (hW hz))] at eq
    exact congrArg Fin.val ((V.orderEmbOfFin hc).injective eq)
  let C (j : Fin b) := (range (v-k)).filter fun t => f t ∈ B (i.succAbove j)
  refine ⟨C, ?_, ?_⟩
  · intro j
    rw [← h.size (i.succAbove j)]
    exact card_le_card_of_injOn f (fun _ hz => (mem_filter.mp hz).2)
      (hinj _ (filter_subset _ _))
  intro D hD hs
  let S := D.image f
  have hS : S ⊆ V := image_subset_iff.mpr fun t ht => hf t (hD ht)
  have sx : x ∉ S := fun ht => (mem_sdiff.mp (hS ht)).2 xi
  have sy : y ∉ S := fun ht => (mem_sdiff.mp (hS ht)).2 yi
  let T := insert x (insert y S)
  have hT : T ⊆ range v := insert_subset xv (insert_subset yv (hS.trans sdiff_subset))
  have htc : T.card = m+2 := by
    have sn : x ∉ insert y S := by simp [hxy, sx]
    dsimp [T]
    rw [card_insert_of_not_mem sn, card_insert_of_not_mem sy]
    dsimp [S]
    rw [card_image_of_injOn (hinj D hD), hs]
  obtain ⟨j, hj⟩ := h.cover T hT htc
  have hji : j ≠ i := by
    intro eq
    subst j
    have hsub : T ∩ B i ⊆ ({x,y} : Finset ℕ) := by
      intro z hz
      obtain ⟨hz, hbi⟩ := mem_inter.mp hz
      rcases mem_insert.mp hz with rfl | hz
      · simp
      rcases mem_insert.mp hz with rfl | hz
      · simp
      · exact ((mem_sdiff.mp (hS hz)).2 hbi).elim
    have hbad := hj.trans (card_le_card hsub)
    rw [card_pair hxy] at hbad
    omega
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
  refine ⟨l, hj.trans (le_trans (card_le_card ?_) (card_image_le (f := f)))⟩
  intro z hz
  obtain ⟨hz, hzj⟩ := mem_inter.mp hz
  have hzS : z ∈ S := by
    rcases mem_insert.mp hz with rfl | hz
    · exact (hji ((private_mem xs).mp hzj)).elim
    rcases mem_insert.mp hz with rfl | hz
    · exact (hji ((private_mem ys).mp hzj)).elim
    · exact hz
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hzS
  exact mem_image.mpr ⟨t, mem_inter.mpr ⟨ht, mem_filter.mpr ⟨hD ht, hzj⟩⟩, rfl⟩

/-- Mark at most k−2 points in each block. A draw avoiding all marks is bad. -/
private theorem fewBlocks {r : ℕ} (hb : b < r) :
    ¬ Feasible (bound k r b + 1) k b (2*r) := by
  intro hf
  let v := bound k r b + 1
  have hv : v = b*(k-2)+2*r := by simp only [v, bound, if_pos hb]; omega
  obtain ⟨A, size, cover⟩ := hf
  have marks : ∀ i, ∃ S ⊆ A i, S.card = (A i).card - 2 :=
    fun i => exists_subset_card_eq (Nat.sub_le _ _)
  choose S hS hs using marks
  let W := univ.biUnion S
  have hw : W.card ≤ b * (k-2) := by
    calc
      _ ≤ ∑ i : Fin b, (S i).card := card_biUnion_le
      _ ≤ ∑ _i : Fin b, (k-2) :=
        sum_le_sum fun i _ => (hs i).le.trans (Nat.sub_le_sub_right (size i) _)
      _ = _ := by simp
  have he : 2*r ≤ (range v \ W).card := by
    have hi := card_sdiff_add_card_inter (range v) W
    rw [card_range] at hi
    have hin : (range v ∩ W).card ≤ W.card := card_le_card inter_subset_right
    omega
  obtain ⟨D, hD, hd⟩ := exists_subset_card_eq he
  obtain ⟨i, hi⟩ := cover D (hD.trans sdiff_subset) hd
  have hsub : D ∩ A i ⊆ A i \ S i := by
    intro x hx
    obtain ⟨hx, ha⟩ := mem_inter.mp hx
    refine mem_sdiff.mpr ⟨ha, fun hmem => ?_⟩
    exact (mem_sdiff.mp (hD hx)).2 (mem_biUnion.mpr ⟨i, mem_univ _, hmem⟩)
  have hbad := hi.trans (card_le_card hsub)
  rw [card_sdiff (hS i), hs i] at hbad
  omega

private theorem twoBlocks (hk : 3 ≤ k) {B : Fin 2 → Finset ℕ} (h : Normal (k+2) k 2 4 B) :
    False := by
  let S (i : Fin 2) := range (k+2) \ B i
  have hs (i) : (S i).card = 2 := by
    dsimp [S]
    rw [card_sdiff (h.sub i), card_range, h.size]
    omega
  let T := univ.biUnion S
  have hT : T.card ≤ 4 := calc
    _ ≤ ∑ i : Fin 2, (S i).card := card_biUnion_le
    _ = 4 := by simp [hs]
  have hsub : T ⊆ range (k+2) := biUnion_subset.mpr fun i _ => sdiff_subset
  obtain ⟨D, hTD, hD, hd⟩ := exists_subsuperset_card_eq hsub hT (by rw [card_range]; omega)
  obtain ⟨i, hi⟩ := h.cover D hD hd
  have hsD : S i ⊆ D \ B i := by
    intro x hx
    exact mem_sdiff.mpr ⟨hTD (mem_biUnion.mpr ⟨i, mem_univ _, hx⟩), (mem_sdiff.mp hx).2⟩
  have hu := card_le_card hsD
  rw [hs] at hu
  have he := card_sdiff_add_card_inter D (B i)
  omega

private theorem threeBlocks (hk : 3 ≤ k) {B : Fin 3 → Finset ℕ}
    (h : Normal ((3*k+1)/2+1) k 3 4 B) : False := by
  let v := (3*k+1)/2+1
  have hp : 1 < ((range v).filter fun x => (support B x).card = 1).card := by
    have ht := privateLower h
    dsimp [v]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hp
  obtain ⟨hxv, hx⟩ := mem_filter.mp hx
  obtain ⟨hyv, hy⟩ := mem_filter.mp hy
  obtain ⟨i, hi⟩ := card_eq_one.mp hx
  obtain ⟨j, hj⟩ := card_eq_one.mp hy
  have outside (l : Fin 3) : 2 < (range v \ B l).card := by
    dsimp [v]
    rw [card_sdiff (h.sub l), card_range, h.size]
    omega
  have h1 : ({x,y} : Finset ℕ).card < (range v \ B i).card := by
    rw [card_pair hxy]
    exact outside i
  obtain ⟨z, hz, hnz⟩ := exists_mem_not_mem_of_card_lt_card h1
  obtain ⟨hzv, hzi⟩ := mem_sdiff.mp hz
  simp only [mem_insert, mem_singleton, not_or] at hnz
  have h2 : ({z,x} : Finset ℕ).card < (range v \ B j).card := by
    rw [card_pair hnz.1]
    exact outside j
  obtain ⟨w, hw, hnw⟩ := exists_mem_not_mem_of_card_lt_card h2
  obtain ⟨hwv, hwj⟩ := mem_sdiff.mp hw
  simp only [mem_insert, mem_singleton, not_or] at hnw
  have hwy : w ≠ y := by
    intro e
    subst w
    exact hwj ((private_mem hj).mpr rfl)
  let D : Finset ℕ := {w,z,x,y}
  have hD : D ⊆ range v :=
    insert_subset hwv (insert_subset hzv (insert_subset hxv (singleton_subset_iff.mpr hyv)))
  have hd : D.card = 4 := by
    dsimp [D]
    rw [card_insert_of_not_mem (by simp [hnw.1, hnw.2, hwy]),
        card_insert_of_not_mem (by simp [hnz.1, hnz.2]), card_pair hxy]
  obtain ⟨l, hl⟩ := h.cover D hD hd
  have small : ∀ a b : ℕ, D ∩ B l ⊆ {a,b} → False := by
    intro a b hab
    have hbad := hl.trans (card_le_card hab)
    have hle := card_insert_le a ({b} : Finset ℕ)
    rw [card_singleton] at hle
    omega
  by_cases hli : l = i
  · by_cases hlj : l = j
    · apply small x y
      intro t ht
      obtain ⟨hd, hb⟩ := mem_inter.mp ht
      simp only [D, mem_insert, mem_singleton] at hd ⊢
      rcases hd with rfl | rfl | hmem
      · exact (hwj (hlj ▸ hb)).elim
      · exact (hzi (hli ▸ hb)).elim
      · exact hmem
    · apply small w x
      intro t ht
      obtain ⟨hd, hb⟩ := mem_inter.mp ht
      simp only [D, mem_insert, mem_singleton] at hd ⊢
      rcases hd with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hzi (hli ▸ hb)).elim
      · exact Or.inr rfl
      · exact (hlj ((private_mem hj).mp hb)).elim
  · by_cases hlj : l = j
    · apply small z y
      intro t ht
      obtain ⟨hd, hb⟩ := mem_inter.mp ht
      simp only [D, mem_insert, mem_singleton] at hd ⊢
      rcases hd with rfl | rfl | rfl | rfl
      · exact (hwj (hlj ▸ hb)).elim
      · exact Or.inl rfl
      · exact (hli ((private_mem hi).mp hb)).elim
      · exact Or.inr rfl
    · apply small w z
      intro t ht
      obtain ⟨hd, hb⟩ := mem_inter.mp ht
      simp only [D, mem_insert, mem_singleton] at hd ⊢
      rcases hd with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hli ((private_mem hi).mp hb)).elim
      · exact (hlj ((private_mem hj).mp hb)).elim

private theorem shift (k s d : ℕ) (hd : d ≤ 3) :
    bound k (s+2) (s+2+d) = s*k + bound k 2 (2+d) := by
  interval_cases d <;> simp [bound, Nat.add_mul, Nat.add_assoc]

private theorem slots (k s d : ℕ) (hk : 3 ≤ k) (hd : d ≤ 3) :
    k ≤ bound k (s+2) (s+2+d) + 1 ∧
    bound k (s+2) (s+2+d) + 1 ≤ (s+2+d)*k := by
  rw [shift k s d hd]
  interval_cases d <;> simp only [bound, Nat.add_mul] <;> norm_num <;> omega

private theorem shortList (k s d : ℕ) (hk : 3 ≤ k) (hd : d ≤ 3)
    (large : d ≤ 2 ∨ 100 ≤ k)
    (cnt : 2 * (bound k (s+2) (s+2+d) + 1) ≤ (s+2+d)*k + (s+2+d)) :
    s = 0 ∨ (s = 1 ∧ 2 ≤ d) ∨ (s = 2 ∧ d = 2 ∧ k = 3) := by
  rw [shift k s d hd] at cnt
  have h1 : s*3 ≤ s*k := Nat.mul_le_mul_left s hk
  have h2 : 2 ≤ s → 2*k+(s-2)*3 ≤ s*k := by
    intro hs
    have h := Nat.mul_le_mul_left (s-2) hk
    have e : 2*k+(s-2)*k = s*k := by rw [← Nat.add_mul, Nat.add_sub_of_le hs]
    omega
  interval_cases d <;> simp only [bound, Nat.add_mul] at cnt <;> norm_num at cnt <;> omega

private theorem removeStep (hb : 1 ≤ b) (hm : 2 ≤ m) (h : Normal v k b m B)
    (hu : ¬ UniquePrivate v b B) : Feasible (v-k) k (b-1) (m-2) := by
  obtain ⟨a, rfl⟩ : ∃ a, b = a+1 := ⟨b-1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, m = c+2 := ⟨m-2, by omega⟩
  exact removePrivate h hu

/-- Stronger than needed for an exact-size design: at the first forbidden
size, even blocks of cardinality at most k, possibly with repetitions or
points outside the universe, are ruled out by the listed core cases. -/
theorem necessity (k r b : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r) (hb : 1 ≤ b)
    (hbr : b ≤ r+3) (hlarge : b ≤ r+2 ∨ 100 ≤ k)
    (h24 : ∀ B, ¬ Normal (bound k 2 4 + 1) k 4 4 B)
    (h35 : ∀ B, Normal (bound k 3 5 + 1) k 5 6 B → UniquePrivate (bound k 3 5 + 1) 5 B → False)
    (h25 : 100 ≤ k → ∀ B, ¬ Normal (bound k 2 5 + 1) k 5 4 B)
    (h36 : 100 ≤ k → ∀ B, Normal (bound k 3 6 + 1) k 6 6 B →
      UniquePrivate (bound k 3 6 + 1) 6 B → False)
    (h46 : k = 3 → ∀ B, Normal (bound k 4 6 + 1) k 6 8 B →
      UniquePrivate (bound k 4 6 + 1) 6 B → False) :
    ¬ Feasible (bound k r b + 1) k b (2*r) := by
  by_cases small : b < r
  · exact fewBlocks small
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r-2, by omega⟩
  have hd : d ≤ 3 := by omega
  have large : d ≤ 2 ∨ 100 ≤ k := by omega
  clear hbr hlarge hr hb small
  induction s with
  | zero =>
    intro hf
    obtain ⟨B, h⟩ := normal_of_feasible (slots k 0 d hk hd).1 (slots k 0 d hk hd).2 hf
    interval_cases d
    · apply twoBlocks hk (B := B)
      simpa [bound, Nat.add_assoc] using h
    · apply threeBlocks hk (B := B)
      simpa [bound] using h
    · exact h24 B h
    · exact h25 (by omega) B h
  | succ s ih =>
    intro hf
    obtain ⟨B, h⟩ := normal_of_feasible (slots k (s+1) d hk hd).1
      (slots k (s+1) d hk hd).2 hf
    by_cases hu : UniquePrivate (bound k (s+1+2) (s+1+2+d) + 1) (s+1+2+d) B
    · have cnt := uniquePrivateCount h hu
      rcases shortList k (s+1) d hk hd large cnt with h0 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · omega
      · have hs : s = 0 := by omega
        subst s
        interval_cases d
        · exact h35 B h hu
        · exact h36 (by omega) B h hu
      · have hs : s = 1 := by omega
        subst s d
        exact h46 h3 B h hu
    have hf' := removeStep (by omega) (by omega) h hu
    apply ih
    convert hf' using 1
    · rw [shift k s d hd, shift k (s+1) d hd, Nat.succ_mul]
      omega
    · omega

end Lotto
