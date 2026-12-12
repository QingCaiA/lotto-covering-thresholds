import Lotto.Reduction
import Lotto.Exact
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Basic

/-! A first symmetry reduction for the five-block, four-draw obstruction.
All labels below are numbered from zero. -/
namespace Lotto
open Finset

variable {v k b : ℕ} {B : Fin b → Finset ℕ}

/-- If two points have exactly the same pair of labels, the union of those
two blocks misses at most one point. Otherwise the four points give a bad draw. -/
theorem repeatedPairOutside (h : Normal v k b 4 B) {i j : Fin b}
    (hm : 2 ≤ ((range v).filter fun x => support B x = {i,j}).card) :
    (range v \ (B i ∪ B j)).card ≤ 1 := by
  by_contra! ho
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hm
  obtain ⟨xv, xs⟩ := mem_filter.mp hx
  obtain ⟨yv, ys⟩ := mem_filter.mp hy
  have xi : x ∈ B i := mem_support.mp (by rw [xs]; simp)
  have yi : y ∈ B i := mem_support.mp (by rw [ys]; simp)
  obtain ⟨D, hD, hd⟩ := exists_subset_card_eq (show 2 ≤ _ from ho)
  have sx : x ∉ D := fun ht => (mem_sdiff.mp (hD ht)).2 (mem_union_left _ xi)
  have sy : y ∉ D := fun ht => (mem_sdiff.mp (hD ht)).2 (mem_union_left _ yi)
  let T := insert x (insert y D)
  have hT : T ⊆ range v := insert_subset xv (insert_subset yv (hD.trans sdiff_subset))
  have htc : T.card = 4 := by
    dsimp [T]
    rw [card_insert_of_not_mem (by simp [hxy, sx]), card_insert_of_not_mem sy, hd]
  obtain ⟨l, hl⟩ := h.cover T hT htc
  by_cases hmem : l ∈ ({i,j} : Finset (Fin b))
  · have hsub : T ∩ B l ⊆ ({x,y} : Finset ℕ) := by
      intro z hz
      obtain ⟨hz, hbl⟩ := mem_inter.mp hz
      rcases mem_insert.mp hz with rfl | hz
      · simp
      rcases mem_insert.mp hz with rfl | hz
      · simp
      have hn := (mem_sdiff.mp (hD hz)).2
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact (hn (mem_union_left _ hbl)).elim
      · exact (hn (mem_union_right _ hbl)).elim
    have hbad := hl.trans (card_le_card hsub)
    rw [card_pair hxy] at hbad
    omega
  · have hsub : T ∩ B l ⊆ D := by
      intro z hz
      obtain ⟨hz, hbl⟩ := mem_inter.mp hz
      rcases mem_insert.mp hz with rfl | hz
      · have he := mem_support.mpr hbl
        rw [xs] at he
        exact (hmem he).elim
      rcases mem_insert.mp hz with rfl | hz
      · have he := mem_support.mpr hbl
        rw [ys] at he
        exact (hmem he).elim
      · exact hz
    have hbad := hl.trans (card_le_card hsub)
    omega

private theorem privateAtMost (u : UniquePrivate v b B) :
    ((range v).filter fun x => (support B x).card = 1).card ≤ b := by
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

/-- Counting the incidences not supplied by high-degree points gives
a lower bound on the number of points of degree two. -/
theorem degreeTwoLower (h : Normal v k b 4 B) (u : UniquePrivate v b B) :
    3 * v ≤ b * k + 2 * b + ((range v).filter fun x => (support B x).card = 2).card := by
  have hl : 3 * v ≤ b * k + 2 * ((range v).filter fun x => (support B x).card = 1).card +
      ((range v).filter fun x => (support B x).card = 2).card := by
    rw [← incidence h, card_filter, card_filter, two_mul, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
    have ht : 3 * v = ∑ _x ∈ range v, 3 := by simp [Nat.mul_comm]
    rw [ht]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨i, hi⟩ := h.used x hx
    have hp : 0 < (support B x).card := card_pos.mpr ⟨i, mem_support.mpr hi⟩
    split <;> split <;> omega
  have := privateAtMost u
  omega

private theorem pairTypes {B : Fin 5 → Finset ℕ} (h : Normal v k 5 4 B)
    (vh : 5*v > 9*k+1) (hk : 100 ≤ k) :
    ∃ i j : Fin 5, i ≠ j ∧ 2 ≤ ((range v).filter fun x => support B x = {i,j}).card ∧
      ∃ t : Finset (Fin 5), t ≠ {i,j} ∧ t.card = 2 ∧
        2 ≤ ((range v).filter fun x => support B x = t).card := by
  let P := powersetCard 2 (univ : Finset (Fin 5))
  let F (t : Finset (Fin 5)) := (range v).filter fun x => support B x = t
  have hp : P.card = 10 := by
    dsimp [P]
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have hcnt := degreeTwoLower h (uniqueFour h (by omega))
  have he : ((range v).filter fun x => (support B x).card = 2).card ≤ ∑ t ∈ P, (F t).card := by
    refine le_trans (card_le_card ?_) card_biUnion_le
    intro x hx
    obtain ⟨hx, hs⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨support B x, mem_powersetCard.mpr ⟨subset_univ _, hs⟩,
      mem_filter.mpr ⟨hx, rfl⟩⟩
  have h1 : ∃ t ∈ P, 2 ≤ (F t).card := by
    by_contra! hn
    have ht : ∑ t ∈ P, (F t).card ≤ ∑ _ ∈ P, 1 :=
      sum_le_sum fun t ht => Nat.le_of_lt_succ (hn t ht)
    simp [hp] at ht
    omega
  obtain ⟨t, ht, hm⟩ := h1
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ht).2
  refine ⟨i, j, hij, hm, ?_⟩
  have hsub : F {i,j} ⊆ B i ∩ B j := by
    intro x hx
    obtain ⟨_, eq⟩ := mem_filter.mp hx
    simp only [mem_inter, ← mem_support, eq, mem_insert, mem_singleton]
    simp
  have hle := card_le_card hsub
  have hu := repeatedPairOutside h hm
  have hab := card_union_add_card_inter (B i) (B j)
  rw [h.size, h.size] at hab
  have hn := card_sdiff_add_card_inter (range v) (B i ∪ B j)
  rw [card_range, inter_eq_right.mpr (union_subset (h.sub i) (h.sub j))] at hn
  by_contra! ht'
  have lo : ∑ t ∈ P.erase {i,j}, (F t).card ≤ ∑ _ ∈ P.erase {i,j}, 1 := by
    refine sum_le_sum fun t hmem => ?_
    obtain ⟨hne,htm⟩ := mem_erase.mp hmem
    exact Nat.le_of_lt_succ (ht' t hne (mem_powersetCard.mp htm).2)
  have hsplit := add_sum_erase P (fun t => (F t).card) ht
  dsimp only at hsplit
  simp [card_erase_of_mem ht, hp] at lo
  omega

/-- Choose two repeated pairs with a common label. -/
private theorem touching {B : Fin 5 → Finset ℕ} (h : Normal v k 5 4 B)
    (vh : 5*v > 9*k+1) (hk : 100 ≤ k) :
    ∃ a d c : Fin 5, a ≠ c ∧ d ≠ c ∧ a ≠ d ∧
      2 ≤ ((range v).filter fun x => support B x = {a,c}).card ∧
      2 ≤ ((range v).filter fun x => support B x = {d,c}).card := by
  obtain ⟨i,j,hij,hm,t,htne,ht,hm'⟩ := pairTypes h vh hk
  have touch : i ∈ t ∨ j ∈ t := by
    by_contra! ht'
    have hsub : ((range v).filter fun x => support B x = t) ⊆ range v \ (B i ∪ B j) := by
      intro x hx
      obtain ⟨hx, eq⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨hx, ?_⟩
      simp [← mem_support, eq, ht'.1, ht'.2]
    have hbad := hm'.trans ((card_le_card hsub).trans (repeatedPairOutside h hm))
    omega
  obtain ⟨a,c,hac,he,hc⟩ : ∃ a c : Fin 5, a ≠ c ∧
      ({a,c} : Finset (Fin 5)) = {i,j} ∧ c ∈ t := by
    rcases touch with hi | hj
    · exact ⟨j, i, hij.symm, by ext x; simp [or_comm], hi⟩
    · exact ⟨i, j, hij, rfl, hj⟩
  obtain ⟨d,hd⟩ := card_eq_one.mp (show (t.erase c).card = 1 by
    rw [card_erase_of_mem hc, ht])
  have hdc : d ≠ c := (mem_erase.mp (show d ∈ t.erase c by rw [hd]; simp)).1
  have ht' : ({d,c} : Finset (Fin 5)) = t := by
    have hswap : ({d,c} : Finset (Fin 5)) = {c,d} := by ext x; simp [or_comm]
    rw [hswap, ← hd, insert_erase hc]
  have had : a ≠ d := by
    intro eq
    subst d
    exact htne (ht'.symm.trans he)
  refine ⟨a, d, c, hac, hdc, had, ?_, ?_⟩
  · rw [he]
    exact hm
  · rw [ht']
    exact hm'

private theorem align (a d c : Fin 5) (hac : a ≠ c) (hdc : d ≠ c) (had : a ≠ d) :
    ∃ e : Equiv.Perm (Fin 5), e 1 = a ∧ e 2 = d ∧ e 4 = c := by
  let e := Equiv.swap (4 : Fin 5) c
  have e4 : e 4 = c := Equiv.swap_apply_left _ _
  let f := e.trans (Equiv.swap (e 1) a)
  have f1 : f 1 = a := by simp [f]
  have f4 : f 4 = c := by
    have ne : e 4 ≠ e 1 := e.injective.ne (by decide)
    have nc : e 4 ≠ a := by rw [e4]; exact hac.symm
    exact (Equiv.swap_apply_of_ne_of_ne ne nc).trans e4
  let g := f.trans (Equiv.swap (f 2) d)
  have g1 : g 1 = a := by
    have ne : f 1 ≠ f 2 := f.injective.ne (by decide)
    have nc : f 1 ≠ d := by rw [f1]; exact had
    exact (Equiv.swap_apply_of_ne_of_ne ne nc).trans f1
  have g4 : g 4 = c := by
    have ne : f 4 ≠ f 2 := f.injective.ne (by decide)
    have nc : f 4 ≠ d := by rw [f4]; exact hdc.symm
    exact (Equiv.swap_apply_of_ne_of_ne ne nc).trans f4
  exact ⟨g, g1, by simp [g], g4⟩

/-- Without loss of generality two repeated pairs are 14 and 24. -/
theorem center {v k : ℕ} {B : Fin 5 → Finset ℕ} (h : Normal v k 5 4 B)
    (vh : 5*v > 9*k+1) (hk : 100 ≤ k) :
    ∃ B', Normal v k 5 4 B' ∧
      2 ≤ ((range v).filter fun x => support B' x = {1,4}).card ∧
      2 ≤ ((range v).filter fun x => support B' x = {2,4}).card := by
  obtain ⟨a,d,c,hac,hdc,had,hm,hm'⟩ := touching h vh hk
  obtain ⟨e,e1,e2,e4⟩ := align a d c hac hdc had
  let C : Fin 5 → Finset ℕ := fun i => B (e i)
  have hn : Normal v k 5 4 C := by
    refine ⟨fun i => h.sub (e i), fun i => h.size (e i), ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi⟩ := h.used x hx
      obtain ⟨j,rfl⟩ := e.surjective i
      exact ⟨j, hi⟩
    · intro D hD hd
      obtain ⟨i, hi⟩ := h.cover D hD hd
      obtain ⟨j,rfl⟩ := e.surjective i
      exact ⟨j, hi⟩
  have move (i : Fin 5) :
      ((range v).filter fun x => support B x = {e i,e 4}) ⊆
        ((range v).filter fun x => support C x = {i,4}) := by
    intro x hx
    obtain ⟨hx, eq⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx, ?_⟩
    ext z
    rw [mem_support]
    change x ∈ B (e z) ↔ _
    rw [← mem_support, eq]
    simp
  refine ⟨C, hn, ?_, ?_⟩
  · have m1 := move 1
    rw [e1, e4] at m1
    exact hm.trans (card_le_card m1)
  · have m2 := move 2
    rw [e2, e4] at m2
    exact hm'.trans (card_le_card m2)

end Lotto
