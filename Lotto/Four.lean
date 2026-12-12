import Lotto.Reduction

/-!
# Four blocks for four-point draws

This is the obstruction in Section 4. A private point would force too many
incidences on the other three labels. When there is no private point, more
than k+1 points have degree two. Their supports then yield two disjoint
pairs of points, each pair using every label at most once.
-/

namespace Lotto
namespace Four
open Finset

variable {v k : ℕ} {B : Fin 4 → Finset ℕ}

private theorem hits (h : Normal v k 4 4 B) (T : Finset (Fin 4)) :
    ∑ w ∈ range v, (support B w ∩ T).card = T.card*k := by
  simp only [support, filter_inter, univ_inter, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ T, k := by
      refine sum_congr rfl fun i _ => ?_
      rw [← card_filter (fun x => x ∈ B i), filter_mem_eq_inter,
        inter_eq_right.mpr (h.sub i), h.size i]
    _ = _ := by simp

/-- Every point except x must meet T. If every point outside block a meets
T at least q times, sum the extra q−1 incidences over the outsiders. -/
private theorem demand (h : Normal v k 4 4 B) {a : Fin 4} {x : ℕ}
    (hx : x ∈ B a) (T : Finset (Fin 4)) (q : ℕ)
    (base : ∀ w ∈ range v, w ≠ x → ∃ i ∈ T, w ∈ B i)
    (more : ∀ w ∈ range v \ B a, q ≤ (support B w ∩ T).card) :
    v+(v-k)*(q-1) ≤ T.card*k+1 := by
  calc
    _ = ∑ w ∈ range v, (1 + if w ∈ range v \ B a then q-1 else 0) := by
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sdiff_subset]
      simp [card_sdiff (h.sub a), h.size]
    _ ≤ ∑ w ∈ range v, ((support B w ∩ T).card + if w=x then 1 else 0) := by
      refine sum_le_sum fun w hw => ?_
      by_cases he : w = x
      · simp [he, hx]
      obtain ⟨i, hi, hwi⟩ := base w hw he
      have hp : 0 < (support B w ∩ T).card :=
        card_pos.mpr ⟨i, mem_inter.mpr ⟨mem_support.mpr hwi, hi⟩⟩
      by_cases ho : w ∈ range v \ B a
      · rw [if_pos ho, if_neg he]
        have := more w ho
        omega
      · rw [if_neg ho, if_neg he]
        omega
    _ = _ := by rw [sum_add_distrib, hits h]; simp [h.sub a hx]

/-- For two distinct outsiders y,z of the block owning a private point x,
the blocks containing both y and z cover the universe except x. -/
private theorem common (h : Normal v k 4 4 B) (hv : 4 ≤ v)
    {a : Fin 4} {x y z : ℕ} (hx : x ∈ B a) (hs : support B x = {a})
    (hy : y ∈ range v \ B a) (hz : z ∈ range v \ B a) (hne : y ≠ z) :
    ∀ w ∈ range v, w ≠ x → ∃ i ∈ support B y ∩ support B z, w ∈ B i := by
  intro w hw hwx
  obtain ⟨hyv, hya⟩ := mem_sdiff.mp hy
  obtain ⟨hzv, hza⟩ := mem_sdiff.mp hz
  have hS : ({x,y,z,w} : Finset ℕ) ⊆ range v := by
    exact insert_subset (h.sub a hx) (insert_subset hyv
      (insert_subset hzv (singleton_subset_iff.mpr hw)))
  have hcard : ({x,y,z,w} : Finset ℕ).card ≤ 4 := by
    apply (card_insert_le _ _).trans
    have := card_insert_le y ({z,w} : Finset ℕ)
    have hid := card_insert_le z ({w} : Finset ℕ)
    rw [card_singleton] at hid
    omega
  obtain ⟨D, hSD, hD, h4⟩ := exists_subsuperset_card_eq hS hcard (by simpa using hv)
  have hxD : x ∈ D := hSD (by simp)
  have hyD : y ∈ D := hSD (by simp)
  have hzD : z ∈ D := hSD (by simp)
  have hwD : w ∈ D := hSD (by simp)
  obtain ⟨i, hi⟩ := h.cover D hD h4
  have hia : i ≠ a := by
    rintro rfl
    have hsub : D ∩ B i ⊆ (D.erase y).erase z := by
      intro u hu
      obtain ⟨huD, hui⟩ := mem_inter.mp hu
      exact mem_erase.mpr ⟨fun eq => hza (eq ▸ hui),
        mem_erase.mpr ⟨fun eq => hya (eq ▸ hui), huD⟩⟩
    have hc := hi.trans (card_le_card hsub)
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hzD⟩), card_erase_of_mem hyD, h4] at hc
    omega
  have hxi : x ∉ B i := by
    intro hh
    have := mem_support.mpr hh
    rw [hs, mem_singleton] at this
    exact hia this
  have heq : D ∩ B i = D.erase x := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨huD, hui⟩ := mem_inter.mp hu
      exact mem_erase.mpr ⟨fun eq => hxi (eq ▸ hui), huD⟩
    · rw [card_erase_of_mem hxD, h4]
      exact hi
  have all : ∀ u ∈ D, u ≠ x → u ∈ B i := by
    intro u hu hux
    have hu' := mem_erase.mpr ⟨hux, hu⟩
    rw [← heq] at hu'
    exact (mem_inter.mp hu').2
  exact ⟨i, mem_inter.mpr ⟨mem_support.mpr (all y hyD (fun eq => hya (eq.symm ▸ hx))),
    mem_support.mpr (all z hzD (fun eq => hza (eq.symm ▸ hx)))⟩, all w hwD hwx⟩

private theorem noPrivate (h : Normal v k 4 4 B)
    (hk : 3 ≤ k) (hv : 5*k+2 ≤ 3*v) (x : ℕ) (hxv : x ∈ range v) :
    2 ≤ (support B x).card := by
  by_contra! hsmall
  obtain ⟨a, hx⟩ := h.used x hxv
  have hpos : 0 < (support B x).card := card_pos.mpr ⟨a, mem_support.mpr hx⟩
  have hs : support B x = {a} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_support.mpr hx))
      (by rw [card_singleton]; omega)).symm
  let O := range v \ B a
  have hO : 1 < O.card := by
    unfold O
    rw [card_sdiff (h.sub a), card_range, h.size]
    omega
  have pair (y z : ℕ) (hy : y ∈ O) (hz : z ∈ O) (hne : y ≠ z) :
      2 ≤ (support B y ∩ support B z).card := by
    have hbase := common h (by omega) hx hs hy hz hne
    have hlow := demand h hx _ 1 hbase (by
      intro w hw
      have hwx : w ≠ x := fun e => (mem_sdiff.mp hw).2 (e.symm ▸ hx)
      obtain ⟨i, hi, hwi⟩ := hbase w (mem_sdiff.mp hw).1 hwx
      exact card_pos.mpr ⟨i, mem_inter.mpr ⟨mem_support.mpr hwi, hi⟩⟩)
    by_contra! bad
    have := Nat.mul_le_mul_right k (show (support B y ∩ support B z).card ≤ 1 by omega)
    omega
  have out (y : ℕ) (hy : y ∈ O) : 3 ≤ (support B y).card := by
    obtain ⟨z, hz, hzy⟩ := exists_ne_of_one_lt_card hO y
    have hbase := common h (by omega) hx hs hy hz hzy.symm
    have hlow := demand h hx (support B y) 2 (by
      intro w hw he
      obtain ⟨i, hi, hwi⟩ := hbase w hw he
      exact ⟨i, (mem_inter.mp hi).1, hwi⟩) (by
        intro w hw
        by_cases he : w = y
        · rw [he, inter_self]
          exact (pair z y hz hy hzy).trans (card_le_card inter_subset_right)
        exact pair w y hw hy he)
    by_contra! bad
    have := Nat.mul_le_mul_right k (show (support B y).card ≤ 2 by omega)
    omega
  obtain ⟨y,hy,z,hz,hne⟩ := one_lt_card.mp hO
  have hbase := common h (by omega) hx hs hy hz hne
  have hlow := demand h hx (univ.erase a) 3 (by
    intro w hw he
    obtain ⟨i, hi, hwi⟩ := hbase w hw he
    have hia : i ≠ a := fun e => (mem_sdiff.mp hy).2 (e ▸ mem_support.mp (mem_inter.mp hi).1)
    exact ⟨i, mem_erase.mpr ⟨hia, mem_univ _⟩, hwi⟩) (by
      intro w hw
      have hw' : support B w ⊆ univ.erase a := by
        intro i hi
        refine mem_erase.mpr ⟨?_, mem_univ _⟩
        exact fun e => (mem_sdiff.mp hw).2 (e ▸ mem_support.mp hi)
      rw [inter_eq_left.mpr hw']
      exact out w hw)
  simp only [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin] at hlow
  omega

/-- If X={a,b} meets Y and Z, with a absent from Y and b absent from Z,
these three pairwise intersecting edges form a triangle. Any two-set meeting
all three lies in that triangle. -/
private theorem triangle {X Y Z W : Finset (Fin 4)} {a b : Fin 4}
    (hX : X = {a,b}) (hZ : Z.card = 2) (hW : W.card = 2)
    (ha : a ∉ Y) (hb : b ∉ Z)
    (hxz : ∃ i ∈ X, i ∈ Z) (hyz : ∃ i ∈ Y, i ∈ Z)
    (hwx : ∃ i ∈ W, i ∈ X) (hwy : ∃ i ∈ W, i ∈ Y) (hwz : ∃ i ∈ W, i ∈ Z) :
    W ⊆ X ∪ Y := by
  have noCommon (i) (hi : i ∈ X) (hi' : i ∈ Y) (hi'' : i ∈ Z) : False := by
    rw [hX, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ha hi'
    · exact hb hi''
  obtain ⟨j,hj,hj'⟩ := hxz
  obtain ⟨l,hl,hl'⟩ := hyz
  have hjl : j ≠ l := fun e => noCommon j hj (e.symm ▸ hl) hj'
  have hsub : Z ⊆ X ∪ Y := by
    have he : ({j,l} : Finset (Fin 4)) = Z :=
      eq_of_subset_of_card_le (insert_subset hj' (singleton_subset_iff.mpr hl'))
        (by rw [hZ, card_pair hjl])
    rw [← he]
    exact insert_subset (mem_union_left _ hj) (singleton_subset_iff.mpr (mem_union_right _ hl))
  obtain ⟨p,hp,hp'⟩ := hwx
  obtain ⟨q,hq,hq'⟩ := hwy
  obtain ⟨r,hr,hr'⟩ := hwz
  intro u hu
  by_contra bad
  have hup : u ≠ p := fun e => bad (e.symm ▸ mem_union_left Y hp')
  have he : ({u,p} : Finset (Fin 4)) = W :=
    eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hp))
      (by rw [hW, card_pair hup])
  rw [← he, mem_insert, mem_singleton] at hq hr
  have hqp : q = p := hq.resolve_left (fun e => bad (e ▸ mem_union_right X hq'))
  have hrp : r = p := hr.resolve_left (fun e => bad (e ▸ hsub hr'))
  exact noCommon p hp' (hqp ▸ hq') (hrp ▸ hr')

/-- More than k pair points cannot all meet each other. Every label occurs
on at least one of those points, and no label occurs on all of them. -/
private theorem findPair (h : Normal v k 4 4 B) (hv : v ≤ 2*k)
    (E : Finset ℕ) (sub : E ⊆ range v)
    (deg : ∀ x ∈ E, (support B x).card = 2) (big : k < E.card) :
    ∃ x ∈ E, ∃ y ∈ E, Disjoint (support B x) (support B y) := by
  by_contra! no
  have meet : ∀ x ∈ E, ∀ y ∈ E, ∃ i ∈ support B x, i ∈ support B y :=
    fun x hx y hy => not_disjoint_iff.mp (no x hx y hy)
  have absent (i : Fin 4) : ∃ y ∈ E, i ∉ support B y := by
    by_contra! hall
    have hsub : E ⊆ B i := fun y hy => mem_support.mp (hall y hy)
    have hc := card_le_card hsub
    rw [h.size] at hc
    omega
  have present (i : Fin 4) : ∃ y ∈ E, i ∈ support B y := by
    by_contra! hall
    have hsub : E ⊆ range v \ B i := fun y hy =>
      mem_sdiff.mpr ⟨sub hy, fun hi => hall y hy (mem_support.mpr hi)⟩
    have hc := card_le_card hsub
    rw [card_sdiff (h.sub i), card_range, h.size] at hc
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨a,b,_,he⟩ := card_eq_two.mp (deg x hx)
  obtain ⟨y,hy,ha⟩ := absent a
  obtain ⟨z,hz,hb⟩ := absent b
  have hu : (univ : Finset (Fin 4)) ⊆ support B x ∪ support B y := by
    intro i _
    obtain ⟨w,hw,hi⟩ := present i
    exact triangle he (deg z hz) (deg w hw) ha hb
      (meet x hx z hz) (meet y hy z hz) (meet w hw x hx) (meet w hw y hy) (meet w hw z hz) hi
  obtain ⟨i,hi,hj⟩ := meet x hx y hy
  have hpos : 0 < (support B x ∩ support B y).card := card_pos.mpr ⟨i, mem_inter.mpr ⟨hi,hj⟩⟩
  have hc := card_le_card hu
  rw [card_univ, Fintype.card_fin] at hc
  have eq := card_union_add_card_inter (support B x) (support B y)
  rw [deg x hx, deg y hy] at eq
  omega

private theorem pairHits {x y : ℕ} (hd : Disjoint (support B x) (support B y))
    (i : Fin 4) : (B i ∩ {x,y}).card ≤ 1 := by
  by_cases hx : x ∈ B i
  · have hy : y ∉ B i := fun hs =>
      disjoint_left.mp hd (mem_support.mpr hx) (mem_support.mpr hs)
    have hs : B i ∩ {x,y} ⊆ {x} := by
      intro u hu
      obtain ⟨hui,hu⟩ := mem_inter.mp hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact mem_singleton_self _
      · exact (hy hui).elim
    simpa using card_le_card hs
  · have hs : B i ∩ {x,y} ⊆ {y} := by
      intro u hu
      obtain ⟨hui,hu⟩ := mem_inter.mp hu
      rcases mem_insert.mp hu with rfl | hy
      · exact (hx hui).elim
      · exact hy
    simpa using card_le_card hs

private theorem noTwoPairs (h : Normal v k 4 4 B) {x y z w : ℕ}
    (hx : x ∈ range v) (hy : y ∈ range v) (hz : z ∈ range v) (hw : w ∈ range v)
    (dxy : Disjoint (support B x) (support B y)) (dzw : Disjoint (support B z) (support B w))
    (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) : False := by
  have hxy : x ≠ y := by
    rintro rfl
    obtain ⟨i,hi⟩ := h.used x hx
    exact disjoint_left.mp dxy (mem_support.mpr hi) (mem_support.mpr hi)
  have hzw : z ≠ w := by
    rintro rfl
    obtain ⟨i,hi⟩ := h.used z hz
    exact disjoint_left.mp dzw (mem_support.mpr hi) (mem_support.mpr hi)
  have hd : Disjoint ({x,y} : Finset ℕ) {z,w} := by
    simp [hxz.symm,hxw.symm,hyz.symm,hyw.symm]
  have sub : ({x,y} : Finset ℕ) ∪ {z,w} ⊆ range v :=
    union_subset (insert_subset hx (singleton_subset_iff.mpr hy))
      (insert_subset hz (singleton_subset_iff.mpr hw))
  obtain ⟨i,hi⟩ := h.cover _ sub (by rw [card_union_of_disjoint hd, card_pair hxy, card_pair hzw])
  rw [inter_comm, inter_union_distrib_left] at hi
  have hle := hi.trans (card_union_le _ _)
  have h1 := pairHits dxy i
  have h2 := pairHits dzw i
  omega

/-- Deleting either endpoint of a disjoint pair still leaves more than
k edges. Any disjoint pair in the remaining graph must use the other
endpoint, as two independent pairs would form a bad draw. -/
private theorem extra (h : Normal v k 4 4 B) (hv : v ≤ 2*k)
    (E : Finset ℕ) (sub : E ⊆ range v)
    (deg : ∀ x ∈ E, (support B x).card = 2) (big : k+1 < E.card)
    {x y : ℕ} (hx : x ∈ E) (hy : y ∈ E) (dxy : Disjoint (support B x) (support B y)) :
    ∃ z ∈ E, z ≠ x ∧ z ≠ y ∧ Disjoint (support B y) (support B z) := by
  have hbig : k < (E.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨p,hp,q,hq,hpq⟩ := findPair h hv (E.erase x) ((erase_subset _ _).trans sub)
    (fun w hw => deg w (mem_erase.mp hw).2) hbig
  obtain ⟨hpx,hp⟩ := mem_erase.mp hp
  obtain ⟨hqx,hq⟩ := mem_erase.mp hq
  have hne : p ≠ q := by
    rintro rfl
    obtain ⟨i,hi⟩ := h.used p (sub hp)
    exact disjoint_left.mp hpq (mem_support.mpr hi) (mem_support.mpr hi)
  by_cases hpy : p = y
  · subst p
    exact ⟨q,hq,hqx,hne.symm,hpq⟩
  by_cases hqy : q = y
  · subst q
    exact ⟨p,hp,hpx,hpy,hpq.symm⟩
  exact (noTwoPairs h (sub hx) (sub hy) (sub hp) (sub hq) dxy hpq
    hpx.symm hqx.symm (Ne.symm hpy) (Ne.symm hqy)).elim

theorem impossible (h : Normal v k 4 4 B) (hk : 3 ≤ k) (hv : 5*k+2 ≤ 3*v)
    (hvk : v ≤ 2*k) : False := by
  let E := (range v).filter fun x => (support B x).card = 2
  have sub : E ⊆ range v := filter_subset _ _
  have deg (x : ℕ) (hx : x ∈ E) : (support B x).card = 2 := (mem_filter.mp hx).2
  have big : k+1 < E.card := by
    have hcount : 3*v ≤ 4*k + E.card := by
      unfold E
      rw [← incidence h, card_filter, ← sum_add_distrib]
      have eq : 3*v = ∑ _x ∈ range v, 3 := by simp [Nat.mul_comm]
      rw [eq]
      apply sum_le_sum
      intro x hx
      have := noPrivate h hk hv x hx
      split <;> omega
    omega
  obtain ⟨x,hx,y,hy,dxy⟩ := findPair h hvk E sub deg (by omega)
  obtain ⟨p,hp,hpx,hpy,dyp⟩ := extra h hvk E sub deg big hx hy dxy
  obtain ⟨q,hq,hqy,hqx,dxq⟩ := extra h hvk E sub deg big hy hx dxy.symm
  have hyx : y ≠ x := by
    intro e
    subst y
    obtain ⟨i,hi⟩ := h.used x (sub hx)
    exact disjoint_left.mp dxy (mem_support.mpr hi) (mem_support.mpr hi)
  have hpq : p ≠ q := by
    intro e
    subst q
    have hj : Disjoint (support B x ∪ support B y) (support B p) :=
      disjoint_union_left.mpr ⟨dxq,dyp⟩
    have hcard := card_le_univ ((support B x ∪ support B y) ∪ support B p)
    rw [card_union_of_disjoint hj, card_union_of_disjoint dxy,
      deg x hx, deg y hy, deg p hp, Fintype.card_fin] at hcard
    omega
  exact noTwoPairs h (sub hy) (sub hp) (sub hx) (sub hq) dyp dxq hyx hqy.symm hpx hpq

end Four

theorem fourFour (k : ℕ) (hk : 3 ≤ k) : ∀ B, ¬ Normal (bound k 2 4 + 1) k 4 4 B := by
  intro B h
  apply Four.impossible h hk <;> simp [bound] <;> omega

end Lotto
