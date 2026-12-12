import Lotto.Model

/-!
# From finite block systems to counts of binary membership types

The key step is realization: every list of membership types respecting
the available multiplicities can be lifted to a set of distinct points.
-/

namespace Lotto
open Finset

namespace Encoding

/-- Binary encoding of the first n entries, least significant digit first. -/
private def pack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if f n then pack f n + 2^n else pack f n

private theorem pack_lt (f : ℕ → Bool) (n : ℕ) : pack f n < 2^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, Nat.pow_succ]
    split <;> omega

private theorem lower_digit {i j : ℕ} (h : i < j) (a : ℕ) :
    digit i (a + 2^j) = digit i a := by
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le h
  have he : j = i + (w+1) := by omega
  rw [digit, digit, he, Nat.pow_add, Nat.pow_succ, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.add_mul_mod_self_right]

private theorem pack_digit (f : ℕ → Bool) {i n : ℕ} (h : i < n) :
    digit i (pack f n) = (f i).toNat := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack]
    by_cases he : i = n
    · subst i
      cases hf : f n <;> simp [digit, Nat.div_eq_of_lt (pack_lt f n),
        Nat.add_div_right _ (Nat.two_pow_pos n)]
    · have hi : i < n := by omega
      split
      · rw [lower_digit hi, ih hi]
      · exact ih hi

variable {b k v m : ℕ} {B : Fin b → Finset ℕ}

def code (B : Fin b → Finset ℕ) (x : ℕ) : ℕ :=
  pack (fun i => if h : i < b then decide (x ∈ B ⟨i, h⟩) else false) b

private theorem code_lt (B : Fin b → Finset ℕ) (x : ℕ) : code B x < 2^b :=
  pack_lt _ _

theorem code_digit (B : Fin b → Finset ℕ) (x : ℕ) (i : Fin b) :
    digit i.val (code B x) = if x ∈ B i then 1 else 0 := by
  rw [code, pack_digit _ i.isLt]
  by_cases h : x ∈ B i <;> simp [i.isLt, h]

private theorem code_sum (B : Fin b → Finset ℕ) (D : Finset ℕ) (i : Fin b) :
    ∑ x ∈ D, digit i.val (code B x) = (D ∩ B i).card := by
  simp_rw [code_digit]
  rw [← card_filter, filter_mem_eq_inter]

/-- Count points in a particular fiber of a map to natural numbers. -/
def mult (f : ℕ → ℕ) (S : Finset ℕ) (a : ℕ) : ℕ :=
  (S.filter fun x => f x = a).card

private theorem weighted (B : Fin b → Finset ℕ) (v : ℕ) (g : ℕ → ℕ) :
    ∑ a ∈ range (2^b), mult (code B) (range v) a * g a =
    ∑ x ∈ range v, g (code B x) := by
  calc
    _ = ∑ a ∈ range (2^b), ∑ x ∈ (range v).filter (fun x => code B x = a), g a := by
      simp [mult]
    _ = ∑ x ∈ range v, ∑ a ∈ range (2^b), if code B x = a then g a else 0 := by
      simp_rw [sum_filter]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [sum_ite_eq, if_pos (mem_range.mpr (code_lt B x))]

/-- Realize a list of codes by distinct points. A point taken for the
head must be outside the tail's support by the strict fiber count. -/
private theorem realize (f : ℕ → ℕ) (S : Finset ℕ) (L : List ℕ)
    (h : ∀ a ∈ L, L.count a ≤ mult f S a) :
    ∃ D : Finset ℕ, D ⊆ S ∧ D.card = L.length ∧
      (∀ a, mult f D a = L.count a) ∧
      ∀ g : ℕ → ℕ, ∑ x ∈ D, g (f x) = (L.map g).sum := by
  induction L with
  | nil => exact ⟨∅, empty_subset _, by simp [mult]⟩
  | cons a L ih =>
    have ht : ∀ t ∈ L, L.count t ≤ mult f S t :=
      fun t he => List.count_le_count_cons.trans (h t (List.mem_cons_of_mem _ he))
    obtain ⟨D, hD, hlen, hc, hs⟩ := ih ht
    have ha := h a (List.mem_cons_self ..)
    rw [List.count_cons_self, ← hc] at ha
    have hh : mult f D a < mult f S a := ha
    obtain ⟨x, hx, hnot⟩ := exists_mem_not_mem_of_card_lt_card hh
    obtain ⟨hxS, hxa⟩ := mem_filter.mp hx
    have hn : x ∉ D := fun hd => hnot (mem_filter.mpr ⟨hd, hxa⟩)
    refine ⟨insert x D, insert_subset hxS hD,
      by rw [card_insert_of_not_mem hn, hlen, List.length_cons], ?_, ?_⟩
    · intro t
      have hnt : x ∉ D.filter (fun y => f y = t) := fun hm => hn (mem_filter.mp hm).1
      rw [mult, filter_insert, List.count_cons, ← hc t, mult]
      by_cases hat : a = t
      · rw [if_pos (hxa.trans hat), card_insert_of_not_mem hnt]
        simp [hat]
      · simp [hxa, hat]
    · intro g
      rw [sum_insert hn, hxa, hs, List.map_cons, List.sum_cons]

private theorem zero (h : Normal v k b m B) : mult (code B) (range v) 0 = 0 := by
  rw [mult, card_eq_zero, eq_empty_iff_forall_not_mem]
  intro x hx
  obtain ⟨hxv, hx0⟩ := mem_filter.mp hx
  obtain ⟨i, hi⟩ := h.used x hxv
  have he := code_digit B x i
  rw [hx0, if_pos hi] at he
  simp [digit] at he

private theorem singleton (u : UniquePrivate v b B) (i : ℕ) (hi : i < b) :
    mult (code B) (range v) (2^i) ≤ 1 := by
  apply le_trans _ (u ⟨i, hi⟩)
  apply card_le_card
  intro x hx
  obtain ⟨hxv, hx2⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hxv, ?_⟩
  ext j
  have hd := code_digit B x j
  rw [hx2, digit, ← Nat.toNat_testBit, Nat.testBit_two_pow] at hd
  rw [mem_support, mem_singleton]
  by_cases hij : i = j.val
  · have he : j = ⟨i, hi⟩ := Fin.ext hij.symm
    by_cases hj : x ∈ B j
    · exact iff_of_true hj he
    · simp [hij, hj] at hd
  · have he : j ≠ ⟨i, hi⟩ := fun hj => hij (congrArg Fin.val hj.symm)
    by_cases hj : x ∈ B j
    · simp [hij, hj] at hd
    · exact iff_of_false hj he

end Encoding

open Encoding

theorem encodeExact {v k b m : ℕ} {B : Fin b → Finset ℕ}
    (h : Normal v k b m B) (u : UniquePrivate v b B) :
    Model v k b m (mult (code B) (range v)) := by
  refine ⟨?_, ?_, Encoding.zero h, Encoding.singleton u, ?_⟩
  · simpa using weighted B v (fun _ => 1)
  · intro i hi
    rw [weighted, code_sum B _ ⟨i, hi⟩, inter_eq_right.mpr (h.sub _), h.size]
  · intro L hlen hthin hcount
    obtain ⟨D, hD, hd, _, hs⟩ := realize (code B) (range v) L hcount
    obtain ⟨i, hi⟩ := h.cover D hD (hd.trans hlen)
    have he := hs (digit i.val)
    rw [code_sum B D i] at he
    have ht := hthin i.val i.isLt
    omega

theorem encode {v k b m : ℕ} {B : Fin b → Finset ℕ}
    (h : Normal v k b m B) (u : UniquePrivate v b B) :
    ∃ c, Model v k b m c :=
  ⟨_, encodeExact h u⟩

/-- Two repeated pair types after relabeling their common block as label 4. -/
theorem encodePair {v k : ℕ} {B : Fin 5 → Finset ℕ}
    (h : Normal v k 5 4 B) (u : UniquePrivate v 5 B)
    (h1 : 2 ≤ ((range v).filter fun x => support B x = {1,4}).card)
    (h2 : 2 ≤ ((range v).filter fun x => support B x = {2,4}).card) :
    ∃ c, Model v k 5 4 c ∧ 2 ≤ c 18 ∧ 2 ≤ c 20 := by
  refine ⟨_, encodeExact h u, h1.trans (card_le_card ?_), h2.trans (card_le_card ?_)⟩
  all_goals
    intro x hx
    obtain ⟨hv, hs⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hv, ?_⟩
    simp only [code, ← mem_support, hs]
    decide

end Lotto
