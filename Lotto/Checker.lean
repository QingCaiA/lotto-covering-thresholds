import Lotto.Model
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Kernel-checked search certificates for the two large-block base cases.
Every path describes lower and upper bounds on the multiplicities c(a).
Leaf D exhibits a draw. Leaf W prices the blocks using one decimal digit
per block. The checker is deliberately independent of the search strategy.
-/

namespace Lotto.Search
open Finset

inductive Tree
  | S (a t : ℕ) (high low : Tree)
  | D (row : List ℕ)
  | W (w q : ℕ)

def addTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addTo f n + f n

theorem add_eq (f : ℕ → ℕ) (n : ℕ) : addTo f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [addTo]
  | succ n ih => rw [addTo, ih, sum_range_succ]

def price (w i : ℕ) := w / 10^i % 10

def dot (b w a : ℕ) := addTo (fun i => price w i * digit i a) b

/-- An upper code t > 0 means c(a) < t. Zero means no restriction.
An unknown with a positive deficit is rejected by the cutoff test. -/
def charge (b w q : ℕ) (u : ℕ → ℕ) (a : ℕ) :=
  let d := dot b w a
  if q ≤ d then 0 else if u a = 0 then 1000 else (q-d)*(u a-1)

def goodWeight (n b w q : ℕ) (u : ℕ → ℕ) : Bool :=
  let s := addTo (price w) b
  let e := addTo (charge b w q u) (2^b)
  decide (e < 1000) && decide (5*s ≤ q*n) &&
    decide (5*e + 100*(5*s) < 100*(q*n) + 2*q)

def check (n b m : ℕ) : Tree → (ℕ → ℕ) → (ℕ → ℕ) → Bool
  | .S a t high low, l, u =>
    check n b m high (fun i => if i = a then t else l i) u &&
    check n b m low l (fun i => if i = a then t else u i)
  | .D row, l, _ =>
    decide (row.length = m) &&
    (List.range b).all (fun i => decide ((row.map (digit i)).sum ≤ 2)) &&
    row.all (fun a => decide (row.count a ≤ l a))
  | .W w q, _, u => goodWeight n b w q u

def Lower (c l : ℕ → ℕ) := ∀ a, l a ≤ c a
def Upper (c u : ℕ → ℕ) := ∀ a, u a ≠ 0 → c a < u a

variable {n v k b m : ℕ} {c l u : ℕ → ℕ}

private theorem priced (h : Model v k b m c) (w : ℕ) :
    ∑ a ∈ range (2^b), dot b w a * c a = addTo (price w) b * k := by
  simp only [dot, add_eq, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← h.col i (mem_range.mp hi), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  ring

private theorem costBound (h : Model v k b m c) (hu : Upper c u)
    (w q : ℕ) (small : addTo (charge b w q u) (2^b) < 1000) :
    q*v ≤ addTo (price w) b * k + addTo (charge b w q u) (2^b) := by
  rw [← h.total, mul_sum, ← priced h w, add_eq, ← sum_add_distrib]
  rw [add_eq] at small
  refine sum_le_sum fun a ha => ?_
  have hc : charge b w q u a < 1000 :=
    lt_of_le_of_lt (single_le_sum (f := charge b w q u) (fun _ _ => Nat.zero_le _) ha) small
  unfold charge at hc ⊢
  dsimp only at hc ⊢
  split
  · rename_i hd
    exact le_trans (Nat.mul_le_mul_right _ hd) (Nat.le_add_right _ _)
  · rename_i hd
    split
    · rename_i h0
      simp [hd, h0] at hc
    · rename_i hn
      have hh := hu a hn
      have hm := Nat.mul_le_mul_left (q - dot b w a) (show c a ≤ u a - 1 by omega)
      rw [Nat.sub_mul] at hm
      omega

theorem weight_false (h : Model v k b m c) (hk : 100 ≤ k) (hv : n*k+2 ≤ 5*v)
    (hu : Upper c u) (w q : ℕ) (hg : goodWeight n b w q u = true) : False := by
  simp only [goodWeight, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨small, hs⟩, ht⟩ := hg
  have hc := costBound h hu w q small
  have ha := Nat.mul_le_mul_right (k-100) hs
  rw [Nat.mul_sub, Nat.mul_sub] at ha
  have hl := Nat.mul_le_mul_left q hv
  have h1 := Nat.mul_le_mul_left (5 * addTo (price w) b) hk
  have h2 := Nat.mul_le_mul_left (q*n) hk
  have h3 : 5 * addTo (price w) b * k + q*n*100 ≤ q*n*k + 5 * addTo (price w) b * 100 := by
    omega
  linarith only [h3, ht, hl, hc]

/-- A successful Boolean check refutes the entire multiplicity problem. -/
theorem sound (h : Model v k b m c) (hk : 100 ≤ k) (hv : n*k+2 ≤ 5*v)
    (t : Tree) (hl : Lower c l) (hu : Upper c u) (ok : check n b m t l u = true) :
    False := by
  induction t generalizing l u with
  | S a t high low ih il =>
    rw [check, Bool.and_eq_true] at ok
    by_cases hct : t ≤ c a
    · refine ih ?_ hu ok.1
      intro i
      dsimp only
      split
      · subst i; exact hct
      · exact hl i
    · refine il hl ?_ ok.2
      intro i
      dsimp only
      split
      · subst i; exact fun _ => Nat.lt_of_not_ge hct
      · exact hu i
  | D row =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at ok
    exact h.avoid row ok.1.1 ok.1.2 (fun a ha => le_trans (ok.2 a ha) (hl a))
  | W w q => exact weight_false h hk hv hu w q (by rw [check] at ok; exact ok)

def initial (b a : ℕ) : ℕ :=
  if a = 0 then 1 else if (List.range b).any (fun i => decide (a = 2^i)) then 2 else 0

theorem init_ok (h : Model v k b m c) : Upper c (initial b) := by
  intro a
  simp only [initial]
  split
  · subst a; simp [h.zero]
  · split
    · rename_i hx
      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact fun _ => Nat.lt_succ_of_le (h.single i hi)
    · simp

end Lotto.Search
