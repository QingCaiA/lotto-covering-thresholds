import Lotto.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union

namespace Lotto
open Finset

def digit (i a : ℕ) : ℕ := a / 2^i % 2

/-- Counts of points of each membership type, encoded by a binary numeral. -/
structure Model (v k b m : ℕ) (c : ℕ → ℕ) : Prop where
  total : ∑ a ∈ range (2^b), c a = v
  col : ∀ i < b, ∑ a ∈ range (2^b), c a * digit i a = k
  zero : c 0 = 0
  single : ∀ i < b, c (2^i) ≤ 1
  avoid : ∀ L : List ℕ, L.length = m → (∀ i < b, (L.map (digit i)).sum ≤ 2) →
    (∀ a ∈ L, L.count a ≤ c a) → False

end Lotto
