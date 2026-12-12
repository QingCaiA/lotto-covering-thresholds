import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

namespace Lotto
open Finset

def bound (k r b : ℕ) : ℕ :=
  if b < r then b*(k-2)+2*r-1
  else if b = r then (r-1)*k+1
  else if b = r+1 then (r-2)*k+(3*k+1)/2
  else if b = r+2 then (r-2)*k+(5*k+1)/3
  else (r-2)*k+(9*k+1)/5

def Feasible (v k b m : ℕ) : Prop :=
  ∃ B : Fin b → Finset ℕ, (∀ i, (B i).card ≤ k) ∧
    ∀ D : Finset ℕ, D ⊆ Finset.range v → D.card = m → ∃ i, 3 ≤ (D ∩ B i).card

def support {b : ℕ} (B : Fin b → Finset ℕ) (x : ℕ) : Finset (Fin b) :=
  Finset.univ.filter fun i => x ∈ B i

@[simp] theorem mem_support {b x : ℕ} {B : Fin b → Finset ℕ} {i : Fin b} :
    i ∈ support B x ↔ x ∈ B i := by simp [support]

structure Normal (v k b m : ℕ) (B : Fin b → Finset ℕ) : Prop where
  sub : ∀ i, B i ⊆ range v
  size : ∀ i, (B i).card = k
  used : ∀ x ∈ range v, ∃ i, x ∈ B i
  cover : ∀ D : Finset ℕ, D ⊆ range v → D.card = m → ∃ i, 3 ≤ (D ∩ B i).card

def UniquePrivate (v b : ℕ) (B : Fin b → Finset ℕ) : Prop :=
  ∀ i : Fin b, ((range v).filter fun x => support B x = {i}).card ≤ 1

end Lotto
