import Lotto.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Greedy obstructions for small block budgets

Starting from all private points, grow a draw while meeting each block at
most twice. At each step target a previously untouched block if possible.
Incidence counting bounds the number of saturated blocks. This gives a
uniform proof of both exceptional cases of the reduction argument.
-/

namespace Lotto
namespace Greedy

open Finset

variable {v k b m : ℕ} {B : Fin b → Finset ℕ} {D : Finset ℕ}

def priv (v : ℕ) (B : Fin b → Finset ℕ) : Finset ℕ :=
  (range v).filter fun x => (support B x).card = 1

def hit (B : Fin b → Finset ℕ) (D : Finset ℕ) (j : ℕ) : Finset (Fin b) :=
  univ.filter fun i => j ≤ (D ∩ B i).card

@[simp] theorem mem_hit {i : Fin b} {j : ℕ} :
    i ∈ hit B D j ↔ j ≤ (D ∩ B i).card := by simp [hit]

private theorem count_hits (B : Fin b → Finset ℕ) (D : Finset ℕ) :
    ∑ i, (D ∩ B i).card = ∑ x ∈ D, (support B x).card := by
  simp_rw [support, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter, filter_mem_eq_inter]

private theorem count_all (h : Normal v k b m B) :
    ∑ x ∈ range v, (support B x).card = b*k := by
  rw [← count_hits]
  have he : ∀ i, (range v ∩ B i).card = k := fun i => by
    rw [inter_eq_right.mpr (h.sub i), h.size]
  simp [he]

/-- A partial draw may count each block at most twice. -/
def Thin (B : Fin b → Finset ℕ) (D : Finset ℕ) : Prop :=
  ∀ i, (D ∩ B i).card ≤ 2

/-- The number of touched labels plus the number saturated is at most
the total number of incidences on the draw. -/
private theorem count_partial (B : Fin b → Finset ℕ) (D : Finset ℕ) :
    (hit B D 1).card + (hit B D 2).card ≤ ∑ x ∈ D, (support B x).card := by
  rw [← count_hits]
  unfold hit
  rw [card_filter, card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split_ifs <;> omega

private theorem count_exterior (h : Normal v k b m B)
    (hD : D ⊆ range v) (hp : priv v B ⊆ D) :
    (hit B D 1).card + (hit B D 2).card + 2*(v-D.card) ≤ b*k := by
  have hout : ∑ _ ∈ range v \ D, 2 ≤ ∑ x ∈ range v \ D, (support B x).card := by
    apply sum_le_sum
    intro x hx
    obtain ⟨hxv, hxn⟩ := mem_sdiff.mp hx
    obtain ⟨i, hi⟩ := h.used x hxv
    have hp1 : 0 < (support B x).card := card_pos.mpr ⟨i, mem_support.mpr hi⟩
    have hp2 : (support B x).card ≠ 1 := fun he => hxn (hp (mem_filter.mpr ⟨hxv, he⟩))
    omega
  simp [card_sdiff hD] at hout
  rw [← count_all h, ← sum_sdiff hD, Nat.add_comm, Nat.mul_comm 2]
  exact Nat.add_le_add hout (count_partial B D)

private theorem private_start (hu : UniquePrivate v b B) :
    Thin B (priv v B) ∧ (priv v B).card = (hit B (priv v B) 1).card := by
  have h1 : ∀ i, (priv v B ∩ B i).card ≤ 1 := by
    intro i
    apply le_trans _ (hu i)
    apply card_le_card
    intro x hx
    obtain ⟨hxp, hxi⟩ := mem_inter.mp hx
    obtain ⟨hxv, hxe⟩ := mem_filter.mp hxp
    obtain ⟨j, hj⟩ := card_eq_one.mp hxe
    have hi : i ∈ support B x := mem_support.mpr hxi
    rw [hj, mem_singleton] at hi
    exact mem_filter.mpr ⟨hxv, hi.symm ▸ hj⟩
  refine ⟨fun i => (h1 i).trans (by decide), ?_⟩
  have hs : ∑ x ∈ priv v B, (support B x).card = (priv v B).card := by
    calc
      _ = ∑ _ ∈ priv v B, 1 := sum_congr rfl (fun _ hx => (mem_filter.mp hx).2)
      _ = _ := by simp
  rw [← hs, ← count_hits]
  unfold hit
  rw [card_filter]
  apply sum_congr rfl
  intro i _
  have hi := h1 i
  split_ifs <;> omega


/-- Outsiders forbidden by a block already contributing two points. -/
def forbidden (B : Fin b → Finset ℕ) (D : Finset ℕ) : Finset ℕ :=
  (hit B D 2).biUnion fun i => B i \ D

private theorem count_forbidden (h : Normal v k b m B) (D : Finset ℕ) :
    (forbidden B D).card ≤ (hit B D 2).card * (k-2) := by
  calc
    _ ≤ ∑ i ∈ hit B D 2, (B i \ D).card := card_biUnion_le
    _ ≤ ∑ _ ∈ hit B D 2, (k - 2) := by
      apply sum_le_sum
      intro i hi
      have h2 := mem_hit.mp hi
      have he := card_inter_add_card_sdiff (B i) D
      rw [h.size, inter_comm] at he
      omega
    _ = _ := by simp

private theorem add_thin {x : ℕ} (ht : Thin B D) (hxD : x ∉ D)
    (hx : x ∉ forbidden B D) : Thin B (insert x D) := by
  intro i
  by_cases hi : x ∈ B i
  · have h1 : ¬ 2 ≤ (D ∩ B i).card := fun h2 =>
      hx (mem_biUnion.mpr ⟨i, mem_hit.mpr h2, mem_sdiff.mpr ⟨hi, hxD⟩⟩)
    rw [insert_inter_of_mem hi, card_insert_of_not_mem (fun h => hxD (mem_inter.mp h).1)]
    omega
  · have hsub : insert x D ∩ B i ⊆ D ∩ B i := by
      intro y hy
      obtain ⟨hy, hyi⟩ := mem_inter.mp hy
      rcases mem_insert.mp hy with rfl | hyD
      · exact (hi hyi).elim
      · exact mem_inter.mpr ⟨hyD, hyi⟩
    exact (card_le_card hsub).trans (ht i)

private theorem hit_mono (B : Fin b → Finset ℕ) (D : Finset ℕ) (x : ℕ) :
    hit B D 1 ⊆ hit B (insert x D) 1 := by
  intro i hi
  refine mem_hit.mpr ((mem_hit.mp hi).trans (card_le_card ?_))
  intro y hy
  obtain ⟨hyD, hyi⟩ := mem_inter.mp hy
  exact mem_inter.mpr ⟨mem_insert_of_mem hyD, hyi⟩

/-- Sufficient numerical conditions for the greedy strategy. -/
structure Budget (v k b m : ℕ) : Prop where
  many : b ≤ m
  first : b*k + b ≤ 2*v + 2
  last : b*k + 2*m ≤ 2*v + b + 4
  room : 2*k + m ≤ v + 4
  size : 3 ≤ k

/-- The draw includes all private points, remains thin and meets as many
labels as its size, unless it already meets every label. -/
structure Good (v : ℕ) (B : Fin b → Finset ℕ) (D : Finset ℕ) : Prop where
  sub : D ⊆ range v
  allPriv : priv v B ⊆ D
  thin : Thin B D
  many : min b D.card ≤ (hit B D 1).card

private theorem step (h : Normal v k b m B) (hnum : Budget v k b m)
    (g : Good v B D) (hlt : D.card < m) :
    ∃ x, x ∉ D ∧ Good v B (insert x D) := by
  have hc := count_exterior h g.sub g.allPriv
  have hf := count_forbidden h D
  have h1 := g.many
  have hs := hnum.size
  by_cases hall : hit B D 1 = univ
  · -- All labels touched: at most two are saturated.
    have he : (hit B D 1).card = b := by simp [hall]
    have ht := hnum.last
    have h2 : (hit B D 2).card ≤ 2 := by omega
    have hh := hf.trans (Nat.mul_le_mul_right _ h2)
    have hroom := hnum.room
    have hsmall : (forbidden B D).card < (range v \ D).card := by
      rw [card_sdiff g.sub, card_range]
      omega
    obtain ⟨x, hx, hxF⟩ := exists_mem_not_mem_of_card_lt_card hsmall
    obtain ⟨hxv, hxD⟩ := mem_sdiff.mp hx
    refine ⟨x, hxD, insert_subset hxv g.sub, g.allPriv.trans (subset_insert _ _),
      add_thin g.thin hxD hxF, ?_⟩
    have hmono := card_le_card (hit_mono B D x)
    omega
  · -- There is an untouched label: choose there while avoiding the
    -- at most one saturated label.
    have hsmall : (hit B D 1).card < b := by
      have hlt' := card_lt_card (show hit B D 1 ⊂ univ from
        ⟨subset_univ _, fun hx => hall (Subset.antisymm (subset_univ _) hx)⟩)
      simpa using hlt'
    have ht := hnum.first
    have h2 : (hit B D 2).card ≤ 1 := by omega
    have hh := hf.trans (Nat.mul_le_mul_right _ h2)
    obtain ⟨i, _, hi⟩ := exists_mem_not_mem_of_card_lt_card
      (show (hit B D 1).card < (univ : Finset (Fin b)).card by simpa using hsmall)
    obtain ⟨x, hxi, hxF⟩ := exists_mem_not_mem_of_card_lt_card
      (show (forbidden B D).card < (B i).card by rw [h.size]; omega)
    have hxD : x ∉ D := fun hx =>
      hi (mem_hit.mpr (card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, hxi⟩⟩))
    refine ⟨x, hxD, insert_subset (h.sub i hxi) g.sub, g.allPriv.trans (subset_insert _ _),
      add_thin g.thin hxD hxF, ?_⟩
    have hi' : i ∈ hit B (insert x D) 1 :=
      mem_hit.mpr (card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_insert_self _ _, hxi⟩⟩)
    have hmono : (hit B D 1).card < (hit B (insert x D) 1).card :=
      card_lt_card ⟨hit_mono B D x, fun hsub => hi (hsub hi')⟩
    rw [card_insert_of_not_mem hxD]
    omega

/-- Uniform contradiction for normalized designs having at most one
private point in each block and satisfying the two counting bounds. -/
theorem obstruction (h : Normal v k b m B) (hu : UniquePrivate v b B)
    (hnum : Budget v k b m) : False := by
  obtain ⟨hthin, hcard⟩ := private_start hu
  have hp : (priv v B).card ≤ m := by
    rw [hcard]
    have hb : (hit B (priv v B) 1).card ≤ b := by
      simpa using card_le_univ (hit B (priv v B) 1)
    exact hb.trans hnum.many
  have grow : ∀ j : ℕ, (priv v B).card ≤ j → j ≤ m →
      ∃ D : Finset ℕ, D.card = j ∧ Good v B D := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      exact ⟨priv v B, rfl, filter_subset _ _, Subset.rfl, hthin,
        (min_le_right _ _).trans hcard.le⟩
    | succ j hj ih =>
      intro hjm
      obtain ⟨D, he, hg⟩ := ih (by omega)
      obtain ⟨x, hx, hg'⟩ := step h hnum hg (by omega)
      exact ⟨insert x D, by rw [card_insert_of_not_mem hx, he], hg'⟩
  obtain ⟨D, hd, hg⟩ := grow m hp le_rfl
  obtain ⟨i, hi⟩ := h.cover D hg.sub hd
  have ht := hg.thin i
  omega

end Greedy

theorem fiveSix (k : ℕ) (hk : 3 ≤ k) :
    ∀ B, Normal (bound k 3 5 + 1) k 5 6 B →
      UniquePrivate (bound k 3 5 + 1) 5 B → False := by
  intro B h hu
  apply Greedy.obstruction h hu
  constructor <;> norm_num [bound] <;> omega

theorem sixEight :
    ∀ B, Normal (bound 3 4 6 + 1) 3 6 8 B →
      UniquePrivate (bound 3 4 6 + 1) 6 B → False := by
  intro B h hu
  apply Greedy.obstruction h hu
  constructor <;> decide

end Lotto
