module

public import Mathlib

@[expose] public section

section AP

variable {α : Type*} [AddCommMonoid α]

/-- `s = {a, a + d, …, a + (l - 1)d}` (or the infinite progression when `l = ⊤`). -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- `s` is an arithmetic progression of length `l`. -/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/-- `s` contains no non-trivial arithmetic progression of length `l`. -/
def Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1

end AP

/-- The largest size of a subset of `{1, …, N}` with no non-trivial `k`-term progression. -/
noncomputable def Set.IsAPOfLengthFree.maxCard (k : ℕ) (N : ℕ) : ℕ :=
  sSup {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}

namespace Erdos3

/-- `r k N`, the largest size of a `k`-AP-free subset of `{1, …, N}`. -/
noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

end Erdos3
