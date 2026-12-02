module

public import Mathlib

/-!
# Erdős Problem 3 and Erdős's 1980 uniform tail question

In [Er80, p. 92] Erdős asked whether for every `ε > 0` and `k` there is `N` such that every set of
integers `≥ N` with no `k`-term arithmetic progression has reciprocal sum below `ε`. These theorems
show that, for each `k ≥ 3`, this is equivalent to the `k`-term case of Erdős Problem 3, and derive
it for `k = 3` from a Kelley-Meka type bound on `r_3(N)` and for all `k` from Problem 3, each taken
as an explicit hypothesis. The definitions are those of formal-conjectures (arithmetic
progressions, `ErdosProblems/3.lean`) and the statements are those of PR #8269, with the two
assumptions written out as hypotheses.
-/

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

namespace Erdos3

/-- For each `k ≥ 3`: the `k`-term case of Problem 3 iff the uniform tail property. -/
theorem erdos_3.variants.uniform_tail_iff (k : ℕ) (hk : 3 ≤ k) :
    (∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) → ∃ S ⊆ A, S.IsAPOfLength k) ↔
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ A : Set ℕ, A.IsAPOfLengthFree k → (∀ a ∈ A, N ≤ a) →
        (Summable fun a : A ↦ 1 / (a : ℝ)) ∧ ∑' a : A, 1 / (a : ℝ) < ε := by
  sorry

/-- The uniform tail property for `k = 3`, assuming a Kelley-Meka type bound. -/
theorem erdos_3.variants.uniform_tail_three
    (h : ∃ β > (0 : ℝ), ∃ c > (0 : ℝ), Asymptotics.IsBigO Filter.atTop (fun N ↦ (Erdos3.r 3 N : ℝ)) fun N : ℕ ↦ (N : ℝ) * Real.exp (-c * Real.log N ^ β)) :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ A : Set ℕ, A.IsAPOfLengthFree 3 → (∀ a ∈ A, N ≤ a) →
      (Summable fun a : A ↦ 1 / (a : ℝ)) ∧ ∑' a : A, 1 / (a : ℝ) < ε := by
  sorry

/-- The uniform tail property for every `k ≥ 3`, assuming Erdős Problem 3. -/
theorem erdos_3.variants.uniform_tail
    (h : ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k) :
    ∀ k : ℕ, 3 ≤ k → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ A : Set ℕ, A.IsAPOfLengthFree k →
      (∀ a ∈ A, N ≤ a) → (Summable fun a : A ↦ 1 / (a : ℝ)) ∧ ∑' a : A, 1 / (a : ℝ) < ε := by
  sorry

end Erdos3
