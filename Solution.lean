module

public import Erdos3Er80

@[expose] public section

namespace Erdos3

theorem erdos_3.variants.uniform_tail_iff (k : ℕ) (hk : 3 ≤ k) :
    (∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) → ∃ S ⊆ A, S.IsAPOfLength k) ↔
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ A : Set ℕ, A.IsAPOfLengthFree k → (∀ a ∈ A, N ≤ a) →
        (Summable fun a : A ↦ 1 / (a : ℝ)) ∧ ∑' a : A, 1 / (a : ℝ) < ε :=
  ErdosLean.Erdos169Er80.erdos_3.variants.uniform_tail_iff k hk

theorem erdos_3.variants.uniform_tail_three
    (h : ∃ β > (0 : ℝ), ∃ c > (0 : ℝ), Asymptotics.IsBigO Filter.atTop (fun N ↦ (Erdos3.r 3 N : ℝ)) fun N : ℕ ↦ (N : ℝ) * Real.exp (-c * Real.log N ^ β)) :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ A : Set ℕ, A.IsAPOfLengthFree 3 → (∀ a ∈ A, N ≤ a) →
      (Summable fun a : A ↦ 1 / (a : ℝ)) ∧ ∑' a : A, 1 / (a : ℝ) < ε :=
  ErdosLean.Erdos169Er80.erdos_3.variants.uniform_tail_three h

theorem erdos_3.variants.uniform_tail
    (h : ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k) :
    ∀ k : ℕ, 3 ≤ k → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ A : Set ℕ, A.IsAPOfLengthFree k →
      (∀ a ∈ A, N ≤ a) → (Summable fun a : A ↦ 1 / (a : ℝ)) ∧ ∑' a : A, 1 / (a : ℝ) < ε :=
  ErdosLean.Erdos169Er80.erdos_3.variants.uniform_tail h

end Erdos3
