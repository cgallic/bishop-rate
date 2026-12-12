module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Classical Real Filter Topology
noncomputable section
namespace BishopRate

/-- A fixed square with zero-based coordinates. -/
abbrev Cell (n : ℕ) := Fin n × Fin n

/-- No two distinct bishops lie on a common difference or sum diagonal.
The constant shift in the sum coordinate centers it at the middle diagonal. -/
def legal {n : ℕ} (U : Set (Cell n)) :=
  ∀ p ∈ U, ∀ q ∈ U, p = q ∨
    ((p.1.val : ℤ) - p.2.val ≠ (q.1.val : ℤ) - q.2.val ∧
     (p.1.val : ℤ) + p.2.val + 1 - n ≠ (q.1.val : ℤ) + q.2.val + 1 - n)

/-- Count all legal subsets or only those maximal under inclusion.
The empty placement is legal. Symmetries are not factored out. -/
def placements (n : ℕ) (maximal : Bool) :=
  Fintype.card {U : Set (Cell n) // legal U ∧
    (maximal = true → ∀ V, U ⊆ V → legal V → V ⊆ U)}

/-- Negative natural logarithm of the maximal fraction. -/
def gap (n : ℕ) := log ((placements n false : ℝ) / placements n true)

/-- The scale K satisfies K log K = n, K > 1 for every n at least 3.
The error is bounded by 192 log n from n = 5. The normalized gap tends to four. -/
theorem maximalBishops :
    ∃ K : ℕ → ℝ, (∀ n : ℕ, 3 ≤ n → 1 < K n ∧ K n * log (K n) = n) ∧
      (∀ n : ℕ, 5 ≤ n → |gap n - 4 * √(K n)| ≤ 192 * log n) ∧
      Tendsto (fun n => gap n / √(K n)) atTop (𝓝 4) := by
  sorry
end BishopRate
end
