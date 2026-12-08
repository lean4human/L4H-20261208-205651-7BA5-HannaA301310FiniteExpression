import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Field

open scoped BigOperators

/-- The jth forward difference at zero of k ↦ choose (k²) n, as a finite sum. -/
def HannaA301310Finite.difference (n j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (j + 1),
    (-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) * (Nat.choose (i ^ 2) n : ℤ)

/-- An explicit finite expression for the nth coefficient, including n = 0. -/
def HannaA301310Finite.coefficient (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (2 * n + 1), (2 : ℤ) ^ j * HannaA301310Finite.difference n j

/-- OEIS A301310, COMMENTS line 1 and FORMULA line 3. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, HasSum
    (fun k : ℕ => (2 : ℝ) ^ k * (Nat.choose (k ^ 2) n : ℝ) / (3 : ℝ) ^ (k + 1))
    (HannaA301310Finite.coefficient n : ℝ)
