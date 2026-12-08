import Target
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.HilbertPoly

open Finset Polynomial
open scoped BigOperators

-- The Newton expansion and geometric averaging route is adapted from
-- D5/S3/ArithSums/HannaA301310Divisibility.lean at TrureTuring revision
-- 0f32282effa807a75103fd2a4049cebab2bf2f71, specifically the private
-- newton, hasSum_choose, series_value, falling_eval and falling_degree.

private theorem square_choose_eval (n k : ℕ) :
    ((preHilbertPoly ℝ n n).comp (X ^ 2)).eval (k : ℝ) =
      (Nat.choose (k ^ 2) n : ℝ) := by
  rw [eval_comp, eval_pow, eval_X, ← Nat.cast_pow]
  simpa only [Nat.add_sub_cancel] using
    preHilbertPoly_eq_choose_add_sub ℝ n (k := n) (n := k ^ 2) (by omega)

private theorem square_choose_degree (n : ℕ) :
    ((preHilbertPoly ℝ n n).comp (X ^ 2)).natDegree ≤ 2 * n := by
  rw [natDegree_comp, natDegree_preHilbertPoly, natDegree_pow, natDegree_X]
  omega

private theorem finite_difference_eq (n j : ℕ) :
    (HannaA301310Finite.difference n j : ℝ) =
      (fwdDiff (1 : ℝ))^[j] ((preHilbertPoly ℝ n n).comp (X ^ 2)).eval 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [HannaA301310Finite.difference, Int.cast_sum, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, square_choose_eval]

private theorem square_choose_newton (n k : ℕ) :
    (Nat.choose (k ^ 2) n : ℝ) =
      ∑ j ∈ range (2 * n + 1),
        (k.choose j : ℝ) * (HannaA301310Finite.difference n j : ℝ) := by
  let P := (preHilbertPoly ℝ n n).comp (X ^ 2)
  have hn := shift_eq_sum_fwdDiff_iter (1 : ℝ) P.eval k 0
  simp only [zero_add, nsmul_eq_mul, mul_one] at hn
  change P.eval (k : ℝ) = _ at hn
  rw [← square_choose_eval, ← show P = (preHilbertPoly ℝ n n).comp (X ^ 2) from rfl]
  rw [hn]
  simp_rw [finite_difference_eq]
  by_cases hk : k ≤ 2 * n
  · apply sum_subset (range_mono (Nat.add_le_add_right hk 1))
    intro j hj hjk
    have hkj : k < j := by simp only [mem_range] at hj hjk; omega
    rw [Nat.choose_eq_zero_of_lt hkj, Nat.cast_zero, zero_mul]
  · symm
    apply sum_subset (range_mono (by omega : 2 * n + 1 ≤ k + 1))
    intro j hj hjd
    have hdj : P.natDegree < j := by
      have hd := square_choose_degree n
      change P.natDegree ≤ 2 * n at hd
      simp only [mem_range] at hj hjd
      omega
    have hz := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdj) 0
    change (fwdDiff (1 : ℝ))^[j] P.eval 0 = 0 at hz
    rw [hz, mul_zero]

private theorem weighted_choose_hasSum (j : ℕ) :
    HasSum (fun k : ℕ => (2 : ℝ) ^ k * (k.choose j : ℝ) / (3 : ℝ) ^ (k + 1))
      ((2 : ℝ) ^ j) := by
  have hr : ‖(2 / 3 : ℝ)‖ < 1 := by norm_num
  have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hs : HasSum (fun k : ℕ => (k.choose j : ℝ) * (2 / 3 : ℝ) ^ k)
      ((2 / 3 : ℝ) ^ j / (1 - 2 / 3) ^ (j + 1)) := by
    convert (hasSum_descFactorial_mul_geometric_of_norm_lt_one j hr).div_const
      (j.factorial : ℝ) using 1
    · ext k
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      field_simp
    · field_simp
  convert hs.div_const (3 : ℝ) using 1
  · ext k
    rw [div_pow, pow_succ]
    ring
  · rw [show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num, div_pow, div_pow,
      one_pow, pow_succ]
    field_simp

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  have hs := hasSum_sum (s := range (2 * n + 1)) (fun j _ =>
    (weighted_choose_hasSum j).mul_left (HannaA301310Finite.difference n j : ℝ))
  convert hs using 1
  · ext k
    rw [square_choose_newton]
    simp only [mul_sum, sum_div]
    apply sum_congr rfl
    intro j hj
    ring
  · simp only [HannaA301310Finite.coefficient, Int.cast_sum, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat]
    apply sum_congr rfl
    intro j hj
    ring
