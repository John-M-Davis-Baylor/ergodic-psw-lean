/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# The Poisson limit of Example 3.2

The second line of Example 3.2 contains the sum `∑_{i ≤ n} nⁱ / i!`. It is `eⁿ` times the
probability that a Poisson variable with mean `n` is at most `n`. By the central limit theorem for
Poisson variables this probability tends to `1/2`.

## Main statements

* `tendsto_poisson_half`: `e⁻ⁿ ∑_{i ≤ n} nⁱ / i! → 1/2`.
* `tendsto_example_3_2_line`: `1 + eⁿ / (∑_{i ≤ n} nⁱ / i! + 1) → 3`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped Nat NNReal

namespace ErgodicPSW

/-- The law of `(X - n) / √n` for a Poisson variable `X` with mean `n`. -/
noncomputable def scaledPoisson (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(poissonMeasure n).map fun k : ℕ ↦ (√(n : ℝ))⁻¹ * ((k : ℝ) - n),
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance⟩

theorem charFun_scaledPoisson (n : ℕ) (t : ℝ) :
    charFun (scaledPoisson n : Measure ℝ) t =
      cexp (n * (cexp ((√(n : ℝ))⁻¹ * t * I) - 1 - (√(n : ℝ))⁻¹ * t * I)) := by
  have h1 := charFun_map_cast_poissonMeasure n ((√(n : ℝ))⁻¹ * t)
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)] at h1
  change charFun ((poissonMeasure n).map fun k : ℕ ↦ (√(n : ℝ))⁻¹ * ((k : ℝ) - n)) t = _
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have h2 : ∀ k : ℕ, cexp ((inner ℝ ((√(n : ℝ))⁻¹ * ((k : ℝ) - n)) t : ℝ) * I) =
      cexp (-(n * ((√(n : ℝ))⁻¹ * t * I))) *
        cexp ((inner ℝ (k : ℝ) ((√(n : ℝ))⁻¹ * t) : ℝ) * I) := by
    intro k
    rw [← Complex.exp_add]
    congr 1
    simp only [Real.inner_apply]
    push_cast; ring
  simp_rw [h2, integral_const_mul, h1]
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

theorem tendsto_scaledPoisson_exponent (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) * (cexp ((√(n : ℝ))⁻¹ * t * I) - 1 - (√(n : ℝ))⁻¹ * t * I)) atTop
      (𝓝 (-t ^ 2 / 2)) := by
  have h0 : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹ * |t|) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).mul_const |t|
    simpa using this
  have h1 : Tendsto (fun n : ℕ ↦ t ^ 2 * ((√(n : ℝ))⁻¹ * |t|)) atTop (𝓝 0) := by
    simpa using h0.const_mul (t ^ 2)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) ?_ h1)
  filter_upwards [h0.eventually_le_const one_pos, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  set u : ℝ := (√(n : ℝ))⁻¹ * t
  have hu : (n : ℝ) * u ^ 2 = t ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hn'.le]; field_simp
  have hw : ‖(u * I : ℂ)‖ = (√(n : ℝ))⁻¹ * |t| := by
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity)]
  have h2 := Complex.exp_bound (x := (u * I : ℂ)) (hw.trans_le hn) (n := 3) (by norm_num)
  have h3 : (n : ℂ) * (cexp ((√(n : ℝ))⁻¹ * t * I) - 1 - (√(n : ℝ))⁻¹ * t * I) - -t ^ 2 / 2 =
      n * (cexp (u * I) - ∑ m ∈ Finset.range 3, (u * I : ℂ) ^ m / m !) := by
    have h4 : (n : ℂ) * (u : ℂ) ^ 2 = (t : ℂ) ^ 2 := by exact_mod_cast hu
    have h5 : (((√(n : ℝ))⁻¹ : ℝ) : ℂ) * t = u := by simp [u]
    rw [h5, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, ← h4]
    simp only [mul_pow, I_sq, Nat.factorial]
    push_cast; ring
  rw [h3, norm_mul, Complex.norm_natCast]
  calc (n : ℝ) * ‖cexp (u * I) - ∑ m ∈ Finset.range 3, (u * I : ℂ) ^ m / (m ! : ℂ)‖
      ≤ n * (‖(u * I : ℂ)‖ ^ 3 * 1) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) hn'.le
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        norm_num [Nat.factorial]
    _ = t ^ 2 * ((√(n : ℝ))⁻¹ * |t|) := by
        rw [← hw, mul_one, pow_succ, ← mul_assoc, ← hu]
        congr 2
        rw [hw, ← sq_abs u, abs_mul, abs_of_nonneg (a := (√(n : ℝ))⁻¹) (by positivity)]

/-- The central limit theorem for Poisson variables. -/
theorem tendsto_scaledPoisson : Tendsto scaledPoisson atTop
    (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
  have h : charFun (gaussianReal 0 1) t = cexp (-t ^ 2 / 2) := by
    rw [charFun_gaussianReal]; congr 1; push_cast; ring
  change Tendsto _ _ (𝓝 (charFun (gaussianReal 0 1) t))
  rw [h]
  simp_rw [charFun_scaledPoisson]
  exact (Complex.continuous_exp.tendsto _).comp (tendsto_scaledPoisson_exponent t)

theorem gaussianReal_Iic_zero : (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h1 : (gaussianReal 0 1).real (Set.Ici 0) = (gaussianReal 0 1).real (Set.Iic 0) := by
    have := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at this
    conv_rhs => rw [← this]
    rw [measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 2
    ext x; simp
  have h2 : (gaussianReal 0 1).real (Set.Iic 0) + (gaussianReal 0 1).real (Set.Ioi 0) = 1 := by
    rw [← Set.compl_Iic]
    exact probReal_add_probReal_compl measurableSet_Iic
  have h3 : (gaussianReal 0 1).real (Set.Ici 0) = (gaussianReal 0 1).real (Set.Ioi 0) := by
    rw [measureReal_def, measureReal_def, measure_congr Ioi_ae_eq_Ici]
  linarith

theorem scaledPoisson_Iic {n : ℕ} (hn : 0 < n) :
    (scaledPoisson n : Measure ℝ).real (Set.Iic 0) =
      Real.exp (-n) * ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / i ! := by
  change ((poissonMeasure n).map fun k : ℕ ↦ (√(n : ℝ))⁻¹ * ((k : ℝ) - n)).real _ = _
  rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic, ← measureReal_def]
  have h1 : (fun k : ℕ ↦ (√(n : ℝ))⁻¹ * ((k : ℝ) - n)) ⁻¹' Set.Iic 0 =
      (Finset.range (n + 1) : Set ℕ) := by
    ext k
    have : 0 < (√(n : ℝ))⁻¹ := by positivity
    simp only [Set.mem_preimage, Set.mem_Iic, Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
    rw [← mul_zero (√(n : ℝ))⁻¹, mul_le_mul_iff_right₀ this, sub_nonpos, Nat.cast_le]
  rw [h1, ← sum_measureReal_singleton, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [poissonMeasure_real_singleton]
  push_cast; ring

/-- `e⁻ⁿ ∑_{i ≤ n} nⁱ / i! → 1/2`. -/
theorem tendsto_poisson_half : Tendsto
    (fun n : ℕ ↦ Real.exp (-n) * ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / i !) atTop
    (𝓝 (1 / 2)) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    tendsto_scaledPoisson (E := Set.Iic 0) (by
      change (gaussianReal 0 1) (frontier (Set.Iic 0)) = 0
      rw [frontier_Iic]; exact measure_singleton _)
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Set.Iic 0))).comp h1
  change Tendsto _ _ (𝓝 ((gaussianReal 0 1).real (Set.Iic 0))) at h2
  rw [gaussianReal_Iic_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact scaledPoisson_Iic hn

/-- The second line of Example 3.2, corrected: the limit is `3`. -/
theorem tendsto_example_3_2_line : Tendsto
    (fun n : ℕ ↦ 1 + Real.exp n / (∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / i ! + 1)) atTop
    (𝓝 3) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-n)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h2 := ((tendsto_poisson_half.add h1).inv₀ (by norm_num)).const_add 1
  rw [show (1 : ℝ) + (1 / 2 + 0)⁻¹ = 3 by norm_num] at h2
  refine h2.congr fun n ↦ ?_
  have h3 : (0 : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / i ! :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Real.exp_neg, show ∀ a S : ℝ, a⁻¹ * S + a⁻¹ = a⁻¹ * (S + 1) from fun a S ↦ by ring,
    mul_inv, inv_inv, div_eq_mul_inv]

end ErgodicPSW
