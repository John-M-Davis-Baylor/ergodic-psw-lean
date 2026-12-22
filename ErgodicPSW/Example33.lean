/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Irregular

/-!
# Example 3.3: the two regions as single regions

`T5_region` and `T6_region` write `S(T₅)` and `S(T₆)` as intersections of two regions. In both cases
the region for `m₂ = 2` lies inside the region for `m₁ = 1`, so it is equal to `S(T)`.

## Main statements

* `region_two_mono`: raising the weight of the graininess `1` relative to `2` enlarges the region.
* `example_3_3_T5`, `example_3_3_T6`: `S(T₅)` and `S(T₆)` are the regions for `P(m₂)`.
-/

open Set

namespace ErgodicPSW

open TimeScale PSW

/-- `|1 + 2λ| < 1` implies `|1 + λ| < 1`. -/
theorem norm_one_add_lt {l : ℂ} (h : ‖1 + 2 * l‖ < 1) : ‖1 + l‖ < 1 := by
  have h1 : (2 : ℂ) * (1 + l) = 1 + (1 + 2 * l) := by ring
  have h2 : 2 * ‖1 + l‖ ≤ 1 + ‖1 + 2 * l‖ := by
    calc 2 * ‖1 + l‖ = ‖(2 : ℂ) * (1 + l)‖ := by rw [norm_mul]; simp
      _ ≤ _ := by rw [h1]; exact (norm_add_le _ _).trans (by simp)
  linarith

/-- If the weight of `1` relative to that of `2` is increased, the region grows. -/
theorem region_two_mono {v w : Fin 2 → ℝ} (hv : ∀ k, 0 < v k) (hw : ∀ k, 0 < w k)
    (h : w 0 * v 1 ≤ v 0 * w 1) : region twoGrain w ⊆ region twoGrain v := by
  intro l hl
  rw [mem_region_two] at hl ⊢
  have ha := norm_nonneg (1 + l)
  have hb := norm_nonneg (1 + 2 * l)
  have ha1 : ‖1 + l‖ < 1 := by
    by_contra! h1
    have h2 : 1 ≤ ‖1 + 2 * l‖ := le_of_not_gt fun h2 ↦ absurd (norm_one_add_lt h2) (not_lt.2 h1)
    exact absurd hl (not_lt.2 (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow h1 (hw 0).le) (Real.one_le_rpow h2 (hw 1).le)))
  rcases ha.eq_or_lt with h0 | ha
  · rw [← h0, Real.zero_rpow (hv 0).ne']; simp
  rcases hb.eq_or_lt with h0 | hb
  · rw [← h0, Real.zero_rpow (hv 1).ne']; simp
  have hlog : ∀ u : Fin 2 → ℝ, ‖1 + l‖ ^ u 0 * ‖1 + 2 * l‖ ^ u 1 < 1 ↔
      Real.log ‖1 + l‖ * u 0 + Real.log ‖1 + 2 * l‖ * u 1 < 0 := fun u ↦ by
    rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_add, Real.exp_lt_one_iff]
  rw [hlog] at hl ⊢
  have h1 := Real.log_neg ha ha1
  have h2 : w 1 * (Real.log ‖1 + l‖ * v 0 + Real.log ‖1 + 2 * l‖ * v 1) ≤
      v 1 * (Real.log ‖1 + l‖ * w 0 + Real.log ‖1 + 2 * l‖ * w 1) := by
    nlinarith
  exact (pos_iff_neg_of_mul_neg (h2.trans_lt (mul_neg_of_pos_of_neg (hv 1) hl))).1 (hw 1)

/-- **Example 3.3 for `T₅`.** The region is `E(2ℤ)`, with the weighting pattern `1 : 10 (π - 1)`. -/
theorem example_3_3_T5 : S T5 = {l | ‖1 + l‖ * ‖1 + 2 * l‖ ^ (10 * (Real.pi - 1)) < 1} := by
  have h := Real.pi_gt_three
  have h1 : (0 : ℝ) < 10 * Real.pi - 9 := by linarith
  rw [T5_region, inter_eq_right.2 (region_two_mono (P5_pos 0) (P5_pos 1) ?_)]
  · have h2 : P5 1 = fun k ↦ (10 * Real.pi - 9)⁻¹ * ![1, 10 * (Real.pi - 1)] k := by
      ext k; fin_cases k <;> simp [P5, div_eq_inv_mul]
    rw [h2, region_smul _ _ (inv_pos.2 h1)]
    ext l
    rw [mem_region_two]; simp
  · simp only [P5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [div_mul_div_comm, div_mul_div_comm, mul_comm Real.pi]
    gcongr
    linarith

/-- **Example 3.3 for `T₆`.** The region is `E(2ℤ)`, with the weighting pattern `1 : π - 1`. -/
theorem example_3_3_T6 : S T6 = {l | ‖1 + l‖ * ‖1 + 2 * l‖ ^ (Real.pi - 1) < 1} := by
  have h := Real.pi_gt_three
  rw [T6_region, inter_eq_left.2 (region_two_mono (P6_pos 1) (P6_pos 0) ?_)]
  · have h2 : P6 0 = fun k ↦ Real.pi⁻¹ * ![1, Real.pi - 1] k := by
      ext k; fin_cases k <;> simp [P6, div_eq_inv_mul]
    rw [h2, region_smul _ _ (inv_pos.2 Real.pi_pos)]
    ext l
    rw [mem_region_two]; simp
  · simp only [P6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [div_mul_div_comm, div_mul_div_comm, mul_comm Real.pi]
    gcongr <;> linarith

end ErgodicPSW
