/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Example32
import ErgodicPSW.PoissonLimit

/-!
# Example 3.2 for the printed sequence

`ErgodicPSW.Example32` computes the region from the values `1/4, 1, 3, 5` that the terms approach.
Here the terms are those of the paper, with `1` in place of `2` in the second line, and the four
limits are proved.

## Main statement

* `example_3_2_sequence`: for every purely discrete time scale whose graininess is given by the
  formula of Example 3.2 in all rounds `m ≥ 5`, `S(T)` is the intersection of the four regions.
-/

open Set Filter Topology
open scoped Nat

namespace ErgodicPSW

open TimeScale PSW

/-- The formula of Example 3.2 (corrected) for the graininesses `s 1, s 2, …`, in all rounds
`m ≥ 5`. The second and third range are multiplied by `2`, because their ends contain `7/2` and
`15/2`. -/
structure Formula32 (s : ℕ → ℝ) : Prop where
  one : ∀ m ≥ 5, ∀ n, 31 * 4 ^ (m - 2) + 6 * m - 2 ≤ n → n ≤ 2 * 4 ^ m + m →
    s n = 1 + 2⁻¹ ^ n
  three : ∀ m ≥ 5, ∀ n, 2 * 4 ^ m + m + 1 ≤ n → 2 * n ≤ 7 * 4 ^ m + 2 * (3 * m + 1) →
    s n = 1 + Real.exp n / (∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / i ! + 1)
  quarter : ∀ m ≥ 5, ∀ n, 7 * 4 ^ m + 2 * (3 * m + 2) ≤ 2 * n →
    2 * n ≤ 15 * 4 ^ m + 2 * (6 * m + 2) → s n = 1 / 4
  five : ∀ m ≥ 5, ∀ n, 15 * 4 ^ m + 2 * (6 * m + 3) ≤ 2 * n → n ≤ 31 * 4 ^ (m - 1) + 6 * m + 3 →
    s n = 5 + 1 / n !

/-- The four expressions of the formula, by label. -/
noncomputable def term32 (k : Fin 4) (n : ℕ) : ℝ :=
  ![1 / 4, 1 + 2⁻¹ ^ n,
    1 + Real.exp n / (∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / i ! + 1), 5 + 1 / n !] k

theorem tendsto_term32 (k : Fin 4) : Tendsto (term32 k) atTop (𝓝 (val32 k).1) := by
  fin_cases k
  · exact tendsto_const_nhds
  · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
      (by norm_num)).const_add 1
    rwa [add_zero] at this
  · exact tendsto_example_3_2_line
  · have h1 : Tendsto (fun n : ℕ ↦ (n ! : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop
    have := (h1.const_div_atTop 1).const_add 5
    rwa [add_zero] at this

/-- From the first round on, the terms follow the labels of `c32`. -/
theorem Formula32.eq_term {s : ℕ → ℝ} (h : Formula32 s) {i : ℕ} (hi : N32 3 0 ≤ i) :
    s (i + 1) = term32 (c32 i) (i + 1) := by
  obtain ⟨a, h1, h2⟩ := exists_run N32'_strictMono rfl i
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero ?_
    rintro rfl
    exact absurd h2 (not_lt.2 hi)
  change N32 3 b ≤ i at h1
  change i < N32 3 (b + 1) at h2
  obtain ⟨t, r, rfl⟩ := exists_quarter b
  rw [c32_eq t r i h1 h2]
  have hp : (4 : ℕ) ^ (t + 5) = 16 * 4 ^ (t + 3) := by ring
  have hp1 : (4 : ℕ) ^ (t + 3 + 1) = 4 * 4 ^ (t + 3) := by ring
  fin_cases r
  · have h1 : ends32 0 (t + 3) ≤ i := (N32_eq 3 t 0).symm.trans_le h1
    have h2 : i < ends32 1 (t + 3) := h2.trans_eq (N32_eq 3 t 1)
    simp only [ends32, ite_true, one_ne_zero, ite_false] at h1 h2
    exact h.one (t + 5) (by omega) (i + 1) (by rw [show t + 5 - 2 = t + 3 by omega]; omega)
      (by omega)
  · have h1 : ends32 1 (t + 3) ≤ i := (N32_eq 3 t 1).symm.trans_le h1
    have h2 : i < ends32 2 (t + 3) := h2.trans_eq (N32_eq 3 t 2)
    simp [ends32] at h1 h2
    exact h.three (t + 5) (by omega) (i + 1) (by omega) (by omega)
  · have h1 : ends32 2 (t + 3) ≤ i := (N32_eq 3 t 2).symm.trans_le h1
    have h2 : i < ends32 3 (t + 3) := h2.trans_eq (N32_eq 3 t 3)
    simp [ends32] at h1 h2
    exact h.quarter (t + 5) (by omega) (i + 1) (by omega) (by omega)
  · have h1 : ends32 3 (t + 3) ≤ i := (N32_eq 3 t 3).symm.trans_le h1
    have h2 : i < ends32 0 (t + 3 + 1) := h2.trans_eq (N32_succ 3 t)
    simp [ends32] at h1 h2
    exact h.five (t + 5) (by omega) (i + 1) (by omega)
      (by rw [show t + 5 - 1 = t + 3 + 1 by omega]; omega)

theorem val32_star (k : Fin 4) : (val32 k).2 = false := by fin_cases k <;> rfl

/-- The terms given by the formula approach the values `1/4, 1, 3, 5` of their labels. The paper
counts the terms from `1`, `D` counts them from `0`. -/
theorem Formula32.labelling {T : TimeScale} (D : Decomposition T) (hstar : ∀ n, D.star n = false)
    (h : Formula32 fun n ↦ D.s (n - 1)) : Labelling D.g val32 c32 := by
  intro ε hε
  have h1 : ∀ᶠ i : ℕ in atTop, ∀ k, |term32 k (i + 1) - (val32 k).1| < ε :=
    eventually_all.2 fun k ↦ ((tendsto_add_atTop_iff_nat 1).2 (tendsto_term32 k)).eventually
      (Metric.ball_mem_nhds _ hε)
  filter_upwards [h1, eventually_ge_atTop (N32 3 0)] with i h1 h2
  refine ⟨?_, (hstar i).trans (val32_star _).symm⟩
  have h3 : D.s i = term32 (c32 i) (i + 1) := h.eq_term h2
  change |D.s i - _| < ε
  rw [h3]; exact h1 _

/-- **Example 3.2, corrected, for the printed sequence.** -/
theorem example_3_2_sequence {T : TimeScale} (D : Decomposition T)
    (hstar : ∀ n, D.star n = false) (h : Formula32 fun n ↦ D.s (n - 1)) :
    S T = ⋂ r, {l | ‖1 + 1 / 4 * l‖ ^ w32 r 0 * ‖1 + l‖ ^ w32 r 1 * ‖1 + 3 * l‖ ^ w32 r 2 *
      ‖1 + 5 * l‖ ^ w32 r 3 < 1} :=
  example_3_2_region D (h.labelling D hstar) ranges32

/-- **Example 3.2.** The time scale is irregular. -/
theorem example_3_2_sequence_irregular {T : TimeScale} (D : Decomposition T)
    (hstar : ∀ n, D.star n = false) (h : Formula32 fun n ↦ D.s (n - 1)) : ¬IsRegular D.g := by
  refine (blocks32 ranges32).not_isRegular (h.labelling D hstar) (fun i j h ↦ ?_) four_pos
    (P32_pos 0 0) (r' := 2) (by simp only [P32_eq, w32]; norm_num [Matrix.cons_val_zero])
  fin_cases i <;> fin_cases j <;> simp [val32] at h ⊢ <;> norm_num at h

/-- Such a time scale exists. -/
theorem exists_formula32 : ∃ (T : TimeScale) (D : Decomposition T),
    (∀ n, D.star n = false) ∧ Formula32 fun n ↦ D.s (n - 1) := by
  have hpos : ∀ k n, 1 / 4 ≤ term32 k n := by
    intro k n
    have h1 : (0 : ℝ) ≤ Real.exp n / (∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / i ! + 1) := by
      positivity
    have h2 : (0 : ℝ) ≤ 2⁻¹ ^ n := by positivity
    have h3 : (0 : ℝ) ≤ 1 / n ! := by positivity
    have h4 : ∀ x : ℝ, 1 ≤ x → 1 / 4 ≤ x := fun x hx ↦ by linarith
    fin_cases k
    · exact le_rfl
    · exact h4 _ (le_add_of_nonneg_right h2)
    · exact h4 _ (le_add_of_nonneg_right h1)
    · exact h4 _ (by change 1 ≤ 5 + 1 / (n ! : ℝ); linarith)
  let G : GrainSeq :=
    { s := fun i ↦ term32 (c32 i) (i + 1)
      star := fun _ ↦ false
      pos := fun n ↦ lt_of_lt_of_le (by norm_num) (hpos _ _)
      tendsto := tendsto_sum_of_le (by norm_num) fun n ↦ hpos _ _
      maximal := by simp }
  have hG : ∀ i, G.D.s i = term32 (c32 i) (i + 1) := fun i ↦ G.D_s i
  have hp : ∀ m, 5 ≤ m → ∃ j, m = j + 5 ∧ (4 : ℕ) ^ m = 16 * 4 ^ (j + 3) ∧
      (4 : ℕ) ^ (m - 2) = 4 ^ (j + 3) ∧ (4 : ℕ) ^ (m - 1) = 4 * 4 ^ (j + 3) := by
    intro m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact ⟨j, rfl, by ring, by rw [show j + 5 - 2 = j + 3 by omega], by rw [show j + 5 - 1 = j + 3 + 1 by omega]; ring⟩
  refine ⟨G.T, G.D, fun n ↦ rfl, ⟨?_, ?_, ?_, ?_⟩⟩ <;> intro m hm n h1 h2 <;>
    obtain ⟨j, rfl, h3, h4, h5⟩ := hp m hm <;>
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := Nat.exists_eq_succ_of_ne_zero (by omega) <;>
    simp only [Nat.add_sub_cancel, hG]
  · rw [ranges32.one (j + 3) (by omega) i (by simp [ends32]; omega)
      (by simp [ends32]; omega)]; rfl
  · rw [ranges32.three (j + 3) (by omega) i (by simp [ends32]; omega) (by simp [ends32]; omega)]
    rfl
  · rw [ranges32.quarter (j + 3) (by omega) i (by simp [ends32]; omega) (by simp [ends32]; omega)]
    rfl
  · have h6 : (4 : ℕ) ^ (j + 3 + 1) = 4 * 4 ^ (j + 3) := by ring
    rw [ranges32.five (j + 3) (by omega) i (by simp [ends32]; omega)
      (by simp [ends32]; omega)]
    rfl

end ErgodicPSW
