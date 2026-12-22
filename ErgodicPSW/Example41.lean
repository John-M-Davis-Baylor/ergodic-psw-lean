/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Patterns
import ErgodicPSW.Section4
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Example 4.1

The Morse function is `f(x, y) = e^{5x} ((1 + 0.9 x)² + (0.9 y)²) ((1 + m₃ x)² + (m₃ y)²)`. With
`u = -x > 0`, a point `(x, 0)` between the poles `-1/0.9` and `-1/m₃` has `f ≥ 1` if and only if
`m₃ ≥ (1 + e^{5u/2} / (1 - 0.9 u)) / u`, and a point to the left of both poles has `f ≥ 1` if and
only if `m₃ ≥ (1 + e^{5u/2} / (0.9 u - 1)) / u`. The two thresholds are the minima of these
functions. They are enclosed by bounds for the exponential function.

## Main statements

* `example_4_1`: there are thresholds `a ≈ 12.8565` and `b ≈ 77.9054` such that the region has one
  component for `m₃ < a`, two for `a ≤ m₃ < b`, and three for `m₃ ≥ b`.
* `example_4_1_saddles`: at the thresholds, a saddle with critical value exactly `1` lies at
  `x ≈ -0.341038` and at `x ≈ -1.64135`.
* `example_4_1_region`: the region as `S(T)`.
-/

open Set Filter Topology

namespace ErgodicPSW

open TimeScale PSW

/-- The graininesses `0.9` and `m₃`. -/
noncomputable def val41 (m : ℝ) : Fin 2 → ℝ := ![9 / 10, m]

/-- The high saddles of Example 4.1. -/
noncomputable def saddles41 (m : ℝ) : Set ℝ := highSaddles (val41 m) 5 ![1, 1]

theorem val41_pos {m : ℝ} (hm : 0 < m) (i : Fin 2) : 0 < val41 m i := by
  fin_cases i
  · change (0 : ℝ) < 9 / 10; norm_num
  · exact hm

theorem one_pos41 (i : Fin 2) : (0 : ℝ) < ![1, 1] i := by fin_cases i <;> simp

theorem profile41 (m x : ℝ) : profile (val41 m) 5 ![1, 1] x 0 =
    (Real.exp (-(5 / 2 * x)))⁻¹ ^ 2 * ((1 + 9 / 10 * x) * (1 + m * x)) ^ 2 := by
  rw [← Real.exp_neg, ← Real.exp_nat_mul]
  simp only [profile, val41, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.rpow_one]
  rw [show ((2 : ℕ) : ℝ) * - -(5 / 2 * x) = 5 * x by push_cast; ring]
  ring

/-- `f(-u, 0) ≥ 1` in terms of `u`. -/
theorem one_le_profile41 (m u : ℝ) : 1 ≤ profile (val41 m) 5 ![1, 1] (-u) 0 ↔
    Real.exp (5 / 2 * u) ≤ |(1 - 9 / 10 * u) * (1 - m * u)| := by
  have h := Real.exp_pos (5 / 2 * u)
  rw [profile41, show -(5 / 2 * -u) = 5 / 2 * u by ring, ← mul_pow, one_le_sq_iff_one_le_abs,
    abs_mul, abs_of_pos (inv_pos.2 h), inv_mul_eq_div, one_le_div h]
  ring_nf

/-! ### The two threshold functions -/

/-- The values of `m₃` with `f(-u, 0) = 1`, for `u < 1/0.9`. -/
noncomputable def thr₁ (u : ℝ) : ℝ := (1 + Real.exp (5 / 2 * u) / (1 - 9 / 10 * u)) / u

/-- The values of `m₃` with `f(-u, 0) = 1`, for `u > 1/0.9`. -/
noncomputable def thr₂ (u : ℝ) : ℝ := (1 + Real.exp (5 / 2 * u) / (9 / 10 * u - 1)) / u

theorem thr₁_le_iff {m u : ℝ} (hu : 0 < u) (hu' : u < 10 / 9) :
    thr₁ u ≤ m ↔ Real.exp (5 / 2 * u) ≤ (1 - 9 / 10 * u) * (m * u - 1) := by
  have h : 0 < 1 - 9 / 10 * u := by linarith
  rw [thr₁, div_le_iff₀ hu, ← le_sub_iff_add_le', div_le_iff₀ h, mul_comm (m * u - 1)]

theorem thr₂_le_iff {m u : ℝ} (hu : 10 / 9 < u) :
    thr₂ u ≤ m ↔ Real.exp (5 / 2 * u) ≤ (9 / 10 * u - 1) * (m * u - 1) := by
  have h : 0 < 9 / 10 * u - 1 := by linarith
  rw [thr₂, div_le_iff₀ (by linarith), ← le_sub_iff_add_le', div_le_iff₀ h, mul_comm (m * u - 1)]

/-! ### Enclosures -/

theorem exp_enclosure₁ : 2.3457261199 ≤ Real.exp 0.852595 ∧ Real.exp 0.852595 ≤ 2.3457261200 := by
  have h := Real.exp_bound (x := 0.852595) (by norm_num [abs_of_pos]) (n := 14) (by norm_num)
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  constructor <;> norm_num <;> linarith [h.1, h.2]

theorem exp_enclosure₂ : 60.54428 ≤ Real.exp 4.103375 ∧ Real.exp 4.103375 ≤ 60.5442803 := by
  have h := Real.exp_bound (x := 0.820675) (by norm_num [abs_of_pos]) (n := 14) (by norm_num)
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  have h1 : 2.27203294228 ≤ Real.exp 0.820675 := by norm_num; linarith [h.1]
  have h2 : Real.exp 0.820675 ≤ 2.27203294230 := by norm_num; linarith [h.2]
  have h3 : Real.exp 4.103375 = Real.exp 0.820675 ^ 5 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h3]
  constructor
  · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 5)
  · exact (pow_le_pow_left₀ (Real.exp_pos _).le h2 5).trans (by norm_num)

theorem le_thr₁ {u : ℝ} (hu : 0 < u) (hu' : u < 10 / 9) : 12.856528 ≤ thr₁ u := by
  by_contra! h
  have h1 := (thr₁_le_iff hu hu').1 h.le
  have h2 : (1 - 9 / 10 * u) * (thr₁ u * u - 1) ≤ (1 - 9 / 10 * u) * (12.856528 * u - 1) := by
    have : 0 < 1 - 9 / 10 * u := by linarith
    gcongr
  have h1 := (thr₁_le_iff hu hu').1 le_rfl
  have h3 : 2.3457261199 * (1 + (5 / 2 * u - 0.852595)) ≤ Real.exp (5 / 2 * u) := by
    have h4 := Real.add_one_le_exp (5 / 2 * u - 0.852595)
    have h5 : Real.exp (5 / 2 * u) = Real.exp 0.852595 * Real.exp (5 / 2 * u - 0.852595) := by
      rw [← Real.exp_add]; congr 1; ring
    rcases le_total 0 (1 + (5 / 2 * u - 0.852595)) with h6 | h6
    · rw [h5]
      exact mul_le_mul exp_enclosure₁.1 (by linarith) h6 (Real.exp_pos _).le
    · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h6).trans (Real.exp_pos _).le
  norm_num at h2 h3 ⊢
  nlinarith [sq_nonneg (u - 0.34101), sq_nonneg (u - 0.34107)]

theorem le_thr₂ {u : ℝ} (hu : 10 / 9 < u) : 77.905399 ≤ thr₂ u := by
  by_contra! h
  have h2 : (9 / 10 * u - 1) * (thr₂ u * u - 1) ≤ (9 / 10 * u - 1) * (77.905399 * u - 1) := by
    have : 0 < 9 / 10 * u - 1 := by linarith
    have : 0 < u := by linarith
    gcongr
  have h1 := (thr₂_le_iff hu).1 le_rfl
  have h3 : 60.54428 * (1 + (5 / 2 * u - 4.103375) / 2) ^ 2 ≤ Real.exp (5 / 2 * u) := by
    have h4 := Real.add_one_le_exp ((5 / 2 * u - 4.103375) / 2)
    have h5 : Real.exp (5 / 2 * u) =
        Real.exp 4.103375 * Real.exp ((5 / 2 * u - 4.103375) / 2) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [h5]
    refine mul_le_mul exp_enclosure₂.1 (pow_le_pow_left₀ ?_ (by linarith) 2) (sq_nonneg _)
      (Real.exp_pos _).le
    norm_num; linarith
  norm_num at h2 h3 ⊢
  nlinarith [sq_nonneg (u - 1.64132), sq_nonneg (u - 1.64138)]

theorem thr₁_le : thr₁ 0.341038 ≤ 12.856529 := by
  rw [thr₁_le_iff (by norm_num) (by norm_num), show (5 / 2 * 0.341038 : ℝ) = 0.852595 by norm_num]
  exact exp_enclosure₁.2.trans (by norm_num)

theorem thr₂_le : thr₂ 1.64135 ≤ 77.9054 := by
  rw [thr₂_le_iff (by norm_num), show (5 / 2 * 1.64135 : ℝ) = 4.103375 by norm_num]
  exact exp_enclosure₂.2.trans (by norm_num)

theorem exists_min₁ : ∃ u, (0 < u ∧ u < 10 / 9) ∧ ∀ v, 0 < v → v < 10 / 9 → thr₁ u ≤ thr₁ v := by
  have hc : ContinuousOn thr₁ (Icc (1 / 10) 1) := by
    intro x hx
    have h1 : 1 - 9 / 10 * x ≠ 0 := ne_of_gt (by linarith [hx.2])
    have h2 : x ≠ 0 := ne_of_gt (by linarith [hx.1])
    have h3 : ContinuousAt thr₁ x := by unfold thr₁; fun_prop (disch := assumption)
    exact h3.continuousWithinAt
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1 / 2, by norm_num, by norm_num⟩ hc
  have h0 : thr₁ u ≤ 13 := (hmin (show (0.341038 : ℝ) ∈ Icc (1 / 10) 1 by
    constructor <;> norm_num)).trans (thr₁_le.trans (by norm_num))
  refine ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, fun v hv1 hv2 ↦ ?_⟩
  by_contra! h
  have h1 := (thr₁_le_iff hv1 hv2).1 (h.le.trans h0)
  have h2 := Real.add_one_le_exp (5 / 2 * v)
  rcases lt_or_ge v (1 / 10) with h3 | h3
  · nlinarith
  rcases lt_or_ge 1 v with h4 | h4
  · nlinarith
  · exact absurd (hmin ⟨h3, h4⟩) (not_le.2 h)

theorem exists_min₂ : ∃ u, 10 / 9 < u ∧ ∀ v, 10 / 9 < v → thr₂ u ≤ thr₂ v := by
  have hc : ContinuousOn thr₂ (Icc (6 / 5) 8) := by
    intro x hx
    have h1 : 9 / 10 * x - 1 ≠ 0 := ne_of_gt (by linarith [hx.1])
    have h2 : x ≠ 0 := ne_of_gt (by linarith [hx.1])
    have h3 : ContinuousAt thr₂ x := by unfold thr₂; fun_prop (disch := assumption)
    exact h3.continuousWithinAt
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨2, by norm_num, by norm_num⟩ hc
  have h0 : thr₂ u ≤ 78 := (hmin (show (1.64135 : ℝ) ∈ Icc (6 / 5) 8 by
    constructor <;> norm_num)).trans (thr₂_le.trans (by norm_num))
  refine ⟨u, by linarith [hu.1], fun v hv ↦ ?_⟩
  by_contra! h
  have h1 := (thr₂_le_iff hv).1 (h.le.trans h0)
  have h2 : (1 + 5 / 16 * v) ^ 8 ≤ Real.exp (5 / 2 * v) := by
    rw [show 5 / 2 * v = ((8 : ℕ) : ℝ) * (5 / 16 * v) by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (5 / 16 * v)]) 8
  rcases lt_or_ge v (6 / 5) with h3 | h3
  · have h4 : (8 : ℝ) ≤ (1 + 5 / 16 * v) ^ 8 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 + 5 / 16 * (10 / 9))
        (by linarith) 8)
    nlinarith
  rcases lt_or_ge 8 v with h4 | h4
  · have h5 : 1000 * (1 + 5 / 16 * v) ^ 2 ≤ (1 + 5 / 16 * v) ^ 8 := by
      rw [show (1 + 5 / 16 * v) ^ 8 = (1 + 5 / 16 * v) ^ 6 * (1 + 5 / 16 * v) ^ 2 by ring]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 2)
        (by linarith) 6)
    nlinarith
  · exact absurd (hmin ⟨h3, h4⟩) (not_le.2 h)

/-! ### The saddles -/

/-- A saddle at level at least `1` lies left of `-1/m₃`. It lies in one of the two intervals only
if `m₃` has reached the corresponding threshold function. -/
theorem saddles41_cases {m z : ℝ} (hm : 0 < m) (hz : z ∈ saddles41 m) :
    z < -1 / m ∧ ((-10 / 9 < z ∧ thr₁ (-z) ≤ m) ∨ (z < -10 / 9 ∧ thr₂ (-z) ≤ m)) := by
  obtain ⟨i, hi⟩ := exists_pole_right (val41_pos hm) one_pos41 (by norm_num) hz
  have hz0 : z < 0 := hi.trans (div_neg_of_neg_of_pos (by norm_num) (val41_pos hm i))
  have hf : 1 ≤ profile (val41 m) 5 ![1, 1] (- -z) 0 := by rw [neg_neg]; exact hz.2.2
  rw [one_le_profile41] at hf
  have hr0 : 1 + 9 / 10 * z ≠ 0 := regAt_real.1 hz.1 0
  have hr1 : 1 + m * z ≠ 0 := regAt_real.1 hz.1 1
  have he := Real.add_one_le_exp (5 / 2 * -z)
  have hmz : m * z < 0 := mul_neg_of_pos_of_neg hm hz0
  have h1 : 1 + m * z < 0 := by
    refine lt_of_le_of_ne ?_ hr1
    by_contra! h1
    have h2 : |1 - m * -z| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h3 : |1 - 9 / 10 * -z| < Real.exp (5 / 2 * -z) := by rw [abs_lt]; constructor <;> linarith
    rw [abs_mul] at hf
    nlinarith [abs_nonneg (1 - 9 / 10 * -z), abs_nonneg (1 - m * -z)]
  refine ⟨by rw [lt_div_iff₀ hm]; linarith, ?_⟩
  rcases lt_or_gt_of_ne hr0 with h2 | h2
  · refine Or.inr ⟨by linarith, (thr₂_le_iff (by linarith)).2 ?_⟩
    rwa [abs_of_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)),
      show (1 - 9 / 10 * -z) * (1 - m * -z) = (9 / 10 * -z - 1) * (m * -z - 1) by ring] at hf
  · refine Or.inl ⟨by linarith, (thr₁_le_iff (by linarith) (by linarith)).2 ?_⟩
    rwa [abs_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)),
      show -((1 - 9 / 10 * -z) * (1 - m * -z)) = (1 - 9 / 10 * -z) * (m * -z - 1) by ring] at hf

/-- For `m₃ ≤ 0.9` all critical values are less than `1`. -/
theorem saddles41_small {m : ℝ} (hm : 0 < m) (hm' : m ≤ 9 / 10) : saddles41 m = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  rcases (saddles41_cases hm hz).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : z < 0 := (saddles41_cases hm hz).1.trans (div_neg_of_neg_of_pos (by norm_num) hm)
    linarith [le_thr₁ (u := -z) (by linarith) (by linarith)]
  · linarith [le_thr₂ (u := -z) (by linarith)]

/-- At most one high saddle lies between the two poles. -/
theorem saddle₁_unique {m x y : ℝ} (hm : 0 < m) (hx : x ∈ saddles41 m) (hy : y ∈ saddles41 m)
    (hx' : -10 / 9 < x) (hy' : -10 / 9 < y) : x = y := by
  refine eq_of_no_pole (val41_pos hm) one_pos41 hx hy fun i ↦ ?_
  fin_cases i
  · left; change -1 / (9 / 10) ≤ x ∧ -1 / (9 / 10) ≤ y; constructor <;> linarith
  · exact Or.inr ⟨(saddles41_cases hm hx).1.le, (saddles41_cases hm hy).1.le⟩

/-- At most one high saddle lies to the left of both poles. -/
theorem saddle₂_unique {m x y : ℝ} (hm : 0 < m) (hx : x ∈ saddles41 m) (hy : y ∈ saddles41 m)
    (hx' : x < -10 / 9) (hy' : y < -10 / 9) : x = y := by
  refine eq_of_no_pole (val41_pos hm) one_pos41 hx hy fun i ↦ Or.inr ?_
  fin_cases i
  · change x ≤ -1 / (9 / 10) ∧ y ≤ -1 / (9 / 10); constructor <;> linarith
  · exact ⟨(saddles41_cases hm hx).1.le, (saddles41_cases hm hy).1.le⟩

theorem exists_saddle₁ {m u : ℝ} (hm : 0 < m) (hu : 0 < u) (hu' : u < 10 / 9) (h : thr₁ u ≤ m) :
    ∃ z ∈ saddles41 m, -10 / 9 < z := by
  have h1 := (thr₁_le_iff hu hu').1 h
  have h2 : 0 < 1 - 9 / 10 * u := by linarith
  have h3 : 0 < m * u - 1 := (pos_iff_pos_of_mul_pos ((Real.exp_pos _).trans_le h1)).1 h2
  have hp0 := profile_pole (A := 5) one_pos41 (val41_pos hm) 0
  have hp1 := profile_pole (A := 5) one_pos41 (val41_pos hm) 1
  obtain ⟨z, hz, h4, -⟩ := exists_highSaddle one_pos41 (hp0.trans_lt one_pos)
    (hp1.trans_lt one_pos) (y := -u) (by change -1 / (9 / 10) ≤ -u; linarith)
    (by change -u ≤ -1 / m; rw [le_div_iff₀ hm]; linarith)
    ((one_le_profile41 m u).2 (h1.trans (by
      rw [← abs_neg]; exact le_trans (le_of_eq (by ring)) (le_abs_self _))))
  exact ⟨z, hz, by change -1 / (9 / 10) < z at h4; linarith⟩

theorem exists_saddle₂ {m u : ℝ} (hm : 0 < m) (hu : 10 / 9 < u) (h : thr₂ u ≤ m) :
    ∃ z ∈ saddles41 m, z < -10 / 9 := by
  have h1 := (thr₂_le_iff hu).1 h
  have hp0 := profile_pole (A := 5) one_pos41 (val41_pos hm) 0
  obtain ⟨x, hx, hx1⟩ := exists_profile_lt_one (val41_pos hm) one_pos41 (A := 5) (by norm_num) (-u)
  obtain ⟨z, hz, -, h4⟩ := exists_highSaddle one_pos41 hx1 (hp0.trans_lt one_pos) hx.le
    (by change -u ≤ -1 / (9 / 10); linarith)
    ((one_le_profile41 m u).2 (h1.trans
      (le_trans (le_of_eq (by ring)) (le_abs_self _))))
  exact ⟨z, hz, by change z < -1 / (9 / 10) at h4; linarith⟩

/-! ### The thresholds -/

/-- The point at which `thr₁` is minimal. -/
noncomputable def arg₁ : ℝ := exists_min₁.choose

/-- The point at which `thr₂` is minimal. -/
noncomputable def arg₂ : ℝ := exists_min₂.choose

/-- The first threshold, at which the number of components changes from one to two. -/
noncomputable def threshold₁ : ℝ := thr₁ arg₁

/-- The second threshold, at which the number of components changes from two to three. -/
noncomputable def threshold₂ : ℝ := thr₂ arg₂

theorem threshold₁_mem : 12.856528 ≤ threshold₁ ∧ threshold₁ ≤ 12.856529 :=
  ⟨le_thr₁ exists_min₁.choose_spec.1.1 exists_min₁.choose_spec.1.2,
    (exists_min₁.choose_spec.2 _ (by norm_num) (by norm_num)).trans thr₁_le⟩

theorem threshold₂_mem : 77.905399 ≤ threshold₂ ∧ threshold₂ ≤ 77.9054 :=
  ⟨le_thr₂ exists_min₂.choose_spec.1,
    (exists_min₂.choose_spec.2 _ (by norm_num)).trans thr₂_le⟩

theorem saddles41_one {m : ℝ} (hm : 0 < m) (h : m < threshold₁) : saddles41 m = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  rcases (saddles41_cases hm hz).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : z < 0 := (saddles41_cases hm hz).1.trans (div_neg_of_neg_of_pos (by norm_num) hm)
    exact absurd (exists_min₁.choose_spec.2 (-z) (by linarith) (by linarith))
      (not_le.2 (h2.trans_lt h))
  · have := threshold₁_mem.2; norm_num at this
    have := le_thr₂ (u := -z) (by linarith); norm_num at this
    linarith

theorem saddles41_two {m : ℝ} (hm : 0 < m) (h : threshold₁ ≤ m) (h' : m < threshold₂) :
    (saddles41 m).ncard = 1 := by
  obtain ⟨z, hz, hz1⟩ := exists_saddle₁ hm exists_min₁.choose_spec.1.1 exists_min₁.choose_spec.1.2 h
  refine ncard_eq_one.2 ⟨z, eq_singleton_iff_unique_mem.2 ⟨hz, fun y hy ↦ ?_⟩⟩
  rcases (saddles41_cases hm hy).2 with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact saddle₁_unique hm hy hz h1 hz1
  · exact absurd (exists_min₂.choose_spec.2 (-y) (by linarith)) (not_le.2 (h2.trans_lt h'))

theorem saddles41_three {m : ℝ} (hm : 0 < m) (h : threshold₁ ≤ m) (h' : threshold₂ ≤ m) :
    (saddles41 m).ncard = 2 := by
  obtain ⟨z, hz, hz1⟩ := exists_saddle₁ hm exists_min₁.choose_spec.1.1 exists_min₁.choose_spec.1.2 h
  obtain ⟨w, hw, hw1⟩ := exists_saddle₂ hm exists_min₂.choose_spec.1 h'
  refine ncard_eq_two.2 ⟨z, w, (hw1.trans hz1).ne', Subset.antisymm (fun y hy ↦ ?_) ?_⟩
  · rcases (saddles41_cases hm hy).2 with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl (saddle₁_unique hm hy hz h1 hz1)
    · exact Or.inr (saddle₂_unique hm hy hw h1 hw1)
  · rintro y (rfl | rfl) <;> assumption

/-- **Example 4.1.** The region has one component for `m₃ < a`, two components for `a ≤ m₃ < b`,
and three components for `m₃ ≥ b`, where `a ≈ 12.8565` and `b ≈ 77.9054`. -/
theorem example_4_1 : ∃ a b : ℝ, |a - 12.8565| < 0.00005 ∧ |b - 77.9054| < 0.00005 ∧ ∀ m > 0,
    (m < a → Nat.card (ConnectedComponents (region₁ (val41 m) 5 ![1, 1])) = 1) ∧
    (a ≤ m → m < b → Nat.card (ConnectedComponents (region₁ (val41 m) 5 ![1, 1])) = 2) ∧
    (b ≤ m → Nat.card (ConnectedComponents (region₁ (val41 m) 5 ![1, 1])) = 3) := by
  have ha := threshold₁_mem
  have hb := threshold₂_mem
  norm_num at ha hb
  refine ⟨threshold₁, threshold₂, ?_, ?_, fun m hm ↦ ?_⟩
  · rw [abs_lt]; constructor <;> norm_num <;> linarith
  · rw [abs_lt]; constructor <;> norm_num <;> linarith
  rw [card_components_eq (val41_pos hm) one_pos41 (by norm_num)]
  refine ⟨fun h ↦ ?_, fun h h' ↦ ?_, fun h ↦ ?_⟩
  · have := saddles41_one hm h
    unfold saddles41 at this
    rw [this, ncard_empty]
  · have := saddles41_two hm h h'
    unfold saddles41 at this
    rw [this]
  · have := saddles41_three hm (by linarith) h
    unfold saddles41 at this
    rw [this]

/-- **Example 4.1, the saddles.** At the two thresholds there is a saddle with critical value
exactly `1`, at `x ≈ -0.341038` and at `x ≈ -1.64135`. -/
theorem example_4_1_saddles :
    (∃ x ∈ saddles41 threshold₁, profile (val41 threshold₁) 5 ![1, 1] x 0 = 1 ∧
      |x - -0.341038| < 0.0000005) ∧
    ∃ x ∈ saddles41 threshold₂, profile (val41 threshold₂) 5 ![1, 1] x 0 = 1 ∧
      |x - -1.64135| < 0.000005 := by
  have ha := threshold₁_mem
  have hb := threshold₂_mem
  norm_num at ha hb
  have hs : ∀ {m z : ℝ}, 0 < m → z ∈ saddles41 m →
      5 * (1 + 9 / 10 * z) * (1 + m * z) + 9 / 5 * (1 + m * z) + 2 * m * (1 + 9 / 10 * z) = 0 := by
    intro m z hm hz
    have h1 := hz.2.1
    have hr0 : 1 + 9 / 10 * z ≠ 0 := regAt_real.1 hz.1 0
    have hr1 : 1 + m * z ≠ 0 := regAt_real.1 hz.1 1
    simp only [slope, val41, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one] at h1
    rw [div_add_div _ _ hr0 hr1] at h1
    have h2 : (9 / 10 * (1 + m * z) + (1 + 9 / 10 * z) * m) / ((1 + 9 / 10 * z) * (1 + m * z)) =
        -(5 / 2) := by linarith
    rw [div_eq_iff (mul_ne_zero hr0 hr1)] at h2
    linarith
  constructor
  · have hm : 0 < threshold₁ := by linarith
    obtain ⟨z, hz, hz1⟩ := exists_saddle₁ hm exists_min₁.choose_spec.1.1
      exists_min₁.choose_spec.1.2 le_rfl
    obtain ⟨h1, ⟨-, h2⟩ | ⟨h2, -⟩⟩ := saddles41_cases hm hz
    swap; · linarith
    have hz0 : z < 0 := h1.trans (div_neg_of_neg_of_pos (by norm_num) hm)
    have h3 : thr₁ (-z) = threshold₁ :=
      h2.antisymm (exists_min₁.choose_spec.2 (-z) (by linarith) (by linarith))
    refine ⟨z, hz, ?_, ?_⟩
    · have h4 := h3.symm
      rw [thr₁, eq_div_iff (by linarith), ← sub_eq_iff_eq_add', eq_div_iff (by linarith)] at h4
      have h5 := profile41 threshold₁ z
      rw [h5, show -(5 / 2 * z) = 5 / 2 * -z by ring, ← h4]
      have h6 : (threshold₁ * -z - 1) * (1 - 9 / 10 * -z) ≠ 0 := by
        rw [h4]; exact (Real.exp_pos _).ne'
      rw [← mul_pow, show (1 + 9 / 10 * z) * (1 + threshold₁ * z) =
        -((threshold₁ * -z - 1) * (1 - 9 / 10 * -z)) by ring, mul_neg, inv_mul_cancel₀ h6]
      norm_num
    · have h4 := hs hm hz
      rw [lt_div_iff₀ hm] at h1
      obtain ⟨u, rfl⟩ : ∃ u, z = -u := ⟨-z, by ring⟩
      obtain ⟨a, ha'⟩ : ∃ a, a = threshold₁ := ⟨_, rfl⟩
      rw [← ha'] at *
      have h7 : u < 10 / 9 := by linarith
      norm_num
      rw [abs_lt]
      constructor
      · by_contra! h8
        have h9 : 0 ≤ u - 682077 / 2000000 := by linarith
        nlinarith [mul_nonneg (mul_nonneg hm.le h9) (sub_nonneg.2 h7.le),
          mul_nonneg (sub_nonneg.2 ha.1) h9, mul_nonneg (sub_nonneg.2 ha.2) h9,
          mul_nonneg (sub_nonneg.2 ha.1) (sub_nonneg.2 h7.le),
          mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 h7.le)]
      · by_contra! h8
        have h9 : 0 ≤ 27283 / 80000 - u := by linarith
        nlinarith [mul_nonneg hm.le (sq_nonneg (u - 27283 / 80000)),
          mul_nonneg (sub_nonneg.2 ha.1) h9, mul_nonneg (sub_nonneg.2 ha.2) h9]
  · have hm : 0 < threshold₂ := by linarith
    obtain ⟨z, hz, hz1⟩ := exists_saddle₂ hm exists_min₂.choose_spec.1 le_rfl
    obtain ⟨h1, ⟨h2, -⟩ | ⟨-, h2⟩⟩ := saddles41_cases hm hz
    · linarith
    have h3 : thr₂ (-z) = threshold₂ :=
      h2.antisymm (exists_min₂.choose_spec.2 (-z) (by linarith))
    refine ⟨z, hz, ?_, ?_⟩
    · have h4 := h3.symm
      rw [thr₂, eq_div_iff (by linarith), ← sub_eq_iff_eq_add', eq_div_iff (by linarith)] at h4
      have h5 := profile41 threshold₂ z
      rw [h5, show -(5 / 2 * z) = 5 / 2 * -z by ring, ← h4]
      have h6 : (threshold₂ * -z - 1) * (9 / 10 * -z - 1) ≠ 0 := by
        rw [h4]; exact (Real.exp_pos _).ne'
      rw [← mul_pow, show (1 + 9 / 10 * z) * (1 + threshold₂ * z) =
        (threshold₂ * -z - 1) * (9 / 10 * -z - 1) by ring, inv_mul_cancel₀ h6]
      norm_num
    · have h4 := hs hm hz
      obtain ⟨u, rfl⟩ : ∃ u, z = -u := ⟨-z, by ring⟩
      obtain ⟨b, hb'⟩ : ∃ b, b = threshold₂ := ⟨_, rfl⟩
      rw [← hb'] at *
      have h7 : 0 ≤ u - 10 / 9 := by linarith
      norm_num
      rw [abs_lt]
      constructor
      · by_contra! h8
        have h9 : 0 ≤ u - 328271 / 200000 := by linarith
        nlinarith [mul_nonneg hm.le (sq_nonneg (u - 328271 / 200000)),
          mul_nonneg (sub_nonneg.2 hb.1) h9, mul_nonneg (sub_nonneg.2 hb.2) h9]
      · by_contra! h8
        have h9 : 0 ≤ 328269 / 200000 - u := by linarith
        nlinarith [mul_nonneg (mul_nonneg hm.le h9) h7,
          mul_nonneg (sub_nonneg.2 hb.1) h9, mul_nonneg (sub_nonneg.2 hb.2) h9,
          mul_nonneg (sub_nonneg.2 hb.1) h7, mul_nonneg (sub_nonneg.2 hb.2) h7]

/-! ### The region of a time scale -/

/-- **Example 4.1 as a region `S(T)`.** Suppose that every cycle of three terms of `T` contains one
interval of length `5/2` and one gap of each of the sizes `0.9` and `m₃`. Then `S(T)` is the region
of the Morse function. The coefficient `5` is twice the length of the intervals. -/
theorem example_4_1_region {T : TimeScale} (D : Decomposition T) {c : ℕ → Fin 3} {m : ℝ}
    (hm : 0 < m)
    (hg : ∀ n, D.g n = ![((5 / 2 : ℝ), true), (9 / 10, false), (m, false)] (c n))
    (hc : ∀ k n, cycleCount {i | c i = k} 3 n = 1) :
    S T = region₁ (val41 m) 5 ![1, 1] := by
  rw [cyclic_region D (labelling_of_eq hg) three_pos hc (fun _ ↦ one_pos)
    (by simp [pair, Fin.sum_univ_three]; positivity)]
  ext l
  have h1 : ∀ r : ℝ, ‖1 + (r : ℂ) * l‖ ^ 2 = (1 + r * l.re) ^ 2 + (r * l.im) ^ 2 := fun r ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h2 : l ∈ region₁ (val41 m) 5 ![1, 1] ↔ Real.exp (5 / 2 * l.re) *
      (‖1 + ((9 / 10 : ℝ) : ℂ) * l‖ * ‖1 + (m : ℂ) * l‖) < 1 := by
    rw [← sq_lt_one_iff₀ (by positivity), mul_pow, mul_pow, h1, h1, ← Real.exp_nat_mul]
    simp only [mem_sublevel, profile, val41, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.rpow_one, forall_const]
    rw [show ((2 : ℕ) : ℝ) * (5 / 2 * l.re) = 5 * l.re by push_cast; ring]
  rw [h2]
  simp [region, Finset.sum_filter, Finset.prod_filter, Fin.sum_univ_three, Fin.prod_univ_three]

end ErgodicPSW
