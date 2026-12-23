/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Criterion

/-!
# Saddle points and connected components (Jackson–Davis, Section 4)

For scattered graininesses `m i > 0` with weights `d i > 0` and `A = 2 ∑ c* m* ≥ 0` put

`f(x, y) = exp (A x) ∏ i, ((1 + m i x)² + (m i y)²) ^ d i`,

the square of the left-hand side of (2.7) at `λ = x + i y`. The region is `{f < 1}`.

## Main statements

* `hasDerivAt_profile_x`, `hasDerivAt_profile_y`: the first partial derivatives. The printed
  formula for `f_y` has `mᵢ` where `mᵢ²` is needed.
* `equation_4_1`: the regressive critical points are the points `(x, 0)` with (4.1).
* `discriminant_eq`, `discriminant_neg`: the Hessian determinant; all regressive critical points
  are nondegenerate saddles.
* `card_components_eq`: **Theorem 4.3, sharpened**. The number of components of `{f < 1}` is one
  more than the number of saddles with `f ≥ 1`.
* `card_components_le`: at most `n = |J| + 1` components for one region, and
  `card_components_iInter_le`: at most `1 + R |J|` for an intersection of `R` regions, hence at
  most `n²` when `R ≤ n`.
* `simplyConnected_component`: every component is simply connected (in fact contractible).

The proof does not use Morse theory. Since `f` increases with `|y|`, everything is determined by
`f` on the real axis, where Rolle's theorem locates the saddles in the gaps.
-/

open Set Filter Topology

namespace ErgodicPSW

variable {J : Type*} [Fintype J]

/-- The Morse function of Section 4. -/
noncomputable def profile (m : J → ℝ) (A : ℝ) (d : J → ℝ) (x y : ℝ) : ℝ :=
  Real.exp (A * x) * ∏ i, ((1 + m i * x) ^ 2 + (m i * y) ^ 2) ^ d i

/-- The left-hand side of (4.1). -/
noncomputable def slope (m : J → ℝ) (A : ℝ) (d : J → ℝ) (x : ℝ) : ℝ :=
  A + 2 * ∑ i, m i * d i / (1 + m i * x)

variable {m : J → ℝ} {A : ℝ} {d : J → ℝ}

theorem profile_nonneg (x y : ℝ) : 0 ≤ profile m A d x y :=
  mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)

theorem continuous_profile (hd : ∀ i, 0 < d i) :
    Continuous fun p : ℝ × ℝ ↦ profile m A d p.1 p.2 := by
  unfold profile
  refine (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp (A * p.1)).mul
    (continuous_finsetProd _ fun i _ ↦ ?_)
  exact Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (hd i).le

/-- `f` increases with `|y|`. -/
theorem profile_mono (hd : ∀ i, 0 < d i) (x : ℝ) {y y' : ℝ} (h : |y| ≤ |y'|) :
    profile m A d x y ≤ profile m A d x y' := by
  unfold profile
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (by positivity) _) fun i _ ↦ ?_
  refine Real.rpow_le_rpow (by positivity) ?_ (hd i).le
  have := sq_le_sq.2 h
  rw [mul_pow, mul_pow]
  gcongr

/-- `(x, y)` is regressive: no factor of `f` vanishes. -/
def RegAt (m : J → ℝ) (x y : ℝ) : Prop := ∀ i, 0 < (1 + m i * x) ^ 2 + (m i * y) ^ 2

omit [Fintype J] in
theorem regAt_real {x : ℝ} : RegAt m x 0 ↔ ∀ i, 1 + m i * x ≠ 0 := by
  refine forall_congr' fun i ↦ ?_
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact ⟨fun h h0 ↦ by simp [h0] at h, fun h ↦ by positivity⟩

theorem profile_pos {x y : ℝ} (h : RegAt m x y) : 0 < profile m A d x y :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (h i) _)

theorem regAt_of_profile_ne_zero (hd : ∀ i, 0 < d i) {x y : ℝ} (h : profile m A d x y ≠ 0) :
    RegAt m x y := by
  intro i
  by_contra h0
  have h1 : (1 + m i * x) ^ 2 + (m i * y) ^ 2 = 0 := le_antisymm (not_lt.1 h0) (by positivity)
  exact h (by
    unfold profile
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h1, Real.zero_rpow (hd i).ne']), mul_zero])

/-! ### Derivatives -/

/-- The logarithmic derivative of `f` in `x`. -/
noncomputable def logDx (m : J → ℝ) (A : ℝ) (d : J → ℝ) (x y : ℝ) : ℝ :=
  A + ∑ i, d i * (2 * m i * (1 + m i * x)) / ((1 + m i * x) ^ 2 + (m i * y) ^ 2)

/-- The logarithmic derivative of `f` in `y`. -/
noncomputable def logDy (m : J → ℝ) (d : J → ℝ) (x y : ℝ) : ℝ :=
  ∑ i, d i * (2 * m i ^ 2 * y) / ((1 + m i * x) ^ 2 + (m i * y) ^ 2)

theorem profile_eq_exp {x y : ℝ} (h : RegAt m x y) : profile m A d x y =
    Real.exp (A * x + ∑ i, d i * Real.log ((1 + m i * x) ^ 2 + (m i * y) ^ 2)) := by
  rw [Real.exp_add, Real.exp_sum, profile]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Real.rpow_def_of_pos (h i), mul_comm]

omit [Fintype J] in
theorem RegAt.eventually [Finite J] {x y : ℝ} (h : RegAt m x y) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x, y), RegAt m p.1 p.2 :=
  eventually_all.2 fun i ↦ ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (h i)

/-- The first partial derivative `f_x` at regressive points. -/
theorem hasDerivAt_profile_x {x y : ℝ} (h : RegAt m x y) :
    HasDerivAt (fun x ↦ profile m A d x y) (profile m A d x y * logDx m A d x y) x := by
  have h1 : HasDerivAt (fun x ↦ A * x + ∑ i, d i * Real.log ((1 + m i * x) ^ 2 + (m i * y) ^ 2))
      (logDx m A d x y) x := by
    unfold logDx
    refine HasDerivAt.add (((hasDerivAt_id x).const_mul A).congr_deriv (mul_one A))
      (HasDerivAt.fun_sum fun i _ ↦ ?_)
    have h2 : HasDerivAt (fun x ↦ (1 + m i * x) ^ 2 + (m i * y) ^ 2)
        (2 * m i * (1 + m i * x)) x := by
      have := ((((hasDerivAt_id x).const_mul (m i)).const_add 1).pow 2).add_const ((m i * y) ^ 2)
      refine this.congr_deriv ?_
      simp; ring
    exact ((h2.log (h i).ne').const_mul (d i)).congr_deriv (by ring)
  have h3 := h1.exp
  rw [← profile_eq_exp h] at h3
  refine h3.congr_of_eventuallyEq ?_
  have hc : Tendsto (fun x' : ℝ ↦ (x', y)) (𝓝 x) (𝓝 (x, y)) := by
    exact (Continuous.prodMk_left y).tendsto x
  exact (hc.eventually h.eventually).mono fun x' hx' ↦ profile_eq_exp hx'

/-- The first partial derivative `f_y` at regressive points. -/
theorem hasDerivAt_profile_y {x y : ℝ} (h : RegAt m x y) :
    HasDerivAt (fun y ↦ profile m A d x y) (profile m A d x y * logDy m d x y) y := by
  have h1 : HasDerivAt (fun y ↦ A * x + ∑ i, d i * Real.log ((1 + m i * x) ^ 2 + (m i * y) ^ 2))
      (logDy m d x y) y := by
    unfold logDy
    refine HasDerivAt.const_add _ (HasDerivAt.fun_sum fun i _ ↦ ?_)
    have h2 : HasDerivAt (fun y ↦ (1 + m i * x) ^ 2 + (m i * y) ^ 2) (2 * m i ^ 2 * y) y := by
      have := (((hasDerivAt_id y).const_mul (m i)).pow 2).const_add ((1 + m i * x) ^ 2)
      refine this.congr_deriv ?_
      simp; ring
    exact ((h2.log (h i).ne').const_mul (d i)).congr_deriv (by ring)
  have h3 := h1.exp
  rw [← profile_eq_exp h] at h3
  refine h3.congr_of_eventuallyEq ?_
  have hc : Tendsto (fun y' : ℝ ↦ (x, y')) (𝓝 y) (𝓝 (x, y)) :=
    (Continuous.prodMk_right x).tendsto y
  exact (hc.eventually h.eventually).mono fun y' hy' ↦ profile_eq_exp hy'

theorem logDx_real (x : ℝ) : logDx m A d x 0 = slope m A d x := by
  unfold logDx slope
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : 1 + m i * x = 0
  · simp [h]
  · field_simp
    simp

/-- **Equation (4.1).** The regressive critical points of `f` are the points `(x, 0)` with
`A + 2 ∑ mᵢ dᵢ / (1 + mᵢ x) = 0`. (For `J` empty, `f = exp (A x)` does not depend on `y`.) -/
theorem equation_4_1 [Nonempty J] (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) {x y : ℝ}
    (h : RegAt m x y) :
    (deriv (fun x ↦ profile m A d x y) x = 0 ∧ deriv (fun y ↦ profile m A d x y) y = 0) ↔
      y = 0 ∧ slope m A d x = 0 := by
  rw [(hasDerivAt_profile_x h).deriv, (hasDerivAt_profile_y h).deriv,
    mul_eq_zero_iff_left (profile_pos h).ne', mul_eq_zero_iff_left (profile_pos h).ne']
  have hy : logDy m d x y = 0 ↔ y = 0 := by
    have h1 : logDy m d x y =
        y * ∑ i, d i * (2 * m i ^ 2) / ((1 + m i * x) ^ 2 + (m i * y) ^ 2) := by
      unfold logDy; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : 0 < ∑ i, d i * (2 * m i ^ 2) / ((1 + m i * x) ^ 2 + (m i * y) ^ 2) :=
      Finset.sum_pos (fun i _ ↦ div_pos (mul_pos (hd i) (by have := hm i; positivity)) (h i))
        Finset.univ_nonempty
    rw [h1, mul_eq_zero_iff_right h2.ne']
  rw [hy]
  constructor
  · rintro ⟨h1, rfl⟩; exact ⟨rfl, by rwa [logDx_real] at h1⟩
  · rintro ⟨rfl, h1⟩; exact ⟨by rwa [logDx_real], rfl⟩

/-- `2 ∑ mᵢ² dᵢ / (1 + mᵢ x)²`. -/
noncomputable def curv (m : J → ℝ) (d : J → ℝ) (x : ℝ) : ℝ :=
  2 * ∑ i, m i ^ 2 * d i / (1 + m i * x) ^ 2

theorem hasDerivAt_slope {x : ℝ} (h : ∀ i, 1 + m i * x ≠ 0) :
    HasDerivAt (slope m A d) (-curv m d x) x := by
  have : HasDerivAt (slope m A d) (2 * ∑ i, -(m i ^ 2 * d i / (1 + m i * x) ^ 2)) x := by
    unfold slope
    refine ((HasDerivAt.fun_sum fun i _ ↦ ?_).const_mul 2).const_add A
    have h2 : HasDerivAt (fun x ↦ 1 + m i * x) (m i) x := by
      simpa using ((hasDerivAt_id x).const_mul (m i)).const_add 1
    exact ((hasDerivAt_const x (m i * d i)).div h2 (h i)).congr_deriv (by ring)
  exact this.congr_deriv (by rw [curv, Finset.sum_neg_distrib]; ring)

/-- `f_xx` at a regressive real point. -/
theorem hasDerivAt_xx {x : ℝ} (h : RegAt m x 0) :
    HasDerivAt (fun x ↦ deriv (fun x ↦ profile m A d x 0) x)
      (profile m A d x 0 * (slope m A d x ^ 2 - curv m d x)) x := by
  have h1 := (hasDerivAt_profile_x (A := A) (d := d) h).mul
    (hasDerivAt_slope (A := A) (d := d) (regAt_real.1 h))
  have hc : Tendsto (fun x' : ℝ ↦ (x', (0 : ℝ))) (𝓝 x) (𝓝 (x, 0)) :=
    (Continuous.prodMk_left 0).tendsto x
  refine (h1.congr_deriv (by rw [logDx_real]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually h.eventually] with x' hx'
  rw [(hasDerivAt_profile_x hx').deriv, logDx_real]; rfl

/-- `f_yy` at a regressive real point. -/
theorem hasDerivAt_yy {x : ℝ} (h : RegAt m x 0) :
    HasDerivAt (fun y ↦ deriv (fun y ↦ profile m A d x y) y)
      (profile m A d x 0 * curv m d x) 0 := by
  have h2 : HasDerivAt (fun y ↦ logDy m d x y) (curv m d x) 0 := by
    unfold logDy curv
    rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have h3 : HasDerivAt (fun y ↦ d i * (2 * m i ^ 2 * y)) (d i * (2 * m i ^ 2)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * m i ^ 2)).const_mul (d i)
    have h4 : HasDerivAt (fun y ↦ (1 + m i * x) ^ 2 + (m i * y) ^ 2) 0 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul (m i)).pow 2).const_add ((1 + m i * x) ^ 2)
      exact this.congr_deriv (by simp)
    have h5 := regAt_real.1 h i
    exact (h3.div h4 (h i).ne').congr_deriv (by simp; field_simp)
  have h1 := (hasDerivAt_profile_y (A := A) (d := d) h).mul h2
  have h0 : logDy m d x 0 = 0 := by simp [logDy]
  have hc : Tendsto (fun y' : ℝ ↦ (x, y')) (𝓝 0) (𝓝 (x, 0)) :=
    (Continuous.prodMk_right x).tendsto 0
  refine (h1.congr_deriv (by rw [h0]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually h.eventually] with y' hy'
  rw [(hasDerivAt_profile_y hy').deriv]; rfl

/-- `f_yx = 0` at a regressive real point. -/
theorem hasDerivAt_yx {x : ℝ} (h : RegAt m x 0) :
    HasDerivAt (fun x ↦ deriv (fun y ↦ profile m A d x y) 0) 0 x := by
  have hc : Tendsto (fun x' : ℝ ↦ (x', (0 : ℝ))) (𝓝 x) (𝓝 (x, 0)) :=
    (Continuous.prodMk_left 0).tendsto x
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually h.eventually] with x' hx'
  rw [(hasDerivAt_profile_y hx').deriv]; simp [logDy]

/-- **The discriminant** `f_xx f_yy - f_xy²` at a real regressive point, as printed before
Theorem 4.3. -/
theorem discriminant_eq {x : ℝ} (h : RegAt m x 0) :
    deriv (fun x ↦ deriv (fun x ↦ profile m A d x 0) x) x *
        deriv (fun y ↦ deriv (fun y ↦ profile m A d x y) y) 0 -
      deriv (fun x ↦ deriv (fun y ↦ profile m A d x y) 0) x ^ 2 =
    profile m A d x 0 ^ 2 * curv m d x * (slope m A d x ^ 2 - curv m d x) := by
  rw [(hasDerivAt_xx h).deriv, (hasDerivAt_yy h).deriv, (hasDerivAt_yx h).deriv]; ring

theorem curv_pos [Nonempty J] (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) {x : ℝ}
    (h : RegAt m x 0) : 0 < curv m d x := by
  refine mul_pos two_pos (Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty)
  have := regAt_real.1 h i; have := hm i; have := hd i
  positivity

/-- **Every regressive critical point is a nondegenerate saddle.** -/
theorem discriminant_neg [Nonempty J] (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) {x : ℝ}
    (h : RegAt m x 0) (hx : slope m A d x = 0) :
    deriv (fun x ↦ deriv (fun x ↦ profile m A d x 0) x) x *
        deriv (fun y ↦ deriv (fun y ↦ profile m A d x y) y) 0 -
      deriv (fun x ↦ deriv (fun y ↦ profile m A d x y) 0) x ^ 2 < 0 := by
  rw [discriminant_eq h, hx]
  have h1 := curv_pos hm hd h
  have h2 := profile_pos (A := A) (d := d) h
  have : 0 < profile m A d x 0 ^ 2 * curv m d x * curv m d x := by positivity
  linarith

/-! ### Saddles above level one -/

/-- The saddles of `f` at level `≥ 1`, by their real coordinates. -/
def highSaddles (m : J → ℝ) (A : ℝ) (d : J → ℝ) : Set ℝ :=
  {x | RegAt m x 0 ∧ slope m A d x = 0 ∧ 1 ≤ profile m A d x 0}

/-- Two critical points on the real axis are separated by a pole `-1/mᵢ`. -/
theorem exists_pole_between (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (hA : 0 < A ∨ Nonempty J)
    {x y : ℝ} (hxy : x < y) (hx : slope m A d x = 0) (hy : slope m A d y = 0)
    (hxr : RegAt m x 0) (hyr : RegAt m y 0) : ∃ i, x < -1 / m i ∧ -1 / m i < y := by
  have hJ : Nonempty J := by
    by_contra h
    rw [not_nonempty_iff] at h
    rcases hA with hA | hA
    · rw [slope, Finset.univ_eq_empty, Finset.sum_empty] at hx; linarith
    · exact h.elim hA.some
  by_contra hcon
  push Not at hcon
  have hlt : slope m A d y < slope m A d x := by
    clear hx hy
    unfold slope
    have : ∑ i, m i * d i / (1 + m i * y) < ∑ i, m i * d i / (1 + m i * x) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
      have hmi := hm i
      have hw : 0 < m i * d i := mul_pos hmi (hd i)
      have h1 : 1 + m i * x < 1 + m i * y := by nlinarith
      rcases lt_or_gt_of_ne (regAt_real.1 hxr i) with h2 | h2
      · have h3 : x < -1 / m i := by rw [lt_div_iff₀ hmi]; linarith
        have h4 : 1 + m i * y < 0 := by
          refine lt_of_le_of_ne ?_ (regAt_real.1 hyr i)
          have := (le_div_iff₀ hmi).1 (hcon i h3)
          linarith
        have h5 := one_div_lt_one_div_of_neg_of_lt h4 h1
        have h6 := mul_lt_mul_of_pos_left h5 hw
        rwa [mul_one_div, mul_one_div] at h6
      · have h6 := mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt h2 h1) hw
        rwa [mul_one_div, mul_one_div] at h6
    linarith
  linarith

/-- A gap on the real axis between two points of the region contains a saddle at level `≥ 1`. -/
theorem exists_highSaddle (hd : ∀ i, 0 < d i) {a b y : ℝ} (ha : profile m A d a 0 < 1)
    (hb : profile m A d b 0 < 1) (hay : a ≤ y) (hyb : y ≤ b) (hy : 1 ≤ profile m A d y 0) :
    ∃ z ∈ highSaddles m A d, a < z ∧ z < b := by
  have hc : Continuous fun x ↦ profile m A d x 0 :=
    (continuous_profile (m := m) (A := A) hd).comp (g := fun p : ℝ × ℝ ↦ profile m A d p.1 p.2)
      (f := fun x : ℝ ↦ (x, (0 : ℝ))) (by fun_prop)
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y, hay, hyb⟩ hc.continuousOn
  have h1 : 1 ≤ profile m A d z 0 := hy.trans (hmax ⟨hay, hyb⟩)
  have haz : a < z := lt_of_le_of_ne hz.1 (by rintro rfl; linarith)
  have hzb : z < b := lt_of_le_of_ne hz.2 (by rintro rfl; linarith)
  have hreg : RegAt m z 0 := regAt_of_profile_ne_zero hd (by linarith)
  have hloc : IsLocalMax (fun x ↦ profile m A d x 0) z :=
    (hmax.isLocalMax (Icc_mem_nhds haz hzb))
  have h2 := hloc.hasDerivAt_eq_zero (hasDerivAt_profile_x hreg)
  rw [logDx_real, mul_eq_zero_iff_left (profile_pos hreg).ne'] at h2
  exact ⟨z, ⟨hreg, h2, h1⟩, haz, hzb⟩

/-- There are at most as many saddles as scattered graininesses. -/
theorem highSaddles_finite_card (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (hA0 : 0 ≤ A)
    (hA : 0 < A ∨ Nonempty J) :
    (highSaddles m A d).Finite ∧ (highSaddles m A d).ncard ≤ Fintype.card J := by
  classical
  rcases isEmpty_or_nonempty J with hJ | hJ
  · have : highSaddles m A d = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz ↦ ?_
      have h1 := hz.2.1
      rw [slope, Finset.univ_eq_empty, Finset.sum_empty] at h1
      rcases hA with hA | hA
      · linarith
      · exact hJ.elim hA.some
    simp [this]
  -- to the right of each critical point there is a pole; take the closest one
  have h1 : ∀ z ∈ highSaddles m A d, ∃ i, z < -1 / m i ∧ ∀ j, z < -1 / m j → -1 / m i ≤ -1 / m j := by
    rintro z ⟨hr, hs, -⟩
    have h2 : ((Finset.univ : Finset J).filter fun i ↦ z < -1 / m i).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      have h3 : ∀ i, 0 < 1 + m i * z := fun i ↦ by
        refine lt_of_le_of_ne ?_ (regAt_real.1 hr i).symm
        have := (div_le_iff₀ (hm i)).1 (not_lt.1 (hne (Finset.mem_univ i)))
        linarith
      have h4 : 0 < slope m A d z := by
        unfold slope
        rcases hA with hA | hA
        · have : 0 ≤ ∑ i, m i * d i / (1 + m i * z) := Finset.sum_nonneg fun i _ ↦
            (div_pos (mul_pos (hm i) (hd i)) (h3 i)).le
          linarith
        · have : 0 < ∑ i, m i * d i / (1 + m i * z) := Finset.sum_pos (fun i _ ↦
            div_pos (mul_pos (hm i) (hd i)) (h3 i)) Finset.univ_nonempty
          linarith
      linarith
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ (fun i ↦ -1 / m i) h2
    exact ⟨i, (Finset.mem_filter.1 hi).2, fun j hj ↦ hmin j (by simpa using hj)⟩
  choose! F hF hFmin using h1
  have hinj : InjOn F (highSaddles m A d) := by
    have key : ∀ x ∈ highSaddles m A d, ∀ y ∈ highSaddles m A d, x < y → F x ≠ F y := by
      intro x hx y hy hxy he
      obtain ⟨i, h2, h3⟩ := exists_pole_between hm hd hA hxy hx.2.1 hy.2.1 hx.1 hy.1
      have h4 := hFmin x hx i h2
      have h5 := hF y hy
      rw [he] at h4; linarith
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    exacts [absurd he (key x hx y hy h), h, absurd he.symm (key y hy x hx h)]
  have hfin : (highSaddles m A d).Finite := Set.Finite.of_injOn (mapsTo_univ _ _) hinj finite_univ
  refine ⟨hfin, ?_⟩
  have := Set.ncard_le_ncard_of_injOn F (mapsTo_univ _ _) hinj finite_univ
  simpa [Set.ncard_univ] using this

/-! ### Connected components of the region

`R` indexes finitely many weight systems with the same graininesses; `sublevel` is the
intersection of their regions. One region is the case `R = Unit`. -/

variable {R : Type*} {As : R → ℝ} {ds : R → J → ℝ}

/-- `⋂ r, {f_r < 1}`. -/
def sublevel (m : J → ℝ) (As : R → ℝ) (ds : R → J → ℝ) : Set ℂ :=
  {z | ∀ r, profile m (As r) (ds r) z.re z.im < 1}

theorem mem_sublevel {z : ℂ} :
    z ∈ sublevel m As ds ↔ ∀ r, profile m (As r) (ds r) z.re z.im < 1 := Iff.rfl

/-- The region contains with `x + i y` every `x + i y'` with `|y'| ≤ |y|`. -/
theorem sublevel_vertical (hd : ∀ r i, 0 < ds r i) {x y y' : ℝ} (h : |y'| ≤ |y|)
    (hz : (⟨x, y⟩ : ℂ) ∈ sublevel m As ds) : (⟨x, y'⟩ : ℂ) ∈ sublevel m As ds :=
  fun r ↦ (profile_mono (hd r) x h).trans_lt (hz r)

/-- All saddles at level `≥ 1`, over all weight systems. -/
def allSaddles (m : J → ℝ) (As : R → ℝ) (ds : R → J → ℝ) : Set ℝ :=
  ⋃ r, highSaddles m (As r) (ds r)

/-- The number of high saddles to the left of `z`. It indexes the component of `z`. -/
noncomputable def leftCount (m : J → ℝ) (As : R → ℝ) (ds : R → J → ℝ) (z : ℂ) : ℕ :=
  (allSaddles m As ds ∩ Iio z.re).ncard

theorem re_notMem_allSaddles (hd : ∀ r i, 0 < ds r i) {z : ℂ} (hz : z ∈ sublevel m As ds) :
    z.re ∉ allSaddles m As ds := by
  intro h
  obtain ⟨r, hr⟩ := mem_iUnion.1 h
  have h1 := (profile_mono (hd r) (m := m) (A := As r) z.re (y := 0) (y' := z.im) (by simp)).trans_lt
    (hz r)
  exact absurd hr.2.2 (not_le.2 h1)

/-- Points with the same count are joined by a real segment inside the region. -/
theorem segment_subset_sublevel (hd : ∀ r i, 0 < ds r i) (hfin : (allSaddles m As ds).Finite)
    {z w : ℂ} (hz : z ∈ sublevel m As ds) (hw : w ∈ sublevel m As ds)
    (h : leftCount m As ds z = leftCount m As ds w) {x : ℝ} (hx : x ∈ uIcc z.re w.re) :
    (⟨x, 0⟩ : ℂ) ∈ sublevel m As ds := by
  wlog hzw : z.re ≤ w.re generalizing z w
  · exact this hw hz h.symm (by rwa [uIcc_comm]) (le_of_not_ge hzw)
  rw [uIcc_of_le hzw] at hx
  intro r
  by_contra hge
  have h0 : ∀ u ∈ sublevel m As ds, profile m (As r) (ds r) u.re 0 < 1 := fun u hu ↦
    (profile_mono (hd r) u.re (by simp)).trans_lt (hu r)
  obtain ⟨s, hs, h1, h2⟩ := exists_highSaddle (hd r) (h0 z hz) (h0 w hw) hx.1 hx.2 (not_lt.1 hge)
  have hs' : s ∈ allSaddles m As ds := mem_iUnion.2 ⟨r, hs⟩
  have hlt : leftCount m As ds z < leftCount m As ds w := by
    refine Set.ncard_lt_ncard ⟨fun u hu ↦ ⟨hu.1, lt_of_lt_of_le hu.2 hzw⟩, fun hsub ↦ ?_⟩
      (hfin.subset inter_subset_left)
    exact absurd (hsub ⟨hs', h2⟩).2 (not_lt.2 h1.le)
  omega

theorem continuous_leftCount (hd : ∀ r i, 0 < ds r i) (hfin : (allSaddles m As ds).Finite) :
    Continuous fun z : sublevel m As ds ↦ leftCount m As ds z := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 (fun z ↦ ?_) |>.continuous
  have h1 : ∀ᶠ x in 𝓝 (z : ℂ).re, ∀ s ∈ allSaddles m As ds, (s < x ↔ s < (z : ℂ).re) := by
    rw [hfin.eventually_all]
    intro s hs
    rcases lt_trichotomy s (z : ℂ).re with h | h | h
    · filter_upwards [lt_mem_nhds h] with x hx; exact iff_of_true hx h
    · exact absurd (h ▸ hs) (re_notMem_allSaddles hd z.2)
    · filter_upwards [gt_mem_nhds h] with x hx; exact iff_of_false (not_lt.2 hx.le) (not_lt.2 h.le)
  have h2 : Tendsto (fun w : sublevel m As ds ↦ (w : ℂ).re) (𝓝 z) (𝓝 (z : ℂ).re) :=
    (Complex.continuous_re.comp continuous_subtype_val).tendsto z
  filter_upwards [h2.eventually h1] with w hw
  unfold leftCount
  congr 1
  ext s
  exact and_congr_right fun hs ↦ hw s hs

/-- The part of the region with a given count. -/
def piece (m : J → ℝ) (As : R → ℝ) (ds : R → J → ℝ) (z₀ : ℂ) : Set ℂ :=
  {z ∈ sublevel m As ds | leftCount m As ds z = leftCount m As ds z₀}

theorem mk_mem_piece (hd : ∀ r i, 0 < ds r i) {z₀ : ℂ} {x y y' : ℝ} (h : |y'| ≤ |y|)
    (hz : (⟨x, y⟩ : ℂ) ∈ piece m As ds z₀) : (⟨x, y'⟩ : ℂ) ∈ piece m As ds z₀ :=
  ⟨sublevel_vertical hd h hz.1, hz.2⟩

/-- The real points of a piece form an interval. -/
theorem convex_piece_real (hd : ∀ r i, 0 < ds r i) (hfin : (allSaddles m As ds).Finite) (z₀ : ℂ) :
    Convex ℝ {x : ℝ | (⟨x, 0⟩ : ℂ) ∈ piece m As ds z₀} := by
  refine Set.OrdConnected.convex ⟨fun x hx y hy u hu ↦ ?_⟩
  have h1 := segment_subset_sublevel hd hfin hx.1 hy.1 (hx.2.trans hy.2.symm)
    (Icc_subset_uIcc hu)
  refine ⟨h1, ?_⟩
  have h2 : leftCount m As ds ⟨x, 0⟩ ≤ leftCount m As ds ⟨u, 0⟩ :=
    Set.ncard_le_ncard (fun s hs ↦ ⟨hs.1, lt_of_lt_of_le hs.2 hu.1⟩) (hfin.subset inter_subset_left)
  have h3 : leftCount m As ds ⟨u, 0⟩ ≤ leftCount m As ds ⟨y, 0⟩ :=
    Set.ncard_le_ncard (fun s hs ↦ ⟨hs.1, lt_of_lt_of_le hs.2 hu.2⟩) (hfin.subset inter_subset_left)
  have h4 := hx.2; have h5 := hy.2
  omega

/-- Each piece is contractible: push it down to the real axis, where it is an interval. -/
theorem contractibleSpace_piece (hd : ∀ r i, 0 < ds r i) (hfin : (allSaddles m As ds).Finite)
    {z₀ : ℂ} (hz₀ : z₀ ∈ sublevel m As ds) : ContractibleSpace (piece m As ds z₀) := by
  set I : Set ℝ := {x : ℝ | (⟨x, 0⟩ : ℂ) ∈ piece m As ds z₀}
  have hre : ∀ z ∈ piece m As ds z₀, z.re ∈ I := fun z hz ↦
    mk_mem_piece hd (y := z.im) (by simp) hz
  haveI : ContractibleSpace I :=
    (convex_piece_real hd hfin z₀).contractibleSpace ⟨_, hre z₀ ⟨hz₀, rfl⟩⟩
  have hmem : ∀ (t : unitInterval) (z : piece m As ds z₀),
      (⟨(z : ℂ).re, (t : ℝ) * (z : ℂ).im⟩ : ℂ) ∈ piece m As ds z₀ := fun t z ↦ by
    refine mk_mem_piece hd (y := (z : ℂ).im) ?_ z.2
    rw [abs_mul, abs_of_nonneg t.2.1]
    exact mul_le_of_le_one_left (abs_nonneg _) t.2.2
  have hcont : Continuous fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  let f : C(piece m As ds z₀, I) := ⟨fun z ↦ ⟨(z : ℂ).re, hre z z.2⟩, by fun_prop⟩
  let g : C(I, piece m As ds z₀) := ⟨fun x ↦ ⟨⟨x, 0⟩, x.2⟩,
    (hcont.comp (by fun_prop : Continuous fun x : I ↦ ((x : ℝ), (0 : ℝ)))).subtype_mk _⟩
  let H : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id _) :=
    { toFun := fun p ↦ ⟨⟨(p.2 : ℂ).re, (p.1 : ℝ) * (p.2 : ℂ).im⟩, hmem p.1 p.2⟩
      continuous_toFun := (hcont.comp (by fun_prop : Continuous
        fun p : unitInterval × piece m As ds z₀ ↦
          ((p.2 : ℂ).re, (p.1 : ℝ) * (p.2 : ℂ).im))).subtype_mk _
      map_zero_left := fun z ↦ Subtype.ext (by simp [f, g])
      map_one_left := fun z ↦ Subtype.ext (by simp) }
  let e : ContinuousMap.HomotopyEquiv (piece m As ds z₀) I :=
    { toFun := f, invFun := g, left_inv := ⟨H⟩,
      right_inv := by
        have : f.comp g = ContinuousMap.id _ := by ext x; rfl
        rw [this] }
  exact e.contractibleSpace

/-- The component of `z₀` in the region is the piece of `z₀`. -/
theorem connectedComponentIn_sublevel (hd : ∀ r i, 0 < ds r i)
    (hfin : (allSaddles m As ds).Finite) {z₀ : ℂ} (hz₀ : z₀ ∈ sublevel m As ds) :
    connectedComponentIn (sublevel m As ds) z₀ = piece m As ds z₀ := by
  haveI := contractibleSpace_piece hd hfin hz₀
  refine Subset.antisymm (fun z hz ↦ ?_) ?_
  · have hzS := connectedComponentIn_subset _ _ hz
    refine ⟨hzS, ?_⟩
    have h1 : IsPreconnected (connectedComponentIn (sublevel m As ds) z₀) :=
      isPreconnected_connectedComponentIn
    have h2 : ContinuousOn (leftCount m As ds) (connectedComponentIn (sublevel m As ds) z₀) :=
      (continuousOn_iff_continuous_restrict.2 (continuous_leftCount hd hfin)).mono
        (connectedComponentIn_subset _ _)
    exact h1.constant h2 hz (mem_connectedComponentIn hz₀)
  · refine IsPreconnected.subset_connectedComponentIn ?_ ⟨hz₀, rfl⟩ fun z hz ↦ hz.1
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance

/-- **Theorem 4.3**: every component of the region is simply connected. -/
theorem simplyConnected_component (hd : ∀ r i, 0 < ds r i)
    (hfin : (allSaddles m As ds).Finite) {z₀ : ℂ} (hz₀ : z₀ ∈ sublevel m As ds) :
    SimplyConnectedSpace (connectedComponentIn (sublevel m As ds) z₀) := by
  rw [connectedComponentIn_sublevel hd hfin hz₀]
  haveI := contractibleSpace_piece hd hfin hz₀
  infer_instance

/-- The count, as a map on the set of components. -/
noncomputable def componentIndex (hd : ∀ r i, 0 < ds r i) (hfin : (allSaddles m As ds).Finite) :
    ConnectedComponents (sublevel m As ds) → ℕ :=
  (continuous_leftCount hd hfin).connectedComponentsLift

theorem componentIndex_injective (hd : ∀ r i, 0 < ds r i)
    (hfin : (allSaddles m As ds).Finite) : Function.Injective (componentIndex hd hfin) := by
  intro a b
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe b
  intro h
  change leftCount m As ds z = leftCount m As ds w at h
  rw [ConnectedComponents.coe_eq_coe']
  haveI := contractibleSpace_piece hd hfin w.2
  have h1 : IsPreconnected ((↑) ⁻¹' piece m As ds w : Set (sublevel m As ds)) := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (show piece m As ds w ⊆ sublevel m As ds from fun z hz ↦ hz.1)]
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  exact h1.subset_connectedComponent (x := w) ⟨w.2, rfl⟩ ⟨z.2, h⟩

theorem componentIndex_mem (hd : ∀ r i, 0 < ds r i) (hfin : (allSaddles m As ds).Finite)
    (a : ConnectedComponents (sublevel m As ds)) :
    componentIndex hd hfin a ∈ Iio ((allSaddles m As ds).ncard + 1) := by
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe a
  exact Nat.lt_succ_of_le (Set.ncard_le_ncard inter_subset_left hfin)

/-- The region has finitely many components, at most one more than there are high saddles. -/
theorem card_components_le_saddles (hd : ∀ r i, 0 < ds r i)
    (hfin : (allSaddles m As ds).Finite) :
    Finite (ConnectedComponents (sublevel m As ds)) ∧
      Nat.card (ConnectedComponents (sublevel m As ds)) ≤ (allSaddles m As ds).ncard + 1 := by
  have h1 : Function.Injective fun a ↦
      (⟨componentIndex hd hfin a, componentIndex_mem hd hfin a⟩ :
        Iio ((allSaddles m As ds).ncard + 1)) :=
    fun a b h ↦ componentIndex_injective hd hfin (congrArg Subtype.val h)
  refine ⟨Finite.of_injective _ h1, (Nat.card_le_card_of_injective _ h1).trans ?_⟩
  rw [Nat.card_coe_set_eq, Set.ncard_Iio_nat]

/-- **Theorem 4.3 for intersections.** An intersection of `|R|` regions with the same `|J|`
scattered graininesses has at most `1 + |R| |J|` components. With `n = |J| + 1` graininesses in
all and at most `n` regions this is at most `n²`, the bound printed for irregular time scales. -/
theorem card_components_iInter_le [Fintype R] (hm : ∀ i, 0 < m i) (hd : ∀ r i, 0 < ds r i)
    (hA0 : ∀ r, 0 ≤ As r) (hA : ∀ r, 0 < As r ∨ Nonempty J) :
    Finite (ConnectedComponents (sublevel m As ds)) ∧
      Nat.card (ConnectedComponents (sublevel m As ds)) ≤
        1 + Fintype.card R * Fintype.card J := by
  have h1 := fun r ↦ highSaddles_finite_card hm (hd r) (hA0 r) (hA r)
  have hfin : (allSaddles m As ds).Finite := Set.finite_iUnion fun r ↦ (h1 r).1
  obtain ⟨h2, h3⟩ := card_components_le_saddles hd hfin
  refine ⟨h2, h3.trans ?_⟩
  have h4 : (allSaddles m As ds).ncard ≤ ∑ r : R, (highSaddles m (As r) (ds r)).ncard := by
    simpa [allSaddles] using
      Finset.set_ncard_biUnion_le Finset.univ fun r ↦ highSaddles m (As r) (ds r)
  have h5 : ∑ r : R, (highSaddles m (As r) (ds r)).ncard ≤ Fintype.card R * Fintype.card J := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun r _ ↦ (h1 r).2
  omega

theorem card_components_sq [Fintype R] (hm : ∀ i, 0 < m i) (hd : ∀ r i, 0 < ds r i)
    (hA0 : ∀ r, 0 ≤ As r) (hA : ∀ r, 0 < As r ∨ Nonempty J)
    (hR : Fintype.card R ≤ Fintype.card J + 1) :
    Nat.card (ConnectedComponents (sublevel m As ds)) ≤ (Fintype.card J + 1) ^ 2 := by
  refine (card_components_iInter_le hm hd hA0 hA).2.trans ?_
  nlinarith

/-! ### The exact count for one region -/

theorem profile_pole (hd : ∀ i, 0 < d i) (hm : ∀ i, 0 < m i) (i : J) :
    profile m A d (-1 / m i) 0 = 0 := by
  by_contra h
  refine regAt_real.1 (regAt_of_profile_ne_zero hd h) i ?_
  have := (hm i).ne'
  field_simp; ring

/-- The region reaches `-∞` along the real axis when `A > 0`. -/
theorem exists_profile_lt_one (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (hA : 0 < A) (z : ℝ) :
    ∃ x < z, profile m A d x 0 < 1 := by
  -- `f(-t, 0) ≤ exp (-A t) ∏ (1 + mᵢ t) ^ (2 dᵢ)`, and `log (1 + mᵢ t) = o(t)`
  have h1 : ∀ i, Tendsto (fun t : ℝ ↦ d i * Real.log ((1 + m i * t) ^ 2) / t) atTop (𝓝 0) := by
    intro i
    have h2 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
      simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h3 : Tendsto (fun t : ℝ ↦ 1 + m i * t) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (hm i))
    have h4 : Tendsto (fun t : ℝ ↦ (1 + m i * t) / t) atTop (𝓝 (m i)) := by
      have : Tendsto (fun t : ℝ ↦ t⁻¹ + m i) atTop (𝓝 (0 + m i)) :=
        tendsto_inv_atTop_zero.add_const _
      rw [zero_add] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      field_simp
    have h5 := ((h2.comp h3).mul h4).const_mul (2 * d i)
    rw [zero_mul, mul_zero] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have : 0 < 1 + m i * t := by have := hm i; positivity
    simp only [Function.comp, Real.log_pow]
    push_cast; field_simp
  have h2 : Tendsto (fun t : ℝ ↦ ∑ i, d i * Real.log ((1 + m i * t) ^ 2) / t) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ h1 i
  obtain ⟨t, h3, h4, h5⟩ := ((h2.eventually_lt_const hA).and
    ((eventually_gt_atTop 0).and (eventually_gt_atTop (-z)))).exists
  refine ⟨-t, by linarith, ?_⟩
  have hreg : ∀ i, 0 < (1 + m i * t) ^ 2 := fun i ↦ by have := hm i; positivity
  calc profile m A d (-t) 0
      ≤ Real.exp (A * -t) * ∏ i, ((1 + m i * t) ^ 2) ^ d i := by
        unfold profile
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (by positivity) _) fun i _ ↦ ?_
        refine Real.rpow_le_rpow (by positivity) ?_ (hd i).le
        have := mul_pos (hm i) h4
        nlinarith
    _ = Real.exp (A * -t + ∑ i, d i * Real.log ((1 + m i * t) ^ 2)) := by
        rw [Real.exp_add, Real.exp_sum]
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ by rw [Real.rpow_def_of_pos (hreg i), mul_comm]
    _ < 1 := by
        rw [← Finset.sum_div, div_lt_iff₀ h4] at h3
        have h6 := Real.exp_lt_exp.2
          (show A * -t + ∑ i, d i * Real.log ((1 + m i * t) ^ 2) < 0 by linarith)
        rwa [Real.exp_zero] at h6

/-- Left of a critical point the region has a real point. -/
theorem exists_left (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (hA0 : 0 ≤ A) [Nonempty J] {z : ℝ}
    (hz : RegAt m z 0) (hs : slope m A d z = 0) : ∃ x < z, profile m A d x 0 < 1 := by
  rcases hA0.lt_or_eq with hA | rfl
  · exact exists_profile_lt_one hm hd hA z
  · by_contra hcon
    push Not at hcon
    have h1 : ∀ i, 1 + m i * z < 0 := fun i ↦ by
      refine lt_of_le_of_ne ?_ (regAt_real.1 hz i)
      by_contra h2
      have h3 : -1 / m i < z := by rw [div_lt_iff₀ (hm i)]; linarith
      have := hcon _ h3
      rw [profile_pole hd hm] at this
      linarith
    have : slope m 0 d z < 0 := by
      unfold slope
      have := Finset.sum_neg (s := Finset.univ) (fun i _ ↦
        div_neg_of_pos_of_neg (mul_pos (hm i) (hd i)) (h1 i)) Finset.univ_nonempty
      linarith
    linarith

/-- Right of a critical point there is a pole, which lies in the region. -/
theorem exists_right (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (hA0 : 0 ≤ A) [Nonempty J] {z : ℝ}
    (hz : RegAt m z 0) (hs : slope m A d z = 0) : ∃ x > z, profile m A d x 0 < 1 := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ i, 0 < 1 + m i * z := fun i ↦ by
    refine lt_of_le_of_ne ?_ (regAt_real.1 hz i).symm
    by_contra h2
    have h3 : z < -1 / m i := by rw [lt_div_iff₀ (hm i)]; linarith
    have := hcon _ h3
    rw [profile_pole hd hm] at this
    linarith
  have : 0 < slope m A d z := by
    unfold slope
    have := Finset.sum_pos (s := Finset.univ) (fun i _ ↦
      div_pos (mul_pos (hm i) (hd i)) (h1 i)) Finset.univ_nonempty
    linarith
  linarith

/-- The region of a single weight system. -/
abbrev region₁ (m : J → ℝ) (A : ℝ) (d : J → ℝ) : Set ℂ :=
  sublevel m (fun _ : Unit ↦ A) fun _ ↦ d

/-- **Theorem 4.3, sharpened.** The number of components of `{f < 1}` is one more than the number
of saddles at which `f ≥ 1`. In particular the number can only change when a saddle passes
through the critical value `1`. -/
theorem card_components_eq (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (hA0 : 0 ≤ A) [Nonempty J] :
    Nat.card (ConnectedComponents (region₁ m A d)) = (highSaddles m A d).ncard + 1 := by
  classical
  have hall : allSaddles m (fun _ : Unit ↦ A) (fun _ ↦ d) = highSaddles m A d := by
    simp [allSaddles, iUnion_const]
  have hfin0 := (highSaddles_finite_card hm hd hA0 (Or.inr ‹_›)).1
  have hfin : (allSaddles m (fun _ : Unit ↦ A) (fun _ ↦ d)).Finite := by rwa [hall]
  have hd' : ∀ (_ : Unit) i, 0 < d i := fun _ ↦ hd
  obtain ⟨h1, h2⟩ := card_components_le_saddles hd' hfin
  rw [hall] at h2
  refine h2.antisymm ?_
  -- every value `0, …, #saddles` is taken
  have hsurj : ∀ k ≤ (highSaddles m A d).ncard,
      ∃ x : ℝ, profile m A d x 0 < 1 ∧ (highSaddles m A d ∩ Iio x).ncard = k := by
    intro k hk
    set Z := hfin0.toFinset
    have hZ : ∀ s, s ∈ Z ↔ s ∈ highSaddles m A d := fun s ↦ hfin0.mem_toFinset
    have hcard : Z.card = (highSaddles m A d).ncard := (Set.ncard_eq_toFinset_card _ hfin0).symm
    let e := Z.orderEmbOfFin rfl
    have he : ∀ j, e j ∈ highSaddles m A d := fun j ↦ (hZ _).1 (Z.orderEmbOfFin_mem rfl j)
    have hsur : ∀ s ∈ highSaddles m A d, ∃ j, e j = s := fun s hs ↦ by
      have : s ∈ range e := by rw [Finset.range_orderEmbOfFin]; exact (hZ s).2 hs
      exact this
    have hcount : ∀ x : ℝ, (∀ j, e j < x ↔ (j : ℕ) < k) →
        (highSaddles m A d ∩ Iio x).ncard = k := by
      intro x hx
      have h3 : highSaddles m A d ∩ Iio x = e '' {j | (j : ℕ) < k} := by
        ext s
        constructor
        · rintro ⟨h4, h5⟩
          obtain ⟨j, rfl⟩ := hsur s h4
          exact ⟨j, (hx j).1 h5, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨he j, (hx j).2 hj⟩
      rw [h3, Set.ncard_image_of_injective _ e.injective]
      have h4 : {j : Fin Z.card | (j : ℕ) < k} = Fin.castLE (hcard ▸ hk) '' (univ : Set (Fin k)) := by
        ext j
        simp only [mem_ofPred_eq, image_univ, mem_range]
        exact ⟨fun h ↦ ⟨⟨j, h⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩
      rw [h4, Set.ncard_image_of_injective _ (Fin.castLE_injective _)]
      simp [Set.ncard_univ]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · -- to the left of all saddles
      by_cases hZ0 : Z.card = 0
      · obtain ⟨i⟩ := ‹Nonempty J›
        refine ⟨-1 / m i, by rw [profile_pole hd hm]; exact one_pos, hcount _ fun j ↦ ?_⟩
        exact absurd j.2 (by omega)
      · obtain ⟨x, h3, h4⟩ := exists_left hm hd hA0 (he ⟨0, Nat.pos_of_ne_zero hZ0⟩).1
          (he ⟨0, Nat.pos_of_ne_zero hZ0⟩).2.1
        refine ⟨x, h4, hcount _ fun j ↦ iff_of_false (not_lt.2 (h3.le.trans ?_)) (by omega)⟩
        exact e.monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
    · set a : Fin Z.card := ⟨k - 1, by omega⟩
      by_cases hkl : k < Z.card
      · -- between two consecutive saddles there is a pole
        set b : Fin Z.card := ⟨k, hkl⟩
        have hab : e a < e b := e.strictMono (Fin.mk_lt_mk.2 (by omega))
        obtain ⟨i, h3, h4⟩ := exists_pole_between hm hd (Or.inr ‹_›) hab (he a).2.1 (he b).2.1
          (he a).1 (he b).1
        refine ⟨-1 / m i, by rw [profile_pole hd hm]; exact one_pos, hcount _ fun j ↦ ⟨?_, ?_⟩⟩
        · intro h5
          by_contra h6
          exact absurd (e.monotone (show b ≤ j from not_lt.1 h6)) (not_le.2 (h5.trans h4))
        · intro h5
          exact (e.monotone (show j ≤ a from Nat.le_sub_one_of_lt h5)).trans_lt h3
      · -- to the right of all saddles
        obtain ⟨x, h3, h4⟩ := exists_right hm hd hA0 (he a).1 (he a).2.1
        refine ⟨x, h4, hcount _ fun j ↦ iff_of_true ?_ (by omega)⟩
        exact (e.monotone (show j ≤ a from Nat.le_sub_one_of_lt (by omega))).trans_lt h3
  choose! X hX hXc using hsurj
  have hmem : ∀ k ≤ (highSaddles m A d).ncard, (⟨X k, 0⟩ : ℂ) ∈ region₁ m A d :=
    fun k hk _ ↦ hX k hk
  let F : Fin ((highSaddles m A d).ncard + 1) → ConnectedComponents (region₁ m A d) :=
    fun k ↦ ((⟨⟨X k, 0⟩, hmem k (Nat.lt_succ_iff.1 k.2)⟩ : region₁ m A d) :
      ConnectedComponents (region₁ m A d))
  have hF : ∀ k, componentIndex hd' hfin (F k) = k := fun k ↦ by
    change leftCount m (fun _ : Unit ↦ A) (fun _ ↦ d) ⟨X k, 0⟩ = k
    unfold leftCount
    rw [hall]; exact hXc k (Nat.lt_succ_iff.1 k.2)
  have hinj : Function.Injective F := fun a b h ↦ Fin.ext (by rw [← hF a, ← hF b, h])
  simpa using Nat.card_le_card_of_injective F hinj

/-- **Theorem 4.3** for regular time scales: at most `n = |J| + 1` components. -/
theorem card_components_le (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (hA0 : 0 ≤ A) [Nonempty J] :
    Nat.card (ConnectedComponents (region₁ m A d)) ≤ Fintype.card J + 1 := by
  rw [card_components_eq hm hd hA0]
  exact Nat.succ_le_succ (highSaddles_finite_card hm hd hA0 (Or.inr ‹_›)).2

/-! ### Counting the high saddles -/

/-- Two critical points without a pole `-1/mᵢ` between them are equal. -/
theorem eq_of_no_pole (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) [Nonempty J] {x y : ℝ}
    (hx : x ∈ highSaddles m A d) (hy : y ∈ highSaddles m A d)
    (h : ∀ i, (-1 / m i ≤ x ∧ -1 / m i ≤ y) ∨ (x ≤ -1 / m i ∧ y ≤ -1 / m i)) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · obtain ⟨i, h1, h2⟩ := exists_pole_between hm hd (Or.inr ‹_›) hxy hx.2.1 hy.2.1 hx.1 hy.1
    rcases h i with h | h <;> linarith
  · exact hxy
  · obtain ⟨i, h1, h2⟩ := exists_pole_between hm hd (Or.inr ‹_›) hxy hy.2.1 hx.2.1 hy.1 hx.1
    rcases h i with h | h <;> linarith

/-- Every critical point has a pole to its right. -/
theorem exists_pole_right (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (hA0 : 0 ≤ A) [Nonempty J] {z : ℝ}
    (hz : z ∈ highSaddles m A d) : ∃ i, z < -1 / m i := by
  by_contra! h
  have h3 : ∀ i, 0 < 1 + m i * z := fun i ↦ by
    refine lt_of_le_of_ne ?_ (regAt_real.1 hz.1 i).symm
    have := (div_le_iff₀ (hm i)).1 (h i)
    linarith
  have h4 : 0 < ∑ i, m i * d i / (1 + m i * z) := Finset.sum_pos (fun i _ ↦
    div_pos (mul_pos (hm i) (hd i)) (h3 i)) Finset.univ_nonempty
  have h5 := hz.2.1
  unfold slope at h5
  linarith

/-- Without interval lengths (`A = 0`), every critical point has a pole to its left. -/
theorem exists_pole_left (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) [Nonempty J] {z : ℝ}
    (hz : z ∈ highSaddles m 0 d) : ∃ i, -1 / m i < z := by
  by_contra! h
  have h3 : ∀ i, 1 + m i * z < 0 := fun i ↦ by
    refine lt_of_le_of_ne ?_ (regAt_real.1 hz.1 i)
    have := (le_div_iff₀ (hm i)).1 (h i)
    linarith
  have h4 : ∑ i, m i * d i / (1 + m i * z) < 0 := Finset.sum_neg (fun i _ ↦
    div_neg_of_pos_of_neg (mul_pos (hm i) (hd i)) (h3 i)) Finset.univ_nonempty
  have h5 := hz.2.1
  unfold slope at h5
  linarith

/-- Without interval lengths there are fewer saddles than scattered graininesses. -/
theorem highSaddles_card_lt (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) [Nonempty J] :
    (highSaddles m 0 d).ncard + 1 ≤ Fintype.card J := by
  classical
  have h1 : ∀ z ∈ highSaddles m 0 d, ∃ i, z < -1 / m i ∧ ∀ j, z < -1 / m j → -1 / m i ≤ -1 / m j := by
    intro z hz
    obtain ⟨i₀, hi₀⟩ := exists_pole_right hm hd le_rfl hz
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image
      ((Finset.univ : Finset J).filter fun i ↦ z < -1 / m i) (fun i ↦ -1 / m i) ⟨i₀, by simpa⟩
    exact ⟨i, (Finset.mem_filter.1 hi).2, fun j hj ↦ hmin j (by simpa using hj)⟩
  choose! F hF hFmin using h1
  have key : ∀ x ∈ highSaddles m 0 d, ∀ y ∈ highSaddles m 0 d, x < y → F x ≠ F y := by
    intro x hx y hy hxy he
    obtain ⟨i, h2, h3⟩ := exists_pole_between hm hd (Or.inr ‹_›) hxy hx.2.1 hy.2.1 hx.1 hy.1
    have h4 := hFmin x hx i h2
    have h5 := hF y hy
    rw [he] at h4; linarith
  have hinj : InjOn F (highSaddles m 0 d) := by
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    exacts [absurd he (key x hx y hy h), h, absurd he.symm (key y hy x hx h)]
  -- the leftmost pole is never the next pole to the right
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image (Finset.univ : Finset J) (fun i ↦ -1 / m i)
    Finset.univ_nonempty
  have hmaps : MapsTo F (highSaddles m 0 d) (univ \ {i₀}) := by
    refine fun z hz ↦ ⟨mem_univ _, fun h ↦ ?_⟩
    obtain ⟨i, hi⟩ := exists_pole_left hm hd hz
    have h2 := hF z hz
    rw [mem_singleton_iff.1 h] at h2
    linarith [hi₀ i (Finset.mem_univ i)]
  have h2 := Set.ncard_le_ncard_of_injOn F hmaps hinj (Set.toFinite _)
  rw [Set.ncard_sdiff_singleton_of_mem (mem_univ i₀), Set.ncard_univ, Nat.card_eq_fintype_card] at h2
  have := Fintype.card_pos (α := J)
  omega

/-- **Theorem 4.3 for intersections without interval lengths**: at most `1 + |R| (|J| - 1)`
components. -/
theorem card_components_iInter_discrete [Fintype R] [Nonempty J] (hm : ∀ i, 0 < m i)
    (hd : ∀ r i, 0 < ds r i) (hA0 : ∀ r, As r = 0) :
    Nat.card (ConnectedComponents (sublevel m As ds)) ≤
      1 + Fintype.card R * (Fintype.card J - 1) := by
  have hfin : (allSaddles m As ds).Finite := Set.finite_iUnion fun r ↦
    (highSaddles_finite_card hm (hd r) (hA0 r).ge (Or.inr ‹_›)).1
  refine (card_components_le_saddles hd hfin).2.trans ?_
  have h4 : (allSaddles m As ds).ncard ≤ ∑ r : R, (highSaddles m (As r) (ds r)).ncard := by
    simpa [allSaddles] using
      Finset.set_ncard_biUnion_le Finset.univ fun r ↦ highSaddles m (As r) (ds r)
  have h5 : ∑ r : R, (highSaddles m (As r) (ds r)).ncard ≤
      Fintype.card R * (Fintype.card J - 1) := by
    rw [← smul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul Finset.univ _ _ fun r _ ↦ ?_
    rw [hA0 r]; have := highSaddles_card_lt hm (hd r); omega
  omega

end ErgodicPSW
