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
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun i _ ↦ ?_) (Real.exp_pos _).le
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
    refine HasDerivAt.add (by simpa using (hasDerivAt_id x).const_mul A)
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
    · simp [slope] at hx; linarith
    · exact h.elim hA.some
  by_contra hcon
  push Not at hcon
  have hlt : slope m A d y < slope m A d x := by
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
        rw [div_eq_mul_one_div, div_eq_mul_one_div _ (1 + m i * x)]
        gcongr
      · exact div_lt_div_of_pos_left hw h2 h1
    linarith
  linarith

/-- A gap on the real axis between two points of the region contains a saddle at level `≥ 1`. -/
theorem exists_highSaddle (hd : ∀ i, 0 < d i) {a b y : ℝ} (ha : profile m A d a 0 < 1)
    (hb : profile m A d b 0 < 1) (hay : a ≤ y) (hyb : y ≤ b) (hy : 1 ≤ profile m A d y 0) :
    ∃ z ∈ highSaddles m A d, a < z ∧ z < b := by
  have hc : Continuous fun x ↦ profile m A d x 0 :=
    (continuous_profile hd).comp (Continuous.prodMk_left 0)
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

end ErgodicPSW
