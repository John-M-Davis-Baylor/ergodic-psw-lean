/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Example32Sequence
import ErgodicPSW.Section4

/-!
# Example 3.2: the intersection is one region with three components

The four regions of Example 3.2 have the weighting patterns `w32 0, …, w32 3`. The region with the
pattern `16 : 1 : 24 : 1`, which belongs to `m₃ = 3`, is contained in the other three. So it is
equal to `S(T)`.

The region has three components. One of them contains `-4`, one contains `-1`, and one has `0` on
its boundary. The component of `-1` is very small, because the weight of the graininess `1` is only
`1/42` of the total.

## Main statements

* `region32_subset`: the region for `m₃ = 3` is contained in the other three.
* `example_3_2_eq`: `S(T) = E(3ℤ)`.
* `example_3_2_components`: `S(T)` has exactly three components.
-/

open Set Filter Topology

namespace ErgodicPSW

open TimeScale PSW

/-- `|1 + tλ|²` in terms of `Re λ` and `|λ|²`. -/
theorem sq_norm_one_add (t : ℝ) (l : ℂ) :
    ‖1 + (t : ℂ) * l‖ ^ 2 = 1 + (2 * t * l.re + t ^ 2 * ‖l‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp; ring

/-- `(1 + e)ⁿ ≤ exp (n e)`. -/
theorem one_add_pow_le_exp {e : ℝ} (h : 0 ≤ 1 + e) (n : ℕ) : (1 + e) ^ n ≤ Real.exp (n * e) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ h (by linarith [Real.add_one_le_exp e]) n

/-- The estimate for the weighting pattern `64 : 1 : 24 : 4` if `|1 + 3λ| ≥ 1`. Here `x = Re λ` and
`r = |λ|²`. -/
theorem quarter_five_le {x r : ℝ} (hxr : x ^ 2 ≤ r) (hC : 0 ≤ 6 * x + 9 * r)
    (hB0 : 0 ≤ 1 + (2 * x + r))
    (hBC : (1 + (2 * x + r)) * (1 + (6 * x + 9 * r)) ^ 24 < 1) :
    (1 + (x / 2 + r / 16)) ^ 16 * (1 + (10 * x + 25 * r)) ≤ 1 := by
  set h := 6 * x + 9 * r with hh
  have hr : r = (h - 6 * x) / 9 := by rw [hh]; ring
  have h1 : 1 + 24 * h ≤ (1 + h) ^ 24 := by
    have := one_add_mul_le_pow (a := h) (by linarith) 24
    exact_mod_cast this
  have h2 : (1 + (2 * x + r)) * (1 + 24 * h) < 1 :=
    (mul_le_mul_of_nonneg_left h1 hB0).trans_lt hBC
  have h3 : 2 * x + r < 0 := by
    by_contra! h3
    exact absurd hBC (not_lt.2 (one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_pow₀ (by linarith))))
  clear hBC h1
  have hx : x < 0 := by nlinarith [sq_nonneg x]
  have hx2 : -2 < x := by nlinarith
  have hA0 : 0 ≤ 1 + (x / 2 + r / 16) := by nlinarith
  rcases le_or_gt (-(1 / 2)) x with h4 | h4
  · -- small `|λ|`
    have h5 : h * 8 ≤ -(4 / 3) * x := by
      rw [hr] at h2
      nlinarith [mul_nonneg hC (by linarith : 0 ≤ x + 1 / 2), mul_nonneg hC hC]
    have h6 := one_add_pow_le_exp hA0 16
    have h7 : 1 + (10 * x + 25 * r) ≤ Real.exp (10 * x + 25 * r) := by
      linarith [Real.add_one_le_exp (10 * x + 25 * r)]
    have h8 : 0 ≤ 1 + (10 * x + 25 * r) := by nlinarith [sq_nonneg (1 + 5 * x)]
    calc _ ≤ Real.exp ((16 : ℕ) * (x / 2 + r / 16)) * Real.exp (10 * x + 25 * r) :=
          mul_le_mul h6 h7 h8 (Real.exp_pos _).le
      _ = Real.exp ((16 : ℕ) * (x / 2 + r / 16) + (10 * x + 25 * r)) := (Real.exp_add _ _).symm
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff, hr]; push_cast; linarith
  · -- `|1 + λ| < 1` and `Re λ < -1/2`
    set w := -x - 1 / 2 with hw
    have h5 : 1 + (x / 2 + r / 16) ≤ 13 / 16 * (1 + -(6 / 13) * w) := by rw [hw]; linarith
    have h6 : 1 + (10 * x + 25 * r) ≤ 21 + 40 * w := by rw [hw]; linarith
    have h7 : 0 ≤ 1 + -(6 / 13) * w := by linarith
    have h8 : (1 + -(6 / 13) * w) ^ 16 * (1 + 96 / 13 * w) ≤ 1 := by
      have h9 := one_add_pow_le_exp h7 16
      have h10 : 1 + 96 / 13 * w ≤ Real.exp (96 / 13 * w) := by
        linarith [Real.add_one_le_exp (96 / 13 * w)]
      calc _ ≤ Real.exp ((16 : ℕ) * (-(6 / 13) * w)) * Real.exp (96 / 13 * w) :=
            mul_le_mul h9 h10 (by linarith) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, Real.exp_eq_one_iff]; push_cast; ring
    have hw0 : 0 ≤ w := by linarith
    calc _ ≤ (13 / 16 * (1 + -(6 / 13) * w)) ^ 16 * (21 + 40 * w) :=
          mul_le_mul (pow_le_pow_left₀ hA0 h5 16) h6 (by nlinarith [sq_nonneg (1 + 5 * x)])
            (by positivity)
      _ = (1 + -(6 / 13) * w) ^ 16 * ((13 / 16) ^ 16 * (21 + 40 * w)) := by rw [mul_pow]; ring
      _ ≤ (1 + -(6 / 13) * w) ^ 16 * (1 + 96 / 13 * w) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : ((13 : ℝ) / 16) ^ 16 ≤ 1 / 27 := by norm_num
          nlinarith
      _ ≤ 1 := h8

/-- The left-hand side of (2.7) for Example 3.2. -/
noncomputable def lhs32 (a b c d : ℕ) (l : ℂ) : ℝ :=
  ‖1 + 1 / 4 * l‖ ^ a * ‖1 + l‖ ^ b * ‖1 + 3 * l‖ ^ c * ‖1 + 5 * l‖ ^ d

theorem lhs32_nonneg (a b c d : ℕ) (l : ℂ) : 0 ≤ lhs32 a b c d l := by unfold lhs32; positivity

theorem lhs32_sq (a b c d : ℕ) (l : ℂ) : lhs32 a b c d l ^ 2 =
    (1 + (l.re / 2 + ‖l‖ ^ 2 / 16)) ^ a * (1 + (2 * l.re + ‖l‖ ^ 2)) ^ b *
      (1 + (6 * l.re + 9 * ‖l‖ ^ 2)) ^ c * (1 + (10 * l.re + 25 * ‖l‖ ^ 2)) ^ d := by
  have h1 := sq_norm_one_add (1 / 4) l
  have h2 := sq_norm_one_add 1 l
  have h3 := sq_norm_one_add 3 l
  have h4 := sq_norm_one_add 5 l
  push_cast at h1 h2 h3 h4
  rw [one_mul] at h2
  unfold lhs32
  rw [mul_pow, mul_pow, mul_pow, pow_right_comm, pow_right_comm _ b, pow_right_comm _ c,
    pow_right_comm _ d, h1, h2, h3, h4]
  congr 1
  · congr 1
    · congr 1
      · congr 1; ring
      · congr 1; ring
    · congr 1; ring
  · congr 1; ring

theorem one_add_nonneg (t : ℝ) (l : ℂ) : 0 ≤ 1 + (2 * t * l.re + t ^ 2 * ‖l‖ ^ 2) := by
  rw [← sq_norm_one_add]; positivity

set_option maxRecDepth 4000 in
/-- If the region for `16 : 1 : 24 : 1` contains `λ`, so do the other three regions. -/
theorem region32_subset {l : ℂ} (h : lhs32 16 1 24 1 l < 1) :
    lhs32 64 1 24 4 l < 1 ∧ lhs32 16 1 6 1 l < 1 ∧ lhs32 64 1 24 1 l < 1 := by
  have hsq : ∀ a b c d, lhs32 a b c d l < 1 ↔ lhs32 a b c d l ^ 2 < 1 := fun a b c d ↦
    (sq_lt_one_iff₀ (lhs32_nonneg _ _ _ _ _)).symm
  have hA0 : 0 ≤ 1 + (l.re / 2 + ‖l‖ ^ 2 / 16) :=
    (one_add_nonneg (1 / 4) l).trans_eq (by ring)
  have hB0 : 0 ≤ 1 + (2 * l.re + ‖l‖ ^ 2) := (one_add_nonneg 1 l).trans_eq (by ring)
  have hC0 : 0 ≤ 1 + (6 * l.re + 9 * ‖l‖ ^ 2) := (one_add_nonneg 3 l).trans_eq (by ring)
  have hD0 : 0 ≤ 1 + (10 * l.re + 25 * ‖l‖ ^ 2) := (one_add_nonneg 5 l).trans_eq (by ring)
  have hxr : l.re ^ 2 ≤ ‖l‖ ^ 2 := by
    rw [← sq_abs l.re]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm l) 2
  rw [hsq, lhs32_sq] at h
  rw [hsq, hsq, hsq, lhs32_sq, lhs32_sq, lhs32_sq]
  generalize l.re = x at *
  generalize ‖l‖ ^ 2 = r at *
  have hr0 : 0 ≤ r := (sq_nonneg x).trans hxr
  have hx : x / 2 + r / 16 < 0 := by
    by_contra! hx
    refine absurd h (not_lt.2 ?_)
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ?_ ?_) ?_) ?_ <;>
      exact one_le_pow₀ (by clear h; linarith)
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + (x / 2 + r / 16) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + (2 * x + r) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + (6 * x + 9 * r) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + (10 * x + 25 * r) := ⟨_, rfl⟩
  rw [← hA, ← hB, ← hC, ← hD] at h ⊢
  rw [← hA] at hA0
  rw [← hB] at hB0
  rw [← hC] at hC0
  rw [← hD] at hD0
  have hA1 : A ≤ 1 := by clear h; linarith
  have h64 : A ^ 64 * B ^ 1 * C ^ 24 * D ^ 1 < 1 := by
    refine lt_of_le_of_lt ?_ h
    gcongr ?_ * _ * _ * _
    exact pow_le_pow_of_le_one hA0 hA1 (by norm_num)
  have hexp : ∀ a c d : ℕ, C < 1 → (a * (x / 2 + r / 16) + (1 : ℕ) * (2 * x + r) +
      c * (6 * x + 9 * r) + d * (10 * x + 25 * r) < 0) → A ^ a * B ^ 1 * C ^ c * D ^ d < 1 := by
    intro a c d _ h1
    refine lt_of_le_of_lt ?_ (Real.exp_lt_one_iff.2 h1)
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    have e1 := one_add_pow_le_exp (hA0.trans_eq hA) a
    have e2 := one_add_pow_le_exp (hB0.trans_eq hB) 1
    have e3 := one_add_pow_le_exp (hC0.trans_eq hC) c
    have e4 := one_add_pow_le_exp (hD0.trans_eq hD) d
    rw [← hA] at e1
    rw [← hB] at e2
    rw [← hC] at e3
    rw [← hD] at e4
    gcongr
  refine ⟨?_, ?_, h64⟩
  · -- the pattern `64 : 1 : 24 : 4`
    rcases lt_or_ge C 1 with h1 | h1
    · exact hexp 64 24 4 h1 (by clear h h64; push_cast; linarith)
    rcases lt_or_ge (B * C ^ 24) 1 with h2 | h2
    · have h3 : A ^ 16 * D ≤ 1 := by
        have h4 : 0 ≤ 6 * x + 9 * r := by clear h h64 h2; linarith
        rw [hB, hC] at h2
        rw [hA, hD]
        exact quarter_five_le hxr h4 (hB0.trans_eq hB) h2
      calc A ^ 64 * B ^ 1 * C ^ 24 * D ^ 4
          = (A ^ 16 * B ^ 1 * C ^ 24 * D ^ 1) * (A ^ 16 * D) ^ 3 := by ring
        _ ≤ (A ^ 16 * B ^ 1 * C ^ 24 * D ^ 1) * 1 := by
            refine mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) h3) (by positivity)
        _ < 1 := by rwa [mul_one]
    · calc A ^ 64 * B ^ 1 * C ^ 24 * D ^ 4
          ≤ A ^ 64 * B ^ 1 * C ^ 24 * D ^ 4 * (B * C ^ 24) ^ 3 :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ h2)
        _ = (A ^ 16 * B ^ 1 * C ^ 24 * D ^ 1) ^ 4 := by ring
        _ < 1 := pow_lt_one₀ (by positivity) h (by norm_num)
  · -- the pattern `16 : 1 : 6 : 1`
    rcases lt_or_ge C 1 with h1 | h1
    · exact hexp 16 6 1 h1 (by clear h h64; push_cast; linarith)
    · refine lt_of_le_of_lt ?_ h
      gcongr ?_ * ?_ * ?_ * ?_
      exact pow_le_pow_right₀ h1 (by norm_num)

set_option maxRecDepth 4000 in
/-- **Example 3.2.** The intersection of the four regions is the region for `m₃ = 3`. -/
theorem iInter_region32 : (⋂ r, {l : ℂ | ‖1 + 1 / 4 * l‖ ^ w32 r 0 * ‖1 + l‖ ^ w32 r 1 *
    ‖1 + 3 * l‖ ^ w32 r 2 * ‖1 + 5 * l‖ ^ w32 r 3 < 1}) = {l | lhs32 16 1 24 1 l < 1} := by
  ext l
  rw [mem_iInter]
  constructor
  · exact fun h ↦ h 2
  · intro h r
    obtain ⟨h1, h2, h3⟩ := region32_subset h
    fin_cases r
    exacts [h1, h2, h, h3]

/-- **Example 3.2**: `S(T)` is the region for `m₃ = 3`, with weighting pattern `16 : 1 : 24 : 1`. -/
theorem example_3_2_eq {T : TimeScale} (D : Decomposition T)
    (hstar : ∀ n, D.star n = false) (h : Formula32 fun n ↦ D.s (n - 1)) :
    S T = {l | ‖1 + 1 / 4 * l‖ ^ 16 * ‖1 + l‖ * ‖1 + 3 * l‖ ^ 24 * ‖1 + 5 * l‖ < 1} := by
  rw [example_3_2_sequence D hstar h, iInter_region32]
  simp only [lhs32, pow_one]

/-! ### The number of components -/

/-- The graininesses. -/
noncomputable def gr32 : Fin 4 → ℝ := ![1 / 4, 1, 3, 5]

/-- The weights for `m₃ = 3`. -/
def wt32 : Fin 4 → ℝ := ![16, 1, 24, 1]

theorem gr32_pos (i : Fin 4) : 0 < gr32 i := by fin_cases i <;> simp [gr32]

theorem wt32_pos (i : Fin 4) : 0 < wt32 i := by fin_cases i <;> simp [wt32]

theorem profile32 (x y : ℝ) : profile gr32 0 wt32 x y = lhs32 16 1 24 1 ⟨x, y⟩ ^ 2 := by
  have h : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]; ring
  rw [lhs32_sq, h]
  have e1 : ∀ u : ℝ, u ^ (16 : ℝ) = u ^ 16 := fun u ↦ by exact_mod_cast Real.rpow_natCast u 16
  have e2 : ∀ u : ℝ, u ^ (24 : ℝ) = u ^ 24 := fun u ↦ by exact_mod_cast Real.rpow_natCast u 24
  simp only [profile, gr32, wt32, Fin.prod_univ_four, zero_mul, Real.exp_zero, one_mul,
    Matrix.cons_val, Real.rpow_one, e1, e2, pow_one]
  congr 1
  · congr 1
    · congr 1
      · congr 1; ring
      · ring
    · congr 1; ring
  · ring

theorem region32_eq_sublevel : {l | lhs32 16 1 24 1 l < 1} = region₁ gr32 0 wt32 := by
  ext l
  simp only [mem_ofPred_eq, mem_sublevel, forall_const, profile32]
  exact (sq_lt_one_iff₀ (lhs32_nonneg _ _ _ _ _)).symm

theorem profile32_real (x : ℝ) : profile gr32 0 wt32 x 0 =
    ((1 + x / 4) ^ 16 * (1 + x) * (1 + 3 * x) ^ 24 * (1 + 5 * x)) ^ 2 := by
  have h : ‖(⟨x, 0⟩ : ℂ)‖ ^ 2 = x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]; ring
  rw [profile32, lhs32_sq, h, mul_pow, mul_pow, mul_pow, pow_right_comm, pow_right_comm _ 24, pow_one,
    pow_one]
  congr 1
  · congr 1
    · congr 1
      · congr 1; ring
      · ring
    · congr 1; ring
  · ring

/-- The high saddles lie between `-4` and `-1/3`, and none of them is `-1`. -/
theorem highSaddles32_mem {z : ℝ} (hz : z ∈ highSaddles gr32 0 wt32) :
    -4 < z ∧ z < -1 / 3 ∧ z ≠ -1 := by
  obtain ⟨i, hi⟩ := exists_pole_left gr32_pos wt32_pos hz
  obtain ⟨j, hj⟩ := exists_pole_right gr32_pos wt32_pos le_rfl hz
  have h1 : -4 ≤ -1 / gr32 i := by fin_cases i <;> simp [gr32] <;> norm_num
  have h2 : -1 / gr32 j ≤ 0 := by fin_cases j <;> simp [gr32] <;> norm_num
  refine ⟨by linarith, ?_, ?_⟩
  · by_contra! h3
    have h4 := hz.2.2
    rw [profile32_real, one_le_sq_iff_one_le_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow] at h4
    refine absurd h4 (not_le.2 ?_)
    have a1 : |1 + z / 4| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have a2 : |1 + z| < 1 := by rw [abs_lt]; constructor <;> linarith
    have a3 : |1 + 3 * z| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have a4 : |1 + 5 * z| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |1 + z / 4| ^ 16 * |1 + z| * |1 + 3 * z| ^ 24 * |1 + 5 * z|
        ≤ 1 * |1 + z| * 1 * 1 := by
          gcongr
          · exact pow_le_one₀ (abs_nonneg _) a1
          · exact pow_le_one₀ (abs_nonneg _) a3
      _ < 1 := by linarith
  · rintro rfl
    exact regAt_real.1 hz.1 1 (by simp [gr32])

theorem highSaddles32_ncard : (highSaddles gr32 0 wt32).ncard = 2 := by
  have hp := fun i ↦ (profile_pole (A := 0) wt32_pos gr32_pos i).trans_lt one_pos
  have p0 : -1 / gr32 0 = -4 := by simp [gr32]
  have p1 : -1 / gr32 1 = -1 := by simp [gr32]
  have p2 : -1 / gr32 2 = -1 / 3 := by simp [gr32]
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  rw [p0] at h0; rw [p1] at h1; rw [p2] at h2
  obtain ⟨u, hu, hu1, hu2⟩ := exists_highSaddle wt32_pos h0 h1 (y := -3) (by norm_num)
    (by norm_num) (by rw [profile32_real]; norm_num)
  obtain ⟨v, hv, hv1, hv2⟩ := exists_highSaddle wt32_pos h1 h2 (y := -(9 / 10)) (by norm_num)
    (by norm_num) (by rw [profile32_real]; norm_num)
  have hpole : ∀ i, -1 / gr32 i = -4 ∨ -1 / gr32 i = -1 ∨ -1 / 3 ≤ -1 / gr32 i := by
    intro i
    fin_cases i
    · exact Or.inl p0
    · exact Or.inr (Or.inl p1)
    · exact Or.inr (Or.inr p2.ge)
    · exact Or.inr (Or.inr (by simp [gr32]; norm_num))
  refine ncard_eq_two.2 ⟨u, v, (hu2.trans hv1).ne, Subset.antisymm (fun z hz ↦ ?_) ?_⟩
  · obtain ⟨h3, h4, h5⟩ := highSaddles32_mem hz
    rcases lt_or_gt_of_ne h5 with h6 | h6
    · refine Or.inl (eq_of_no_pole gr32_pos wt32_pos hz hu fun i ↦ ?_)
      rcases hpole i with h | h | h
      · left; constructor <;> linarith
      · right; constructor <;> linarith
      · right; constructor <;> linarith
    · refine Or.inr (eq_of_no_pole gr32_pos wt32_pos hz hv fun i ↦ ?_)
      rcases hpole i with h | h | h
      · left; constructor <;> linarith
      · left; constructor <;> linarith
      · right; constructor <;> linarith
  · rintro z (rfl | rfl) <;> assumption

/-- **Example 3.2.** `S(T)` has exactly three components. -/
theorem example_3_2_components {T : TimeScale} (D : Decomposition T)
    (hstar : ∀ n, D.star n = false) (h : Formula32 fun n ↦ D.s (n - 1)) :
    Nat.card (ConnectedComponents (S T)) = 3 := by
  rw [example_3_2_sequence D hstar h, iInter_region32, region32_eq_sublevel,
    card_components_eq gr32_pos wt32_pos le_rfl, highSaddles32_ncard]

/-- The points `-4` and `-1` belong to `S(T)`, and `-3` and `-9/10` do not. So the three components
contain `-4`, `-1`, and the points of `S(T)` to the right of `-9/10`. -/
theorem example_3_2_points {T : TimeScale} (D : Decomposition T)
    (hstar : ∀ n, D.star n = false) (h : Formula32 fun n ↦ D.s (n - 1)) :
    (-4 : ℂ) ∈ S T ∧ (-1 : ℂ) ∈ S T ∧ (-(1 / 3) : ℂ) ∈ S T ∧
      ∀ l ∈ S T, l.re ≠ -3 ∧ l.re ≠ -(9 / 10) := by
  rw [example_3_2_sequence D hstar h, iInter_region32]
  refine ⟨by simp [lhs32], by simp [lhs32], by simp [lhs32], fun l hl ↦ ?_⟩
  rw [region32_eq_sublevel] at hl
  have h1 := (profile_mono wt32_pos (m := gr32) (A := 0) l.re (y := 0) (y' := l.im)
    (by simp)).trans_lt (hl ())
  constructor <;> intro h2 <;> rw [h2, profile32_real] at h1 <;> norm_num at h1

end ErgodicPSW
