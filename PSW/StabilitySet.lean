/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import PSW.Stability
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Pötzsche–Siegmund–Wirth, §3: the set of exponential stability

## Main definitions

* `PSW.avgGrowth T λ t₀ t = (t - t₀)⁻¹ ∫_{t₀}^t (ℜ̊ λ)(s) Δs`.
* `PSW.gamma T λ t₀ : EReal`: `γ(λ) = limsup_{t → ∞} avgGrowth T λ t₀ t` (Proposition 3.1(i)).
* `PSW.SC T`, `PSW.SR T`, `PSW.S T`: Definition 3.2.

## Main statements

* `PSW.isExpStable_scalar_iff` (**Proposition 3.1**).
* Remark 3.3: `PSW.SC_subset_re_neg`, `PSW.SR_subset_re_neg`, `PSW.SC_conj`,
  `PSW.segment_subset_S`, `PSW.SC_mem_nhds`, `PSW.SR_countable`.
* Lemma 3.4(a), (b): `PSW.gamma_eq_of_tendsto`, `PSW.gamma_eq_of_windows`.

## Formalization note (Definition 3.2)

The paper defines `S_C(T)` with an arbitrary `t₀ ∈ T` and the convention `log 0 = -∞`. Read
literally, any `λ = -1/μ(t)` with `t ≥ t₀` then has `γ(λ) = -∞` for that `t₀` but not for a later
`t₀`, contradicting Remark 3.3(i) (independence of `t₀`). We therefore put in `S_C(T)` exactly
the `λ` that are regressive on some tail `[t₀, ∞)_T` and have `γ(λ) < 0` there; the non-regressive
behavior is carried entirely by `S_R(T)`. With this reading Proposition 3.1 says
`x^Δ = λ x` is exponentially stable iff `λ ∈ S(T)`, and Remark 3.3(i) is `PSW.gamma_indep`.
-/

open Set Filter Topology

namespace PSW

open TimeScale BPCh5

variable {T : TimeScale}

/-- `(t - t₀)⁻¹ ∫_{t₀}^t (ℜ̊ λ)(s) Δs`. -/
noncomputable def avgGrowth (T : TimeScale) (l : ℂ) (t₀ t : ℝ) : ℝ :=
  (t - t₀)⁻¹ * T.deltaIntegral (hilgerRealPart T (fun _ ↦ l)) t₀ t

/-- `γ(λ)` of Proposition 3.1(i), with base point `t₀`. -/
noncomputable def gamma (T : TimeScale) (l : ℂ) (t₀ : ℝ) : EReal :=
  limsup (fun t ↦ (avgGrowth T l t₀ t : EReal)) (atTopT T)

/-- `λ` is regressive on `[t₀, ∞)_T`. -/
def RegressiveFrom (T : TimeScale) (l : ℂ) (t₀ : ℝ) : Prop :=
  ∀ t ∈ T, t₀ ≤ t → 1 + (T.μ t : ℂ) * l ≠ 0

/-- **Definition 3.2**, the set `S_C(T)` (see the formalization note above). -/
def SC (T : TimeScale) : Set ℂ :=
  {l | ∃ t₀ ∈ T, RegressiveFrom T l t₀ ∧ gamma T l t₀ < 0}

/-- **Definition 3.2**, the set `S_R(T)`: real `λ` with `1 + μ(t) λ = 0` for arbitrarily large
`t ∈ T`. -/
def SR (T : TimeScale) : Set ℂ :=
  {l | l.im = 0 ∧ ∀ r : ℝ, ∃ t ∈ T, r < t ∧ 1 + (T.μ t : ℂ) * l = 0}

/-- **Definition 3.2**, the set of exponential stability `S(T) = S_C(T) ∪ S_R(T)`. -/
def S (T : TimeScale) : Set ℂ := SC T ∪ SR T

/-- `γ(λ) < 0` iff the averages are eventually below some `-α < 0`. -/
theorem gamma_neg_iff {l : ℂ} {t₀ : ℝ} :
    gamma T l t₀ < 0 ↔ ∃ α > 0, ∀ᶠ t in atTopT T, avgGrowth T l t₀ t ≤ -α := by
  constructor
  · intro h
    obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.mp h
    have hev := eventually_lt_of_limsup_lt hb1 (by isBoundedDefault)
    refine ⟨-b, by
      have : (b : EReal) < 0 := hb2
      exact neg_pos.mpr (EReal.coe_lt_coe_iff.mp (by simpa using this)), ?_⟩
    filter_upwards [hev] with t ht
    rw [neg_neg]; exact (EReal.coe_lt_coe_iff.mp ht).le
  · rintro ⟨α, hα, hev⟩
    refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) ?_) (show ((-α : ℝ) : EReal) < 0
      from EReal.coe_lt_coe_iff.mpr (by linarith))
    filter_upwards [hev] with t ht
    exact EReal.coe_le_coe_iff.mpr ht

theorem eventually_atTopT_iff {P : ℝ → Prop} :
    (∀ᶠ t in atTopT T, P t) ↔ ∃ R, ∀ t ∈ T, R ≤ t → P t := by
  rw [atTopT, eventually_inf_principal, eventually_atTop]
  exact ⟨fun ⟨R, h⟩ ↦ ⟨R, fun t ht hRt ↦ h t hRt ht⟩, fun ⟨R, h⟩ ↦ ⟨R, fun t hRt ht ↦ h t ht hRt⟩⟩

/-- An exponential bound for large `t` and continuity give a bound on all of `[t₀, ∞)_T`. -/
theorem exists_const_of_eventually {φ : ℝ → ℂ} {t₀ α R C : ℝ} (hφ : ContinuousOn φ (T : Set ℝ))
    (hα : 0 ≤ α) (hev : ∀ t ∈ T, R ≤ t → ‖φ t‖ ≤ C * Real.exp (-α * (t - t₀))) :
    ∃ K ≥ 1, ∀ t ∈ T, t₀ ≤ t → ‖φ t‖ ≤ K * Real.exp (-α * (t - t₀)) := by
  have hS : IsCompact ((T : Set ℝ) ∩ Icc t₀ R) := isCompact_Icc.inter_left T.isClosed
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (hφ.mono inter_subset_left)
  set M' := max M 0
  refine ⟨max 1 (max C (M' * Real.exp (α * (R - t₀)))), le_max_left _ _, fun t ht ht₀t ↦ ?_⟩
  have he : 0 < Real.exp (-α * (t - t₀)) := Real.exp_pos _
  rcases le_or_gt R t with hRt | htR
  · calc ‖φ t‖ ≤ C * Real.exp (-α * (t - t₀)) := hev t ht hRt
      _ ≤ _ := by gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
  · have h1 : ‖φ t‖ ≤ M' := (hM t ⟨ht, ht₀t, htR.le⟩).trans (le_max_left _ _)
    have h2 : 1 ≤ Real.exp (α * (R - t₀)) * Real.exp (-α * (t - t₀)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc ‖φ t‖ ≤ M' := h1
      _ ≤ M' * (Real.exp (α * (R - t₀)) * Real.exp (-α * (t - t₀))) :=
          le_mul_of_one_le_right (le_max_right _ _) h2
      _ = M' * Real.exp (α * (R - t₀)) * Real.exp (-α * (t - t₀)) := by ring
      _ ≤ _ := by gcongr; exact (le_max_right _ _).trans (le_max_right _ _)

/-- **Proposition 3.1.** On a time scale unbounded above, `x^Δ = λ x` is exponentially stable iff
`λ ∈ S(T)`, i.e. `γ(λ) < 0` (on a regressive tail) or `1 + μ(t) λ = 0` infinitely often. -/
theorem isExpStable_scalar_iff (hT : UnboundedAbove T) (l : ℂ) :
    IsExpStable T (fun _ ↦ scalarOp l) ↔ l ∈ S T := by
  have hA : T.IsRdContinuous (fun _ : ℝ ↦ scalarOp l) := isRdContinuous_const T _
  have hl : T.IsRdContinuous (fun _ : ℝ ↦ l) := isRdContinuous_const T _
  -- `∫_{t₁}^t ℜ̊λ = (t - t₁) · avgGrowth`
  have hI : ∀ t₁ t : ℝ, t₁ < t → T.deltaIntegral (hilgerRealPart T (fun _ ↦ l)) t₁ t =
      (t - t₁) * avgGrowth T l t₁ t := fun t₁ t h ↦ by
    unfold avgGrowth; field_simp [(sub_pos.mpr h).ne']
  constructor
  · rintro ⟨α, hα, hst⟩
    by_cases hz : ∀ r : ℝ, ∃ t ∈ T, r < t ∧ 1 + (T.μ t : ℂ) * l = 0
    · right
      refine ⟨?_, hz⟩
      obtain ⟨t, -, -, h⟩ := hz 0
      have hμ : T.μ t ≠ 0 := by intro h0; simp [h0] at h
      have him := congrArg Complex.im h
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, zero_add, Complex.zero_im] at him
      exact (mul_eq_zero.mp him).resolve_left hμ
    · left
      push Not at hz
      obtain ⟨r, hr⟩ := hz
      obtain ⟨t₁, ht₁, hrt₁⟩ := hT r
      have hreg : RegressiveFrom T l t₁ := fun t ht h ↦ hr t ht (hrt₁.trans_le h)
      refine ⟨t₁, ht₁, hreg, gamma_neg_iff.mpr ⟨α / 2, by positivity, ?_⟩⟩
      obtain ⟨K, hK, hb⟩ := hst t₁ ht₁
      have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
      rw [eventually_atTopT_iff]
      refine ⟨t₁ + 2 * Real.log K / α + 1, fun t ht hRt ↦ ?_⟩
      have hd : 2 * Real.log K / α < t - t₁ := by linarith
      have hpos : 0 < t - t₁ := lt_of_le_of_lt (by positivity) hd
      have h1 := hb t ht (by linarith) 1
      rw [transition_scalarOp_of_tail ht₁ hreg ht (by linarith), norm_mul, norm_deltaExp hl ht ht₁,
        norm_one, mul_one, mul_one, hI t₁ t (by linarith)] at h1
      have h2 : (t - t₁) * avgGrowth T l t₁ t ≤ Real.log K - α * (t - t₁) := by
        have := Real.log_le_log (Real.exp_pos _) h1
        rwa [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
          neg_mul] at this
      have h3 := (div_lt_iff₀ hα).mp hd
      by_contra hcon
      push Not at hcon
      nlinarith
  · rintro (⟨t₁, ht₁, hreg, hγ⟩ | ⟨-, hz⟩)
    · obtain ⟨α, hα, hev⟩ := gamma_neg_iff.mp hγ
      obtain ⟨R, hR⟩ := eventually_atTopT_iff.mp hev
      refine ⟨α, hα, fun t₀ ht₀ ↦ ?_⟩
      set t₂ := max t₀ t₁ with ht₂def
      have ht₂ : t₂ ∈ T := by
        rcases max_choice t₀ t₁ with h | h <;> simp only [ht₂def, h] <;> assumption
      have hreg₂ : ∀ s ∈ T, t₂ ≤ s → 1 + (T.μ s : ℂ) * l ≠ 0 :=
        fun s hs h ↦ hreg s hs ((le_max_right _ _).trans h)
      set c := transition T (fun _ ↦ scalarOp l) t₂ t₀ 1
      have hev' : ∀ t ∈ T, max R (t₂ + 1) ≤ t → ‖transition T (fun _ ↦ scalarOp l) t t₀ 1‖ ≤
          ‖c‖ / ‖T.deltaExp (fun _ ↦ l) t₂ t₁‖ * Real.exp (α * (t₁ - t₀)) *
            Real.exp (-α * (t - t₀)) := by
        intro t ht hRt
        have ht₂t : t₂ < t := by linarith [le_max_right R (t₂ + 1)]
        have ht₁t : t₁ < t := lt_of_le_of_lt (le_max_right _ _) ht₂t
        have hcomp := transition_comp hA ht₀ ht₂ ht (le_max_left _ _) ht₂t.le 1
        rw [transition_scalarOp_eq_mul ht₂ ht ht₂t.le,
          transition_scalarOp_of_tail ht₂ hreg₂ ht ht₂t.le, mul_one] at hcomp
        have hmul := T.deltaExp_mul_deltaExp hl ht ht₂ ht₁
        have hne : T.deltaExp (fun _ ↦ l) t₂ t₁ ≠ 0 := T.deltaExp_ne_zero _ _ _
        have he : ‖T.deltaExp (fun _ ↦ l) t t₂‖ =
            ‖T.deltaExp (fun _ ↦ l) t t₁‖ / ‖T.deltaExp (fun _ ↦ l) t₂ t₁‖ := by
          rw [← hmul, norm_mul, mul_div_assoc, div_self (norm_ne_zero_iff.mpr hne), mul_one]
        have hb1 : ‖T.deltaExp (fun _ ↦ l) t t₁‖ ≤ Real.exp (-α * (t - t₁)) := by
          rw [norm_deltaExp hl ht ht₁, hI t₁ t ht₁t]
          apply Real.exp_le_exp.mpr
          have := hR t ht (le_of_max_le_left hRt)
          nlinarith [sub_pos.mpr ht₁t]
        rw [← hcomp, norm_mul, he]
        have hpos : 0 < ‖T.deltaExp (fun _ ↦ l) t₂ t₁‖ := norm_pos_iff.mpr hne
        calc ‖T.deltaExp (fun _ ↦ l) t t₁‖ / ‖T.deltaExp (fun _ ↦ l) t₂ t₁‖ * ‖c‖
            ≤ Real.exp (-α * (t - t₁)) / ‖T.deltaExp (fun _ ↦ l) t₂ t₁‖ * ‖c‖ := by gcongr
          _ = ‖c‖ / ‖T.deltaExp (fun _ ↦ l) t₂ t₁‖ * Real.exp (α * (t₁ - t₀)) *
                Real.exp (-α * (t - t₀)) := by
            rw [show -α * (t - t₁) = α * (t₁ - t₀) + -α * (t - t₀) by ring, Real.exp_add]
            ring
      obtain ⟨K, hK, hKb⟩ := exists_const_of_eventually (intSol_transition hA ht₀ 1).1 hα.le hev'
      refine ⟨K, hK, fun t ht ht₀t ξ ↦ ?_⟩
      rw [transition_scalarOp_eq_mul ht₀ ht ht₀t, norm_mul]
      exact mul_le_mul_of_nonneg_right (hKb t ht ht₀t) (norm_nonneg _)
    · refine ⟨1, one_pos, fun t₀ ht₀ ↦ ?_⟩
      obtain ⟨s, hs, ht₀s, hzero⟩ := hz t₀
      obtain ⟨K, hK, hKb⟩ := exists_const_of_eventually (T := T)
        (φ := fun t ↦ transition T (fun _ ↦ scalarOp l) t t₀ 1) (t₀ := t₀) (α := 1)
        (R := s + 1) (C := 0) (intSol_transition hA ht₀ 1).1 zero_le_one (fun t ht hRt ↦ by
          rw [transition_scalarOp_eq_zero ht₀ hs ht ht₀s.le (by linarith) hzero]; simp)
      refine ⟨K, hK, fun t ht ht₀t ξ ↦ ?_⟩
      rw [transition_scalarOp_eq_mul ht₀ ht ht₀t, norm_mul]
      exact mul_le_mul_of_nonneg_right (hKb t ht ht₀t) (norm_nonneg _)

theorem isRdContinuous_hilgerRealPart {l : ℝ → ℂ} (hl : T.IsRdContinuous l) :
    T.IsRdContinuous (hilgerRealPart T l) := by
  have : hilgerRealPart T l = fun t ↦ (cylinder (T.μ t) (l t)).re := by
    funext t; simp [hilgerRealPart, logRate_eq_re_cylinder]
  rw [this]
  exact (T.isRdContinuous_cylinder hl).comp_continuous Complex.continuous_re

theorem logRate_nonneg {h : ℝ} (hh : 0 ≤ h) {z : ℂ} (hz : 0 ≤ z.re) : 0 ≤ logRate h z := by
  rcases hh.lt_or_eq with hpos | rfl
  · rw [logRate_of_ne_zero hpos.ne']
    refine div_nonneg (Real.log_nonneg ?_) hpos.le
    have := Complex.re_le_norm (1 + (h : ℂ) * z)
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at this
    nlinarith
  · simpa using hz

theorem logRate_conj (h : ℝ) (z : ℂ) : logRate h (starRingEnd ℂ z) = logRate h z := by
  by_cases hh : h = 0
  · simp [hh]
  · rw [logRate_of_ne_zero hh, logRate_of_ne_zero hh]
    congr 2
    rw [← Complex.norm_conj]
    simp


/-- If `f = a x + c` eventually with `a → 1`, `c → 0`, then `limsup f ≤ limsup x` (in `EReal`). -/
theorem limsup_le_of_affine {f x a c : ℝ → ℝ} (hfx : ∀ᶠ t in atTopT T, f t = a t * x t + c t)
    (ha : Tendsto a (atTopT T) (𝓝 1)) (hc : Tendsto c (atTopT T) (𝓝 0)) :
    limsup (fun t ↦ (f t : EReal)) (atTopT T) ≤ limsup (fun t ↦ (x t : EReal)) (atTopT T) := by
  refine le_of_forall_gt_imp_ge_of_dense fun e he ↦ ?_
  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.mp he
  obtain ⟨b', hb'1, hb'2⟩ := EReal.lt_iff_exists_real_btwn.mp hb2
  have hxb := eventually_lt_of_limsup_lt hb1 (by isBoundedDefault)
  have hlim : Tendsto (fun t ↦ a t * b + c t) (atTopT T) (𝓝 b) := by
    simpa using (ha.mul_const b).add hc
  have hev2 := hlim.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.mp hb'1))
  have hapos := ha.eventually (lt_mem_nhds zero_lt_one)
  refine (limsup_le_of_le (by isBoundedDefault) ?_).trans hb'2.le
  filter_upwards [hfx, hxb, hev2, hapos] with t h1 h2 h3 h4
  rw [h1]
  have h2' : x t < b := EReal.coe_lt_coe_iff.mp h2
  exact EReal.coe_le_coe_iff.mpr (by nlinarith)

/-- **Remark 3.3(i).** `γ(λ)` does not depend on the base point. (With Lean's `log 0 = 0` the
integrand is finite everywhere, so no regressivity is needed; under the regressive-tail reading of
`S_C(T)` the hypotheses are the relevant case.) -/
theorem gamma_indep (hT : UnboundedAbove T) {l : ℂ} {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ T) (ht₁ : t₁ ∈ T)
    (_h₀ : RegressiveFrom T l t₀) (_h₁ : RegressiveFrom T l t₁) :
    gamma T l t₀ = gamma T l t₁ := by
  have hh : T.IsRdContinuous (hilgerRealPart T (fun _ ↦ l)) :=
    isRdContinuous_hilgerRealPart (isRdContinuous_const T l)
  have key : ∀ u₀ u₁ : ℝ, u₀ ∈ T → u₁ ∈ T → gamma T l u₀ ≤ gamma T l u₁ := by
    intro u₀ u₁ hu₀ hu₁
    set C := T.deltaIntegral (hilgerRealPart T (fun _ ↦ l)) u₀ u₁
    refine limsup_le_of_affine (a := fun t ↦ (t - u₁) / (t - u₀)) (c := fun t ↦ C / (t - u₀))
      ?_ ?_ ?_
    · filter_upwards [eventually_mem_atTopT (T := T), eventually_gt_atTopT (T := T) (max u₀ u₁)]
        with t ht hgt
      have h0 : t - u₀ ≠ 0 := by have := le_max_left u₀ u₁; linarith
      have h1 : t - u₁ ≠ 0 := by have := le_max_right u₀ u₁; linarith
      simp only [avgGrowth]
      rw [← T.deltaIntegral_add_adjacent hh hu₀ hu₁ ht]
      field_simp
      ring
    · have hd : Tendsto (fun t : ℝ ↦ (u₀ - u₁) / (t - u₀)) (atTopT T) (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_atTop_add_const_right _ _ tendsto_id).mono_left inf_le_left)
      have := (tendsto_const_nhds (x := (1 : ℝ))).add hd
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTopT (T := T) u₀] with t ht
      have : t - u₀ ≠ 0 := by linarith
      field_simp
      ring
    · exact tendsto_const_nhds.div_atTop
        ((tendsto_atTop_add_const_right _ _ tendsto_id).mono_left inf_le_left)
  exact le_antisymm (key t₀ t₁ ht₀ ht₁) (key t₁ t₀ ht₁ ht₀)

/-- **Remark 3.3(ii).** `S_C(T) ⊆ {Re λ < 0}`. -/
theorem SC_subset_re_neg (hT : UnboundedAbove T) : SC T ⊆ {l | l.re < 0} := by
  rintro l ⟨t₀, ht₀, -, hγ⟩
  by_contra hre
  have hre : 0 ≤ l.re := not_lt.mp hre
  obtain ⟨α, hα, hev⟩ := gamma_neg_iff.mp hγ
  have := hT.neBot_atTopT
  obtain ⟨t, hle, ht, hlt⟩ :=
    (hev.and ((eventually_mem_atTopT T).and (eventually_gt_atTopT T t₀))).exists
  have hrd := isRdContinuous_hilgerRealPart (T := T) (isRdContinuous_const T l)
  have hnn : 0 ≤ T.deltaIntegral (hilgerRealPart T fun _ ↦ l) t₀ t := by
    have := T.deltaIntegral_mono (isRdContinuous_const T (0 : ℝ)) hrd ht₀ ht hlt.le
      (fun s _ ↦ logRate_nonneg (T.mu_nonneg s) hre)
    simpa [T.deltaIntegral_const ht₀ ht] using this
  have : 0 ≤ avgGrowth T l t₀ t := mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hlt).le) hnn
  linarith

/-- **Remark 3.3(ii).** `S_R(T) ⊆ (-∞, 0)`. -/
theorem SR_subset_re_neg : SR T ⊆ {l | l.re < 0} := by
  rintro l ⟨-, hz⟩
  obtain ⟨t, -, -, h⟩ := hz 0
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
  have := T.mu_nonneg t
  show l.re < 0
  nlinarith

/-- **Remark 3.3(ii).** `S_C(T)` is symmetric with respect to the real axis. -/
theorem SC_conj {l : ℂ} : starRingEnd ℂ l ∈ SC T ↔ l ∈ SC T := by
  have hh : hilgerRealPart T (fun _ ↦ starRingEnd ℂ l) = hilgerRealPart T (fun _ ↦ l) := by
    funext t; simp [hilgerRealPart, logRate_conj]
  have hreg : ∀ t₀, RegressiveFrom T (starRingEnd ℂ l) t₀ ↔ RegressiveFrom T l t₀ := by
    intro t₀
    refine forall₂_congr fun t _ ↦ imp_congr_right fun _ ↦ not_congr ?_
    rw [← map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _)]
    simp
  have hg : ∀ t₀, gamma T (starRingEnd ℂ l) t₀ = gamma T l t₀ := by
    intro t₀; simp only [gamma, avgGrowth, hh]
  simp only [SC, Set.mem_ofPred_eq, hreg, hg]

/-- **Remark 3.3(ii)**, as amended: shrinking the imaginary part keeps `λ` in `S(T)`:
if `λ ∈ S_C(T)` then `Re λ + i a Im λ ∈ S(T)` for `a ∈ [-1, 1]`. (For `a = 0` the point `Re λ`
may be non-regressive infinitely often, so it can lie in `S_R(T)` rather than `S_C(T)`: on `ℤ`,
`λ = -1 + i/2 ∈ S_C(ℤ)` but `-1 ∈ S_R(ℤ) \ S_C(ℤ)`.) -/
theorem segment_subset_S (hT : UnboundedAbove T) {l : ℂ} (hl : l ∈ SC T) {a : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) : (⟨l.re, a * l.im⟩ : ℂ) ∈ S T := by
  set l' : ℂ := ⟨l.re, a * l.im⟩
  obtain ⟨t₁, ht₁, hreg, hneg⟩ := hl
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
  -- `|1 + h λ'| ≤ |1 + h λ|` for `h ≥ 0`
  have hnorm : ∀ h : ℝ, ‖1 + (h : ℂ) * l'‖ ≤ ‖1 + (h : ℂ) * l‖ := by
    intro h
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im, zero_mul, sub_zero,
      zero_add, l']
    nlinarith [sq_nonneg (h * l.im)]
  by_cases hSR : ∀ r : ℝ, ∃ t ∈ T, r < t ∧ 1 + (T.μ t : ℂ) * l' = 0
  · right
    refine ⟨?_, hSR⟩
    obtain ⟨t, ht, -, h0⟩ := hSR 0
    have hμ0 : T.μ t ≠ 0 := by rintro h; rw [h] at h0; simp at h0
    have := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, zero_add, Complex.zero_im] at this
    exact (mul_eq_zero.mp this).resolve_left hμ0
  push Not at hSR
  obtain ⟨r, hr⟩ := hSR
  obtain ⟨t₃, ht₃, hlt⟩ := hT (max r t₁)
  have hreg₃' : RegressiveFrom T l' t₃ := fun t ht h ↦
    hr t ht ((le_max_left _ _).trans_lt (hlt.trans_le h))
  have hreg₃ : RegressiveFrom T l t₃ := fun t ht h ↦
    hreg t ht ((le_max_right _ _).trans (hlt.le.trans h))
  have hneg₃ : gamma T l t₃ < 0 := gamma_indep hT ht₁ ht₃ hreg hreg₃ ▸ hneg
  left
  refine ⟨t₃, ht₃, hreg₃', lt_of_le_of_lt ?_ hneg₃⟩
  have hh : T.IsRdContinuous (hilgerRealPart T (fun _ ↦ l)) :=
    isRdContinuous_hilgerRealPart (isRdContinuous_const T l)
  have hh' : T.IsRdContinuous (hilgerRealPart T (fun _ ↦ l')) :=
    isRdContinuous_hilgerRealPart (isRdContinuous_const T l')
  refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [eventually_gt_atTopT T t₃, eventually_mem_atTopT T] with t h2 h3
  refine EReal.coe_le_coe_iff.mpr ?_
  simp only [avgGrowth]
  refine mul_le_mul_of_nonneg_left (T.deltaIntegral_mono hh' hh ht₃ h3 h2.le ?_)
    (inv_nonneg.mpr (sub_nonneg.mpr h2.le))
  rintro u ⟨hu, hu1, -⟩
  show logRate (T.μ u) l' ≤ logRate (T.μ u) l
  rcases (T.mu_nonneg u).eq_or_lt with h0 | hpos
  · rw [← h0, logRate_zero, logRate_zero]
  · simp only [logRate, hpos.ne', ↓reduceIte]
    have hp' : 0 < ‖1 + (T.μ u : ℂ) * l'‖ := norm_pos_iff.mpr (hreg₃' u hu hu1)
    gcongr
    exact hnorm _

/-- One-sided Lipschitz bound for `logRate` near a point with `‖1 + h z‖ ≥ γ⁻¹`. -/
theorem logRate_sub_le {h γ : ℝ} {z z' : ℂ} (hh : 0 ≤ h) (hγ : 0 < γ)
    (hz : γ⁻¹ ≤ ‖1 + (h : ℂ) * z‖) (hz' : 0 < ‖1 + (h : ℂ) * z'‖) :
    logRate h z' - logRate h z ≤ max γ 1 * ‖z' - z‖ := by
  rcases hh.eq_or_lt with rfl | hpos
  · simp only [logRate_zero]
    calc z'.re - z.re = (z' - z).re := by simp
      _ ≤ ‖z' - z‖ := Complex.re_le_norm _
      _ ≤ max γ 1 * ‖z' - z‖ := le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)
  · have ha : 0 < ‖1 + (h : ℂ) * z‖ := lt_of_lt_of_le (inv_pos.mpr hγ) hz
    simp only [logRate, hpos.ne', ↓reduceIte]
    rw [← sub_div, ← Real.log_div hz'.ne' ha.ne', div_le_iff₀ hpos]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hz' ha)
    have h2 : ‖1 + (h : ℂ) * z'‖ - ‖1 + (h : ℂ) * z‖ ≤ h * ‖z' - z‖ := by
      calc _ ≤ ‖(1 + (h : ℂ) * z') - (1 + (h : ℂ) * z)‖ := norm_sub_norm_le _ _
        _ = h * ‖z' - z‖ := by
          rw [show (1 + (h : ℂ) * z') - (1 + (h : ℂ) * z) = h * (z' - z) by ring, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg hh]
    have h3 : ‖1 + (h : ℂ) * z'‖ / ‖1 + (h : ℂ) * z‖ - 1 ≤ γ * (h * ‖z' - z‖) := by
      rw [div_sub_one ha.ne', div_le_iff₀ ha]
      calc _ ≤ h * ‖z' - z‖ := h2
        _ = γ * (h * ‖z' - z‖) * γ⁻¹ := by field_simp
        _ ≤ _ := by gcongr
    have h4 : γ * (h * ‖z' - z‖) ≤ max γ 1 * ‖z' - z‖ * h := by
      have := le_max_left γ 1
      have : 0 ≤ h * ‖z' - z‖ := by positivity
      nlinarith
    linarith

/-- `S_C(T)` is a neighborhood of each of its points `λ` that is uniformly regressive on a tail,
when the graininess is bounded. This is the form of Remark 3.3(iii) ("`S_C(T)` is open") used in
Corollary 5.2(b); openness itself fails in general for the regressive-tail reading of `S_C(T)`
(see `FORMALIZATION_NOTES.md`). -/
theorem SC_mem_nhds (hT : UnboundedAbove T) (hμ : BoundedGraininess T) {l : ℂ} (hl : l ∈ SC T)
    (hunif : ∃ γ > 0, ∃ t₀ ∈ T, ∀ t ∈ T, t₀ ≤ t → γ⁻¹ ≤ ‖1 + (T.μ t : ℂ) * l‖) :
    SC T ∈ 𝓝 l := by
  obtain ⟨γ, hγ, t₀, ht₀, hu⟩ := hunif
  obtain ⟨M, hM⟩ := hμ
  obtain ⟨t₁, ht₁, hreg, hneg⟩ := hl
  set t₂ := max t₀ t₁
  have ht₂ : t₂ ∈ T := by
    rcases max_choice t₀ t₁ with h | h
    · simpa [t₂, h] using ht₀
    · simpa [t₂, h] using ht₁
  have hreg₂ : RegressiveFrom T l t₂ := fun t ht h ↦ hreg t ht ((le_max_right _ _).trans h)
  have hneg₂ : gamma T l t₂ < 0 := gamma_indep hT ht₁ ht₂ hreg hreg₂ ▸ hneg
  obtain ⟨α, hα, hev⟩ := gamma_neg_iff.mp hneg₂
  set M' := max M 0 + 1
  have hM' : 0 < M' := by positivity
  set L := max γ 1
  have hL : 0 < L := lt_max_of_lt_right one_pos
  set δ := min (1 / (2 * γ * M')) (α / (2 * L))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun l' hl' ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hl'
  have hμM : ∀ t ∈ T, T.μ t ≤ M' := fun t ht ↦ (hM t ht).trans (by
    have := le_max_left M 0; linarith)
  have hpos : ∀ t ∈ T, t₂ ≤ t → 0 < ‖1 + (T.μ t : ℂ) * l'‖ := by
    intro t ht ht₂t
    have h1 := hu t ht ((le_max_left _ _).trans ht₂t)
    have h2 : ‖1 + (T.μ t : ℂ) * l‖ - ‖1 + (T.μ t : ℂ) * l'‖ ≤ T.μ t * ‖l' - l‖ := by
      have := norm_sub_norm_le (1 + (T.μ t : ℂ) * l) (1 + (T.μ t : ℂ) * l')
      calc _ ≤ _ := this
        _ = ‖(T.μ t : ℂ) * (l' - l)‖ := by rw [← norm_neg]; ring_nf
        _ = T.μ t * ‖l' - l‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (T.mu_nonneg t)]
    have h3 : T.μ t * ‖l' - l‖ ≤ M' * δ :=
      mul_le_mul (hμM t ht) (hl'.le) (norm_nonneg _) hM'.le
    have h4 : M' * δ ≤ 1 / (2 * γ) := by
      calc M' * δ ≤ M' * (1 / (2 * γ * M')) := by gcongr; exact min_le_left _ _
        _ = 1 / (2 * γ) := by field_simp
    have h5 : γ⁻¹ - 1 / (2 * γ) = 1 / (2 * γ) := by field_simp; ring
    have : (0 : ℝ) < 1 / (2 * γ) := by positivity
    linarith
  refine ⟨t₂, ht₂, fun t ht h ↦ norm_pos_iff.mp (hpos t ht h), ?_⟩
  refine gamma_neg_iff.mpr ⟨α / 2, by positivity, ?_⟩
  have hh : T.IsRdContinuous (hilgerRealPart T (fun _ ↦ l)) :=
    isRdContinuous_hilgerRealPart (isRdContinuous_const T l)
  have hh' : T.IsRdContinuous (hilgerRealPart T (fun _ ↦ l')) :=
    isRdContinuous_hilgerRealPart (isRdContinuous_const T l')
  filter_upwards [hev, eventually_gt_atTopT T t₂, eventually_mem_atTopT T] with t h1 h2 h3
  have hpt : ∀ s ∈ (T : Set ℝ) ∩ Ico t₂ t,
      hilgerRealPart T (fun _ ↦ l') s ≤ hilgerRealPart T (fun _ ↦ l) s + L * δ := by
    rintro s ⟨hs, hs1, -⟩
    show logRate (T.μ s) l' ≤ logRate (T.μ s) l + L * δ
    rw [← sub_le_iff_le_add']
    refine (logRate_sub_le (T.mu_nonneg s) hγ (hu s hs ((le_max_left _ _).trans hs1))
      (hpos s hs hs1)).trans ?_
    gcongr
  have hI := T.deltaIntegral_mono hh' (hh.add (isRdContinuous_const T (L * δ))) ht₂ h3 h2.le hpt
  rw [T.deltaIntegral_add hh (isRdContinuous_const T _) ht₂ h3,
    T.deltaIntegral_const ht₂ h3, smul_eq_mul] at hI
  have hpos' : 0 < t - t₂ := sub_pos.mpr h2
  have hLδ : L * δ ≤ α / 2 := by
    calc L * δ ≤ L * (α / (2 * L)) := by gcongr; exact min_le_right _ _
      _ = α / 2 := by field_simp
  have h1' : avgGrowth T l t₂ t ≤ -α := h1
  simp only [avgGrowth] at h1' ⊢
  have : (t - t₂)⁻¹ * T.deltaIntegral (hilgerRealPart T fun _ ↦ l') t₂ t ≤
      (t - t₂)⁻¹ * T.deltaIntegral (hilgerRealPart T fun _ ↦ l) t₂ t + L * δ := by
    have := mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hpos'.le)
    rw [mul_add, show (t - t₂)⁻¹ * ((t - t₂) * (L * δ)) = L * δ by field_simp] at this
    exact this
  linarith

/-- **Remark 3.3(iii).** `S_R(T)` is countable. -/
theorem SR_countable : (SR T).Countable := by
  refine ((T.countable_rightScatteredSet).image fun t ↦ (-(T.μ t : ℂ)⁻¹)).mono ?_
  rintro l ⟨-, hz⟩
  obtain ⟨t, ht, -, h⟩ := hz 0
  have hμ : T.μ t ≠ 0 := by intro h0; simp [h0] at h
  refine ⟨t, (T.isRightScattered_iff_mu_pos ht).mpr
    (lt_of_le_of_ne (T.mu_nonneg t) (Ne.symm hμ)), ?_⟩
  have hμc : (T.μ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  show -(T.μ t : ℂ)⁻¹ = l
  have hl : l = -(T.μ t : ℂ)⁻¹ := by
    rw [eq_neg_iff_add_eq_zero, show l + (T.μ t : ℂ)⁻¹ = (T.μ t : ℂ)⁻¹ * (1 + T.μ t * l) by
      field_simp; ring, h, mul_zero]
  exact hl.symm

/-- Cesàro averages of `Δ`-integrals: if `f(t) → a` then
`(t - t₀)⁻¹ ∫_{t₀}^t f Δs → a`. -/
theorem tendsto_avg_of_tendsto (hT : UnboundedAbove T) {f : ℝ → ℝ} (hf : T.IsRdContinuous f)
    {t₀ a : ℝ} (ht₀ : t₀ ∈ T) (ha : Tendsto f (atTopT T) (𝓝 a)) :
    Tendsto (fun t ↦ (t - t₀)⁻¹ * T.deltaIntegral f t₀ t) (atTopT T) (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := eventually_atTopT_iff.mp
    ((Metric.tendsto_nhds.mp ha) (ε / 2) (by positivity))
  obtain ⟨R, hR, hRgt⟩ := hT (max R₀ t₀)
  have hg : T.IsRdContinuous (fun s ↦ f s - a) := hf.sub (isRdContinuous_const T a)
  set C := |T.deltaIntegral (fun s ↦ f s - a) t₀ R|
  rw [eventually_atTopT_iff]
  refine ⟨max (R + 1) (t₀ + 2 * C / ε + 1), fun t ht hRt ↦ ?_⟩
  have htR : R < t := by linarith [le_max_left (R + 1) (t₀ + 2 * C / ε + 1)]
  have ht₀R : t₀ < R := lt_of_le_of_lt (le_max_right _ _) hRgt
  have hpos : 0 < t - t₀ := by linarith
  have hCt : 2 * C / ε < t - t₀ := by linarith [le_max_right (R + 1) (t₀ + 2 * C / ε + 1)]
  have hsplit : T.deltaIntegral f t₀ t - (t - t₀) * a =
      T.deltaIntegral (fun s ↦ f s - a) t₀ R + T.deltaIntegral (fun s ↦ f s - a) R t := by
    rw [T.deltaIntegral_add_adjacent hg ht₀ hR ht, T.deltaIntegral_sub hf
      (isRdContinuous_const T a) ht₀ ht, T.deltaIntegral_const ht₀ ht, smul_eq_mul]
  have hbound : |T.deltaIntegral (fun s ↦ f s - a) R t| ≤ ε / 2 * (t - R) := by
    have := T.norm_deltaIntegral_le_of_norm_le (f := fun s ↦ f s - a) (M := ε / 2) hR ht htR.le
      (fun s hs ↦ by
        have := hR₀ s hs.1 ((le_max_left _ _).trans (hRgt.le.trans hs.2.1))
        rw [Real.dist_eq] at this
        exact (Real.norm_eq_abs _).le.trans this.le)
    simpa [Real.norm_eq_abs] using this
  rw [Real.dist_eq]
  have heq : (t - t₀)⁻¹ * T.deltaIntegral f t₀ t - a =
      (t - t₀)⁻¹ * (T.deltaIntegral f t₀ t - (t - t₀) * a) := by
    field_simp
  rw [heq, hsplit, abs_mul, abs_inv, abs_of_pos hpos]
  have h1 : |T.deltaIntegral (fun s ↦ f s - a) t₀ R + T.deltaIntegral (fun s ↦ f s - a) R t| ≤
      C + ε / 2 * (t - t₀) :=
    (abs_add_le _ _).trans (add_le_add le_rfl (hbound.trans (by gcongr)))
  have h2 : 2 * C < ε * (t - t₀) := (div_lt_iff₀ hε).mp hCt |>.trans_eq (mul_comm _ _)
  rw [inv_mul_lt_iff₀ hpos]
  nlinarith

/-- **Lemma 3.4(a).** If `(ℜ̊ λ)(t) → a` as `t → ∞`, then `γ(λ) = a`. -/
theorem gamma_eq_of_tendsto (hT : UnboundedAbove T) {l : ℂ} {t₀ a : ℝ} (ht₀ : t₀ ∈ T)
    (ha : Tendsto (hilgerRealPart T (fun _ ↦ l)) (atTopT T) (𝓝 a)) :
    gamma T l t₀ = a := by
  have := hT.neBot_atTopT
  have h := tendsto_avg_of_tendsto hT
    (isRdContinuous_hilgerRealPart (isRdContinuous_const T l)) ht₀ ha
  exact ((continuous_coe_real_ereal.tendsto a).comp h).limsup_eq

/-- `ℜ̊λ ≤ |λ|`. -/
theorem logRate_le_norm {h : ℝ} (hh : 0 ≤ h) (z : ℂ) : logRate h z ≤ ‖z‖ := by
  rcases hh.eq_or_lt with rfl | hpos
  · simpa using Complex.re_le_norm z
  · simp only [logRate, hpos.ne', ↓reduceIte]
    rw [div_le_iff₀ hpos]
    rcases (norm_nonneg (1 + (h : ℂ) * z)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; positivity
    · have hle : ‖1 + (h : ℂ) * z‖ ≤ 1 + h * ‖z‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh]
      calc Real.log ‖1 + (h : ℂ) * z‖ ≤ ‖1 + (h : ℂ) * z‖ - 1 := Real.log_le_sub_one_of_pos h0
        _ ≤ ‖z‖ * h := by linarith

/-- **Lemma 3.4(b).** If `t₀ + k p ∈ T` for all `k` and the averages over the windows
`[t₀ + k p, t₀ + (k+1) p)` converge to `a_p`, then `γ(λ) = a_p`. -/
theorem gamma_eq_of_windows (hT : UnboundedAbove T) {l : ℂ} {t₀ p a : ℝ} (ht₀ : t₀ ∈ T)
    (hp : 0 < p) (hmem : ∀ k : ℕ, t₀ + k * p ∈ T) (hreg : RegressiveFrom T l t₀)
    (ha : Tendsto (fun k : ℕ ↦ p⁻¹ * T.deltaIntegral (hilgerRealPart T (fun _ ↦ l))
      (t₀ + k * p) (t₀ + (k + 1) * p)) atTop (𝓝 a)) :
    gamma T l t₀ = a := by
  have := hT.neBot_atTopT
  set h := hilgerRealPart T (fun _ ↦ l)
  have hh : T.IsRdContinuous h := isRdContinuous_hilgerRealPart (isRdContinuous_const T l)
  set W : ℕ → ℝ := fun k ↦ T.deltaIntegral h (t₀ + k * p) (t₀ + (k + 1) * p)
  set u : ℕ → ℝ := fun k ↦ p⁻¹ * W k
  have hmem' : ∀ k : ℕ, t₀ + ((k : ℝ) + 1) * p ∈ T := fun k ↦ by exact_mod_cast hmem (k + 1)
  have hsum : ∀ k : ℕ, T.deltaIntegral h t₀ (t₀ + k * p) = ∑ j ∈ Finset.range k, W j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, T.deltaIntegral_add_adjacent hh ht₀ (hmem k) (hmem' k)]
      push_cast
      rfl
  have hIup : ∀ a b, a ∈ T → b ∈ T → a ≤ b → T.deltaIntegral h a b ≤ ‖l‖ * (b - a) := by
    intro a b ha hb hab
    have := T.deltaIntegral_mono hh (isRdContinuous_const T ‖l‖) ha hb hab
      (fun s _ ↦ logRate_le_norm (T.mu_nonneg s) l)
    rwa [T.deltaIntegral_const ha hb, smul_eq_mul, mul_comm] at this
  obtain ⟨C, hC⟩ : ∃ C, ∀ k, |W k| ≤ C := by
    obtain ⟨C, hC⟩ :=
      isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto u ha)
    refine ⟨p * C, fun k ↦ ?_⟩
    have h1 := hC (u k) ⟨k, rfl⟩
    rw [Real.norm_eq_abs] at h1
    have hWk : W k = p * u k := by simp only [u]; field_simp
    rw [hWk, abs_mul, abs_of_pos hp]
    gcongr
  set B := C + p * ‖l‖
  let k : ℝ → ℕ := fun t ↦ ⌊(t - t₀) / p⌋₊
  have hk1 : ∀ t, t₀ ≤ t → t₀ + k t * p ≤ t := fun t ht ↦ by
    have h1 := Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hp.le)
    have h2 := (le_div_iff₀ hp).mp h1
    simp only [k]; linarith
  have hk2 : ∀ t, t < t₀ + ((k t : ℝ) + 1) * p := fun t ↦ by
    have h1 := Nat.lt_floor_add_one ((t - t₀) / p)
    have h2 := (div_lt_iff₀ hp).mp h1
    simp only [k]; linarith
  set R : ℝ → ℝ := fun t ↦ T.deltaIntegral h (t₀ + k t * p) t
  have hR : ∀ t ∈ T, t₀ ≤ t → |R t| ≤ B := by
    intro t ht ht₀t
    have hA := hmem (k t)
    have hB := hmem' (k t)
    have hle1 := hk1 t ht₀t
    have hlt2 := hk2 t
    have e := T.deltaIntegral_add_adjacent hh hA ht hB
    have u1 := hIup _ _ hA ht hle1
    have u2 := hIup _ _ ht hB hlt2.le
    have w := hC (k t)
    have hn := norm_nonneg l
    simp only [W] at w
    rw [← e] at w
    rw [abs_le] at w ⊢
    simp only [R, B]
    constructor
    · nlinarith
    · nlinarith
  have hdec : ∀ t ∈ T, t₀ + p ≤ t → avgGrowth T l t₀ t =
      ((k t : ℝ) * p / (t - t₀)) * (((k t : ℝ))⁻¹ * ∑ j ∈ Finset.range (k t), u j) +
        R t / (t - t₀) := by
    intro t ht htp
    have hkpos : (1 : ℝ) ≤ k t := by
      have : (1 : ℝ) ≤ (t - t₀) / p := (le_div_iff₀ hp).mpr (by linarith)
      exact_mod_cast Nat.le_floor (by exact_mod_cast this)
    have htt : t - t₀ ≠ 0 := by linarith
    have hk0 : (k t : ℝ) ≠ 0 := by linarith
    simp only [avgGrowth]
    rw [← T.deltaIntegral_add_adjacent hh ht₀ (hmem (k t)) ht, hsum, ← Finset.mul_sum]
    simp only [u, R, ← Finset.mul_sum]
    field_simp
  have hden : Tendsto (fun t : ℝ ↦ t - t₀) (atTopT T) atTop :=
    (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).mono_left inf_le_left
  have hkt : Tendsto k (atTopT T) atTop :=
    tendsto_nat_floor_atTop.comp (hden.atTop_div_const hp)
  have hces := (Filter.Tendsto.cesaro ha).comp hkt
  have hp0 : Tendsto (fun t : ℝ ↦ p / (t - t₀)) (atTopT T) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hratio : Tendsto (fun t ↦ (k t : ℝ) * p / (t - t₀)) (atTopT T) (𝓝 1) := by
    have hlow : Tendsto (fun t ↦ 1 - p / (t - t₀)) (atTopT T) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTopT T t₀] with t ht
      have hpos : 0 < t - t₀ := sub_pos.mpr ht
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos]
      have := hk2 t
      linarith
    · filter_upwards [eventually_gt_atTopT T t₀] with t ht
      have hpos : 0 < t - t₀ := sub_pos.mpr ht
      rw [div_le_one hpos]
      have := hk1 t ht.le
      linarith
  have hRt : Tendsto (fun t ↦ R t / (t - t₀)) (atTopT T) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hden : Tendsto
      (fun t ↦ B / (t - t₀)) _ _)
    filter_upwards [eventually_gt_atTopT T t₀, eventually_mem_atTopT T] with t ht htT
    have hpos : 0 < t - t₀ := sub_pos.mpr ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    gcongr
    exact hR t htT ht.le
  have hlim : Tendsto (fun t ↦ avgGrowth T l t₀ t) (atTopT T) (𝓝 a) := by
    have := (hratio.mul hces).add hRt
    rw [one_mul, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_mem_atTopT T, eventually_ge_atTopT T (t₀ + p)] with t ht htp
    exact (hdec t ht htp).symm
  exact ((continuous_coe_real_ereal.tendsto a).comp hlim).limsup_eq




end PSW
