/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh5.System.Picard

/-!
# Pötzsche–Siegmund–Wirth, §1: notation

Notation from the introduction of

> C. Pötzsche, S. Siegmund, F. Wirth, *A spectral characterization of exponential stability
> for linear time-invariant systems on time scales*, Discrete Contin. Dyn. Syst. **9** (2003),
> no. 5, 1223–1241.

## Main definitions

* `PSW.UnboundedAbove T`: `T` is unbounded above.
* `PSW.BoundedGraininess T`: `sup_{t ∈ T} μ(t) < ∞`.
* `PSW.atTopT T`: the filter `t → ∞` along `T`.
* `PSW.logRate h z`: the value of `lim_{s → h} log |1 + s z| / s`, i.e. `log |1 + h z| / h` for
  `h > 0` and `Re z` for `h = 0` (Remark 3.3(iv)). The paper's convention `log 0 = -∞` is *not*
  built in: at a non-regressive point Lean's `Real.log 0 = 0` gives a junk value, and every
  statement using `logRate` at such points carries a regressivity hypothesis instead.
* `PSW.hilgerRealPart T λ t`: the Hilger real part `(ℜ̊ λ)(t) = logRate (μ t) (λ t)`.

The graininess `μ*` of the paper is `TimeScale.μ` from `TimeScales`; on a time scale unbounded
above `T^κ = T`, so the paper's restriction to `T^κ` is invisible here.
-/

open Set Filter Topology

namespace PSW

open TimeScale

/-- A time scale is unbounded above. -/
def UnboundedAbove (T : TimeScale) : Prop :=
  ∀ r : ℝ, ∃ t ∈ T, r < t

/-- A time scale has bounded graininess. -/
def BoundedGraininess (T : TimeScale) : Prop :=
  ∃ H : ℝ, ∀ t ∈ T, T.μ t ≤ H

/-- The filter `t → ∞` with `t ∈ T`. -/
def atTopT (T : TimeScale) : Filter ℝ :=
  atTop ⊓ 𝓟 (T : Set ℝ)

theorem UnboundedAbove.kappa_eq {T : TimeScale} (hT : UnboundedAbove T) :
    T.kappa = (T : Set ℝ) :=
  T.kappa_eq_self_of_no_max fun t _ ↦ hT t

theorem UnboundedAbove.neBot_atTopT {T : TimeScale} (hT : UnboundedAbove T) :
    (atTopT T).NeBot := by
  rw [atTopT, inf_principal_neBot_iff]
  intro U hU
  obtain ⟨a, ha⟩ := mem_atTop_sets.mp hU
  obtain ⟨t, htT, hat⟩ := hT a
  exact ⟨t, ha t hat.le, htT⟩

theorem eventually_mem_atTopT (T : TimeScale) : ∀ᶠ t in atTopT T, t ∈ T :=
  mem_inf_of_right (mem_principal_self _)

theorem eventually_ge_atTopT (T : TimeScale) (a : ℝ) : ∀ᶠ t in atTopT T, a ≤ t :=
  mem_inf_of_left (Ici_mem_atTop a)

theorem eventually_gt_atTopT (T : TimeScale) (a : ℝ) : ∀ᶠ t in atTopT T, a < t :=
  mem_inf_of_left (Ioi_mem_atTop a)

/-- `lim_{s → h} log |1 + s z| / s` (Remark 3.3(iv)), for regressive `z`. -/
noncomputable def logRate (h : ℝ) (z : ℂ) : ℝ :=
  if h = 0 then z.re else Real.log ‖1 + (h : ℂ) * z‖ / h

@[simp] theorem logRate_zero (z : ℂ) : logRate 0 z = z.re := by simp [logRate]

theorem logRate_of_ne_zero {h : ℝ} (hh : h ≠ 0) (z : ℂ) :
    logRate h z = Real.log ‖1 + (h : ℂ) * z‖ / h := by
  simp [logRate, hh]

/-- **Remark 3.3(iv).** `logRate` is the one-sided limit `lim_{s ↓ h}` appearing in the paper
(at `h = 0` this is the derivative of `s ↦ log |1 + s z|` at `0`). -/
theorem tendsto_logRate {h : ℝ} (hh : 0 ≤ h) {z : ℂ} (hz : 1 + (h : ℂ) * z ≠ 0) :
    Tendsto (fun s : ℝ ↦ Real.log ‖1 + (s : ℂ) * z‖ / s) (𝓝[>] h) (𝓝 (logRate h z)) := by
  rcases hh.lt_or_eq with hpos | rfl
  · rw [logRate_of_ne_zero hpos.ne']
    have hc : ContinuousAt (fun s : ℝ ↦ Real.log ‖1 + (s : ℂ) * z‖ / s) h := by
      refine ContinuousAt.div ?_ continuousAt_id hpos.ne'
      refine ContinuousAt.log ?_ (norm_ne_zero_iff.mpr hz)
      fun_prop
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  · -- the derivative of `s ↦ log |1 + s z| = Re (Log (1 + s z))` at `0` is `Re z`
    have hg : HasDerivAt (fun s : ℝ ↦ 1 + (s : ℂ) * z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const z).const_add 1
    have hlog : HasDerivAt (fun s : ℝ ↦ Complex.log (1 + (s : ℂ) * z)) (z / 1) 0 := by
      simpa using hg.clog_real (by simp)
    have hre : HasDerivAt (fun s : ℝ ↦ Real.log ‖1 + (s : ℂ) * z‖) z.re 0 := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlog
      simpa [Function.comp_def, Complex.log_re] using this
    have := hre.tendsto_slope_zero_right
    simp only [logRate_zero]
    refine this.congr' (Eventually.of_forall fun s ↦ ?_)
    simp [div_eq_inv_mul]

/-- `logRate h z = Re ξ_h(z)`: the real part of the Hilger cylinder transformation. -/
theorem logRate_eq_re_cylinder (h : ℝ) (z : ℂ) : logRate h z = (cylinder h z).re := by
  by_cases hh : h = 0
  · simp [hh]
  · rw [logRate_of_ne_zero hh, cylinder_of_ne_zero hh, Complex.div_ofReal_re, Complex.log_re]

/-- The Hilger real part `(ℜ̊ λ)(t)`. -/
noncomputable def hilgerRealPart (T : TimeScale) (l : ℝ → ℂ) (t : ℝ) : ℝ :=
  logRate (T.μ t) (l t)

/-- `|e_λ(t, t₀)| = exp ∫_{t₀}^t (ℜ̊ λ)(s) Δs` for regressive `λ` ([Hilger 1990, Thm 7.4(iii)]),
used in the proofs of Proposition 3.1 and Theorem 5.1. -/
theorem norm_deltaExp {T : TimeScale} {l : ℝ → ℂ} (hl : T.IsRdContinuous l) {t t₀ : ℝ}
    (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    ‖T.deltaExp l t t₀‖ = Real.exp (T.deltaIntegral (hilgerRealPart T l) t₀ t) := by
  have hf : T.IsRdContinuous (fun s ↦ cylinder (T.μ s) (l s)) :=
    T.isRdContinuous_cylinder hl
  have hre : hilgerRealPart T l = fun s ↦ Complex.reCLM (cylinder (T.μ s) (l s)) := by
    funext s; simp [hilgerRealPart, logRate_eq_re_cylinder]
  have key : ∀ a b : ℝ, a ∈ T → b ∈ T →
      ∫ s in Ico a b, Complex.reCLM (cylinder (T.μ s) (l s)) ∂T.deltaMeasure =
        Complex.reCLM (∫ s in Ico a b, cylinder (T.μ s) (l s) ∂T.deltaMeasure) :=
    fun a b ha hb ↦ Complex.reCLM.integral_comp_comm (hf.integrableOn_Ico ha hb)
  rw [deltaExp, Complex.norm_exp, hre]
  congr 1
  rcases le_or_gt t₀ t with h | h
  · rw [T.deltaIntegral_of_le _ h, T.deltaIntegral_of_le _ h, key _ _ ht₀ ht]; rfl
  · rw [T.deltaIntegral_of_gt _ h, T.deltaIntegral_of_gt _ h, key _ _ ht ht₀]; simp

/-! ### Local versions of `TimeScales` results

`TimeScales` states the fundamental theorem of calculus and the derivative of `e_p` under
hypotheses on all of `T^κ`; for tails `[t₀, ∞)_T` we need versions that only look at `[a, b)`. -/

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

end Local

end PSW
