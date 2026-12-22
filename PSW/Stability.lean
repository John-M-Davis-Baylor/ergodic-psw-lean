/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import PSW.Basic
import BPCh5.System.Transition

/-!
# Pötzsche–Siegmund–Wirth, §2: notions of exponential stability

We work with a family of operators `A : ℝ → E →L[ℝ] E` on a finite-dimensional (more generally,
complete) normed space; the paper's `A : T^κ → K^{d×d}` is the case `E = Fin d → K`,
`A t = mulVecCLM (A t)`. Regressivity is **not** assumed: solutions are only taken forward in
time, using the forward Picard existence and forward uniqueness of `BP-Ch5-lean`.

## Main definitions

* `BPCh5.transition T A t τ ξ`: the transition operator `Φ_A(t, τ) ξ` for `t ≥ τ`, i.e. the value at
  `t` of the forward solution of `x^Δ = A(t) x`, `x(τ) = ξ` (in integral form).
* `PSW.IsExpStable`, `PSW.IsUnifExpStable`: Definition 2.2(i), (ii).
* `PSW.IsRobustExpStable`: Definition 2.2(iii) for constant matrices.
* `BPCh5.scalarOp λ`: `x ↦ λ x` on `ℂ`, so that `IsExpStable T (fun _ ↦ scalarOp λ)` is exponential
  stability of the scalar equation `x^Δ = λ x` (3.6).

## Implementation notes

Definition 2.2 bounds the matrix norm `‖Φ_A(t, t₀)‖`; we bound `‖Φ_A(t, t₀) ξ‖ ≤ K e^{-α(t-t₀)} ‖ξ‖`
for every `ξ`, which is the same statement for the operator norm.
-/

open Set Filter Topology

namespace PSW

open TimeScale BPCh5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Definition 2.2(i).** Exponential stability of `x^Δ = A(t) x` (2.1): there is `α > 0` such
that for every `t₀ ∈ T` there is `K = K(t₀) ≥ 1` with `‖Φ_A(t, t₀)‖ ≤ K e^{-α (t - t₀)}`. -/
def IsExpStable (T : TimeScale) (A : ℝ → E →L[ℝ] E) : Prop :=
  ∃ α > 0, ∀ t₀ ∈ T, ∃ K ≥ 1, ∀ t ∈ T, t₀ ≤ t → ∀ ξ : E,
    ‖transition T A t t₀ ξ‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖ξ‖

/-- **Definition 2.2(ii).** Uniform exponential stability: `K` independent of `t₀`. -/
def IsUnifExpStable (T : TimeScale) (A : ℝ → E →L[ℝ] E) : Prop :=
  ∃ α > 0, ∃ K ≥ 1, ∀ t₀ ∈ T, ∀ t ∈ T, t₀ ≤ t → ∀ ξ : E,
    ‖transition T A t t₀ ξ‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖ξ‖

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem IsUnifExpStable.isExpStable {T : TimeScale} {A : ℝ → E →L[ℝ] E}
    (h : IsUnifExpStable T A) : IsExpStable T A := by
  obtain ⟨α, hα, K, hK, h⟩ := h
  exact ⟨α, hα, fun t₀ ht₀ ↦ ⟨K, hK, h t₀ ht₀⟩⟩

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Definition 2.2(iii)**, time-invariant case: every matrix in a neighborhood of `A` gives an
exponentially stable system. -/
def IsRobustExpStable (T : TimeScale) (A : Matrix n n ℂ) : Prop :=
  ∀ᶠ B in 𝓝 A, IsExpStable T (constSys B)

end Matrix

section Eigen

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

end Eigen

section Uniform

variable {d : ℕ}

end Uniform

end PSW
