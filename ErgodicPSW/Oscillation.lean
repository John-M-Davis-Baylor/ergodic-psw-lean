/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Algorithm

/-!
# Oscillation of the partial frequencies of a regular time scale (Jackson–Davis, (3.1), (3.2))

Equation (3.1) compares the partial frequencies of `m` at members of the maximal subsequence of the
same `m` (`equation_3_1`). In equation (3.2) all components are taken at the members of one maximal
subsequence `S_m`, and then the componentwise bounds, and (3.2) itself, can fail.

## Main statements

* `equation_3_2_false`: a sequence of labels with cycles of length `10` and weights `1 : 1 : 8` for
  which (3.2) fails between the second and the third member of `S_m`.
* `norm_cfreq_sub_le`: a correct replacement. If every cycle of `K` terms has `d k` terms with label
  `k`, the partial frequency vector after `n` terms is within `(∑ (d k)²)^(1/2) / n` of `(d k / K)`.
-/

open Set Filter Topology

namespace ErgodicPSW

/-- The labels of the counterexample, with period `30`. Label `1` plays the role of `m`; it is in
second place in two cycles of length `10`, and in ninth place in the third. -/
def oscLabel (n : ℕ) : Fin 3 :=
  if n % 30 ∈ [0, 10, 29] then 0 else if n % 30 ∈ [1, 11, 28] then 1 else 2

/-- The weights of the counterexample. -/
def oscWeight : Fin 3 → ℕ := ![1, 1, 8]

theorem oscLabel_cycle (k : Fin 3) (n : ℕ) :
    cycleCount {i | oscLabel i = k} 10 n = oscWeight k := by
  classical
  have h : cycleCount {i | oscLabel i = k} 10 n =
      ((Finset.range 10).filter fun j ↦ oscLabel (n % 3 * 10 + j) = k).card := by
    unfold cycleCount
    symm
    refine Finset.card_bij (fun j _ ↦ n * 10 + j) ?_ (fun a _ b _ h ↦ by omega) ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      simp only [cycle, Finset.mem_filter, Finset.mem_Ico, mem_ofPred_eq]
      refine ⟨by omega, ?_⟩
      rw [← hj.2]; unfold oscLabel
      rw [show (n * 10 + j) % 30 = (n % 3 * 10 + j) % 30 by omega]
    · intro i hi
      simp only [cycle, Finset.mem_filter, Finset.mem_Ico, mem_ofPred_eq] at hi
      refine ⟨i - n * 10, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [← hi.2]; unfold oscLabel
      rw [show (n % 3 * 10 + (i - n * 10)) % 30 = i % 30 by omega]
  rw [h]
  clear h
  have h3 : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize n % 3 = q at h3
  revert k
  interval_cases q <;> decide

theorem oscLabel_cfreq (n : ℕ) (k : Fin 3) :
    cfreq oscLabel n k = (((Finset.range n).filter fun i ↦ oscLabel i = k).card : ℝ) / n := by
  unfold cfreq freq; congr!

/-- **Equation (3.2) fails** for the vectors `P_2(m)` and `P_3(m)`: the second and third members of
`S_m` are the terms number `12` and `29`. -/
theorem equation_3_2_false :
    (∀ k n, cycleCount {i | oscLabel i = k} 10 n = oscWeight k) ∧
    oscLabel 11 = 1 ∧ oscLabel 28 = 1 ∧ (∀ i ∈ Finset.Ioo 11 28, oscLabel i ≠ 1) ∧
    ∑ k, ((10 - oscWeight k : ℝ) ^ 2 / (10 + oscWeight k) ^ 2) * (oscWeight k / 10) ^ 2 <
      ‖WithLp.toLp 2 (cfreq oscLabel 29 - cfreq oscLabel 12)‖ ^ 2 := by
  refine ⟨oscLabel_cycle, by decide, by decide, by decide, ?_⟩
  have h1 : ∀ k, ((Finset.range 12).filter fun i ↦ oscLabel i = k).card = ![2, 2, 8] k := by decide
  have h2 : ∀ k, ((Finset.range 29).filter fun i ↦ oscLabel i = k).card = ![2, 3, 24] k := by
    decide
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Pi.sub_apply, oscLabel_cfreq, h1, h2, Fin.sum_univ_three, oscWeight,
    Real.norm_eq_abs, sq_abs]
  norm_num [Matrix.cons_val_two]

variable {ι : Type*} [Fintype ι]

/-- **Replacement for equation (3.2).** The partial frequency vectors of a regular sequence are
within a constant times `1 / n` of the vector `(d k / K)`. In particular all vectors `P_r(m)` have
this limit. -/
theorem norm_cfreq_sub_le {c : ℕ → ι} {K : ℕ} {d : ι → ℕ} (hK : 0 < K)
    (h : ∀ k n, cycleCount {i | c i = k} K n = d k) {n : ℕ} (hn : 0 < n) :
    ‖WithLp.toLp 2 (cfreq c n - fun k ↦ (d k / K : ℝ))‖ ^ 2 ≤ (∑ k, (d k : ℝ) ^ 2) / n ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← div_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_freq_sub_le_of_cycleCount hK (h k) hn) 2

end ErgodicPSW
