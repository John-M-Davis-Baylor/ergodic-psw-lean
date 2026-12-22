/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Regular
import ErgodicPSW.Construct

/-!
# Lemma 2.1, coupled and uncoupled frequencies, and Step 2 of Theorem 3.1

## Main statements

* `lemma_2_1`: for a sequence of sets with the Bolzano-Weierstrass property, the upper limit is the
  union of the subsequential limits. `liminf_eq_iInter` is the companion statement for the lower
  limit and the intersection, the one that (C1) calls for.
* `limitVectors_nonneg`, `limitVectors_sum`, `le_relFreq`, `one_le_sum_relFreq`: the remarks after
  **Definition 2.4**. Coupled frequencies sum to `1`, and are bounded by the uncoupled ones, whose
  sum is therefore at least `1`.
* `theorem_3_1_step_2`: `S(T)` lies in the union of the regions of the constant graininesses `m ℤ`
  and of the time scales `P_{m*, m}`.
* `equation_3_2`: the passage from componentwise bounds to (3.2). The componentwise bounds can fail
  for the vectors `P_r(m)`, see `equation_3_2_false` in `ErgodicPSW.Oscillation`.
-/

open Set Filter Topology

namespace ErgodicPSW

open TimeScale PSW

/-! ### Lemma 2.1 -/

section Lemma21

variable {X : Type*}

/-- Convergence of a sequence of sets: every point is eventually in, or eventually out. -/
def SetTendsto (A : ℕ → Set X) (B : Set X) : Prop :=
  (∀ x ∈ B, ∀ᶠ n in atTop, x ∈ A n) ∧ ∀ x ∉ B, ∀ᶠ n in atTop, x ∉ A n

/-- The Bolzano-Weierstrass property: every subsequence has a convergent subsequence. -/
def BolzanoWeierstrass (A : ℕ → Set X) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ B, SetTendsto (A ∘ φ ∘ ψ) B

/-- The subsequential limits of a sequence of sets. -/
def subseqLimits (A : ℕ → Set X) : Set (Set X) :=
  {B | ∃ φ : ℕ → ℕ, StrictMono φ ∧ SetTendsto (A ∘ φ) B}

/-- **Lemma 2.1.** `lim sup Aₙ` is the union of the subsequential limits. -/
theorem lemma_2_1 {A : ℕ → Set X} (hA : BolzanoWeierstrass A) :
    {x | ∃ᶠ n in atTop, x ∈ A n} = ⋃₀ subseqLimits A := by
  ext x
  constructor
  · intro hx
    obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop hx
    obtain ⟨ψ, hψ, B, hB⟩ := hA φ hφ
    refine ⟨B, ⟨φ ∘ ψ, hφ.comp hψ, hB⟩, ?_⟩
    by_contra hxB
    obtain ⟨n, hn⟩ := (hB.2 x hxB).exists
    exact hn (h (ψ n))
  · rintro ⟨B, ⟨φ, hφ, hB⟩, hxB⟩
    exact hφ.tendsto_atTop.frequently (hB.1 x hxB).frequently

/-- **The companion of Lemma 2.1 that is needed for (C1).** `lim inf Aₙ`, the set of points that
lie in all but finitely many `Aₙ`, is the *intersection* of the subsequential limits. -/
theorem liminf_eq_iInter {A : ℕ → Set X} (hA : BolzanoWeierstrass A) :
    {x | ∀ᶠ n in atTop, x ∈ A n} = ⋂₀ subseqLimits A := by
  ext x
  constructor
  · rintro hx B ⟨φ, hφ, hB⟩
    by_contra hxB
    obtain ⟨n, h1, h2⟩ := ((hφ.tendsto_atTop.eventually hx).and (hB.2 x hxB)).exists
    exact h2 h1
  · intro hx
    by_contra hcon
    rw [mem_ofPred_eq, not_eventually] at hcon
    obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop hcon
    obtain ⟨ψ, hψ, B, hB⟩ := hA φ hφ
    obtain ⟨n, hn⟩ := (hB.1 x (hx B ⟨φ ∘ ψ, hφ.comp hψ, hB⟩)).exists
    exact h (ψ n) hn

end Lemma21

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Coupled and uncoupled frequencies -/

theorem limitVectors_nonempty (c : ℕ → ι) : (limitVectors c).Nonempty := by
  obtain ⟨v, -, hv⟩ := isCompact_Icc.exists_mapClusterPt
    (f := (atTop : Filter ℕ)) (u := cfreq c)
    (tendsto_principal.2 (Eventually.of_forall (cfreq_mem_cube c)))
  exact ⟨v, hv⟩

/-- A linear inequality between partial frequencies that holds in the limit passes to every
limiting vector. -/
theorem pair_le_of_limitVectors {c : ℕ → ι} {v : ι → ℝ} (hv : v ∈ limitVectors c) (a : ι → ℝ)
    {b : ℝ} (h : ∀ ε > 0, ∀ᶠ n in atTop, pair a (cfreq c n) ≤ b + ε) : pair a v ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_contra hcon
  have h1 : {w | b + ε < pair a w} ∈ 𝓝 v :=
    (isOpen_lt continuous_const (continuous_pair a)).mem_nhds (not_le.1 hcon)
  obtain ⟨n, h2, h3⟩ := ((mapClusterPt_iff_frequently.1 hv _ h1).and_eventually (h ε hε)).exists
  exact absurd h3 (not_le.2 h2)

theorem limitVectors_nonneg {c : ℕ → ι} {v : ι → ℝ} (hv : v ∈ limitVectors c) (k : ι) :
    0 ≤ v k := by
  have h := pair_le_of_limitVectors hv (fun j ↦ if j = k then -1 else 0) (b := 0) fun ε hε ↦
    Eventually.of_forall fun n ↦ by simpa [pair] using by linarith [cfreq_nonneg c n k]
  simpa [pair] using h

/-- **Coupled relative frequencies sum to `1`.** -/
theorem limitVectors_sum {c : ℕ → ι} {v : ι → ℝ} (hv : v ∈ limitVectors c) : ∑ k, v k = 1 := by
  refine le_antisymm ?_ ?_
  · have h := pair_le_of_limitVectors hv (fun _ ↦ 1) (b := 1) fun ε hε ↦ by
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [pair, mul_one, sum_cfreq c hn]; linarith
    simpa [pair] using h
  · have h := pair_le_of_limitVectors hv (fun _ ↦ -1) (b := -1) fun ε hε ↦ by
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [pair, mul_neg, mul_one, Finset.sum_neg_distrib, sum_cfreq c hn]; linarith
    simpa [pair] using h

/-- The terms with label `k` form a maximal subsequence. -/
theorem isMaximalSub_label {g : ℕ → ℝ × Bool} {m : ι → ℝ × Bool} {c : ℕ → ι}
    (h : Labelling g m c) (hm : Function.Injective m) {k : ι} (hk : ∃ᶠ n in atTop, c n = k) :
    IsMaximalSub g (m k) {i | c i = k} := by
  refine ⟨mem_sub_iff.2 ⟨Nat.frequently_atTop_iff_infinite.1 hk, fun ε hε ↦ ?_⟩, fun Q hQ ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (h ε hε)
    exact ⟨N, fun n hn hc ↦ by have := hN n hn; rwa [show c n = k from hc] at this⟩
  · obtain ⟨ε, hε, hiso⟩ := exists_isolating (finite_range m) (m k)
    obtain ⟨N, hN⟩ := (mem_sub_iff.1 hQ).2 (ε / 2) (by positivity)
    obtain ⟨N', hN'⟩ := eventually_atTop.1 (h (ε / 2) (by positivity))
    refine (Set.finite_lt_nat (max N N')).subset fun n hn ↦ ?_
    by_contra hge
    have h1 := max_le_iff.1 (not_lt.1 (show ¬ n < max N N' from hge))
    have h2 := hN n h1.1 hn.1
    have h3 := hN' n h1.2
    have h4 := abs_lt.1 h2.1; have h5 := abs_lt.1 h3.1
    exact hn.2 (hm (hiso _ ⟨c n, rfl⟩ (abs_le.2 ⟨by linarith, by linarith⟩)
      (h3.2.symm.trans h2.2)))

/-- **Uncoupled frequencies dominate coupled ones**: `p_k ≥ q_k`. -/
theorem le_relFreq {g : ℕ → ℝ × Bool} {m : ι → ℝ × Bool} {c : ℕ → ι} (h : Labelling g m c)
    (hm : Function.Injective m) {k : ι} (hk : ∃ᶠ n in atTop, c n = k) {v : ι → ℝ}
    (hv : v ∈ limitVectors c) : v k ≤ relFreq g (m k) := by
  rw [relFreq_eq_of_isMaximalSub (isMaximalSub_label h hm hk)]
  have := pair_le_of_limitVectors hv (fun j ↦ if j = k then 1 else 0)
    (b := upperFreq {i | c i = k}) fun ε hε ↦
    (eventually_lt_of_limsup_lt (show upperFreq {i | c i = k} < upperFreq {i | c i = k} + ε by
      linarith) (isBoundedUnder_freq _)).mono fun n hn ↦ by simpa [pair, cfreq] using hn.le
  simpa [pair] using this

/-- **Uncoupled relative frequencies sum to at least `1`.** -/
theorem one_le_sum_relFreq {g : ℕ → ℝ × Bool} {m : ι → ℝ × Bool} {c : ℕ → ι}
    (h : Labelling g m c) (hm : Function.Injective m) (hc : ∀ k, ∃ᶠ n in atTop, c n = k) :
    1 ≤ ∑ k, relFreq g (m k) := by
  obtain ⟨v, hv⟩ := limitVectors_nonempty c
  rw [← limitVectors_sum hv]
  exact Finset.sum_le_sum fun k _ ↦ le_relFreq h hm (hc k) hv

/-! ### Step 2 of Theorem 3.1 -/

section Step2

variable {T : TimeScale} (D : Decomposition T)

/-- By maximality no two intervals are adjacent, so there are at least as many jumps. -/
theorem Decomposition.star_count (n : ℕ) :
    (∑ i ∈ Finset.range n, if D.star i = true then (1 : ℝ) else -1) ≤ 1 ∧
      (D.star n = true → (∑ i ∈ Finset.range n, if D.star i = true then (1 : ℝ) else -1) ≤ 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    cases h : D.star n
    · have := ih.1
      simp only [Bool.false_eq_true, if_false]
      exact ⟨by linarith, fun _ ↦ by linarith⟩
    · have := ih.2 h
      simp only [if_true]
      exact ⟨by linarith, fun h' ↦ by simp [D.maximal n h] at h'⟩

variable {m : ι → ℝ × Bool} {c : ℕ → ι}

/-- In a limiting vector, the interval lengths carry at most half of the frequency. -/
theorem sum_star_le (h : Labelling D.g m c) {v : ι → ℝ} (hv : v ∈ limitVectors c) :
    ∑ k with (m k).2 = true, v k ≤ ∑ k with (m k).2 = false, v k := by
  have h1 := h.average (F := fun x ↦ if x.2 = true then 1 else -1)
    fun k ↦ continuousAt_fst_mk continuousAt_const
  have h2 := pair_le_of_limitVectors hv (fun k ↦ if (m k).2 = true then 1 else -1) (b := 0)
    fun ε hε ↦ by
      have h3 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat 1
      filter_upwards [h1.eventually_const_lt (show -(ε / 2) < 0 by linarith),
        h3.eventually_lt_const (show 0 < ε / 2 by linarith)] with n h4 h5
      have h6 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (if (D.g i).2 = true then (1 : ℝ) else -1) ≤
          1 / n := by
        rw [one_div]
        exact mul_le_of_le_one_right (by positivity) (D.star_count n).1
      linarith
  have h7 : pair (fun k ↦ if (m k).2 = true then (1 : ℝ) else -1) v =
      ∑ k with (m k).2 = true, v k - ∑ k with (m k).2 = false, v k := by
    rw [pair, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases (m k).2 <;> simp
  linarith

/-- **Theorem 3.1, Step 2.** `S(T)` is contained in the union of the regions
`{|1 + m λ| < 1}` of the time scales `m ℤ` and `{exp(m* Re λ) |1 + m λ| < 1}` of `P_{m*, m}`, for
the asymptotic extended graininesses `m*` and `m`. -/
theorem theorem_3_1_step_2 (h : Labelling D.g m c) (hm : ∀ k, 0 < (m k).1) :
    S T ⊆ (⋃ k ∈ {k | (m k).2 = false}, {l | ‖1 + ((m k).1 : ℂ) * l‖ < 1}) ∪
      ⋃ j ∈ {j | (m j).2 = true}, ⋃ k ∈ {k | (m k).2 = false},
        {l | Real.exp ((m j).1 * l.re) * ‖1 + ((m k).1 : ℂ) * l‖ < 1} := by
  intro l hl
  haveI : Nonempty ι := ⟨c 0⟩
  by_contra hcon
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, exists_prop, not_or, not_exists, not_and,
    not_lt] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hreg : AsympRegressive m l := fun k hk h0 ↦ by
    have := h1 k hk; rw [h0, norm_zero] at this; linarith
  obtain ⟨v, hv⟩ := limitVectors_nonempty c
  have h3 := (mem_region_iff hreg v).1
    ((mem_S_iff_forall_cluster D h (exists_length_bound hm c) hreg).1 hl v hv)
  have h4 := sum_star_le D h hv
  have h5 := limitVectors_nonneg hv
  have h6 := limitVectors_sum hv
  have hne : (Finset.univ.filter fun k ↦ (m k).2 = false).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    have h7 : ∑ k, v k = ∑ k with (m k).2 = true, v k :=
      (Finset.sum_filter_of_ne fun k _ _ ↦ by
        by_contra hk
        have : k ∈ Finset.univ.filter fun k ↦ (m k).2 = false := by simpa using hk
        rw [he] at this; simp at this).symm
    rw [he, Finset.sum_empty] at h4
    linarith
  obtain ⟨k₀, hk₀, hmin⟩ := Finset.exists_min_image _ (fun k ↦ Real.log ‖1 + ((m k).1 : ℂ) * l‖) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₀ hmin
  set L := Real.log ‖1 + ((m k₀).1 : ℂ) * l‖
  have hL : 0 ≤ L := Real.log_nonneg (h1 k₀ hk₀)
  have h8 : ∀ j, (m j).2 = true → -L ≤ (m j).1 * l.re := fun j hj ↦ by
    have h9 := Real.log_nonneg (h2 j hj k₀ hk₀)
    rw [Real.log_mul (Real.exp_pos _).ne' (norm_pos_iff.2 (hreg k₀ hk₀)).ne', Real.log_exp] at h9
    linarith
  have h10 : -L * ∑ k with (m k).2 = true, v k + L * ∑ k with (m k).2 = false, v k ≤
      pair (fun k ↦ weight l (m k)) v := by
    rw [pair, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases hk : (m k).2 with _ | _
    · have := mul_le_mul_of_nonneg_left (hmin k hk) (h5 k)
      simp only [Bool.false_eq_true, if_false, if_true, weight, hk]
      linarith
    · have := mul_le_mul_of_nonneg_left (h8 k hk) (h5 k)
      simp only [Bool.true_eq_false, if_false, if_true, weight, hk]
      linarith
  nlinarith

end Step2

/-! ### Equation (3.2) -/

/-- The step from (3.1) to **equation (3.2)**: *if* all components satisfy the bound (3.1), the
Euclidean distance satisfies (3.2). For the vectors `P_r(m)` the hypothesis can fail, and so can
(3.2): see `equation_3_2_false`. -/
theorem equation_3_2 {K : ℝ} {d : ι → ℝ} {P P' : ι → ℝ}
    (h : ∀ k, |P' k - P k| ≤ (K - d k) / (K + d k) * (d k / K)) :
    ‖WithLp.toLp 2 (P' - P)‖ ^ 2 ≤ ∑ k, (K - d k) ^ 2 / (K + d k) ^ 2 * (d k / K) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← div_pow, ← mul_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h k) 2

end ErgodicPSW
