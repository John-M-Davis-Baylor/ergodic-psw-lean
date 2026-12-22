/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Decomposition
import ErgodicPSW.Frequency

/-!
# The region of exponential stability from coupled frequencies

Let the extended graininesses of `T` accumulate only at the finitely many values `m k`, and label
each term `sₙ` by the value `m (c n)` it is close to. The *vector of partial coupled frequencies*
`cfreq c n` records how often each label occurs among the first `n` terms (the paper's `P⃗`).

For a frequency vector `v`, `region m v` is the solution set of inequality (2.7).

## Main statements

* `mem_S_iff_functional`: for `λ` with `1 + m_k λ ≠ 0`, `λ ∈ S(T)` iff the linear functional
  `∑ k, v k * weight λ (m k)` is eventually at most some `-α < 0` along `v = cfreq c n`.
* `mem_S_of_zero`: if `1 + m_k λ = 0` and the label `k` keeps a positive frequency, `λ ∈ S(T)`.
* `mem_S_iff_forall_cluster`, `S_eq_iInter_cluster`: **the region is the intersection of the
  regions of all limiting coupled frequency vectors**.
* `S_eq_iInter_blocks`: if the frequencies move along line segments between block ends, finitely
  many limiting vectors suffice.
-/

open Set Filter Topology

namespace ErgodicPSW

open TimeScale PSW

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The terms of `g` approach the value `m (c n)` of their label. -/
def Labelling (g : ℕ → ℝ × Bool) (m : ι → ℝ × Bool) (c : ℕ → ι) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, Near ε (g n) (m (c n))

/-- The vector of partial coupled frequencies after `n` terms. -/
noncomputable def cfreq (c : ℕ → ι) (n : ℕ) (k : ι) : ℝ := freq {i | c i = k} n

/-- The region of inequality (2.7) for the frequency (or weight) vector `v`. -/
noncomputable def region (m : ι → ℝ × Bool) (v : ι → ℝ) : Set ℂ :=
  {l | Real.exp ((∑ k with (m k).2 = true, v k * (m k).1) * l.re) *
    ∏ k with (m k).2 = false, ‖1 + ((m k).1 : ℂ) * l‖ ^ v k < 1}

/-- `λ` is regressive with respect to the asymptotic graininesses of the scattered points. -/
def AsympRegressive (m : ι → ℝ × Bool) (l : ℂ) : Prop :=
  ∀ k, (m k).2 = false → 1 + ((m k).1 : ℂ) * l ≠ 0

/-- The linear functional `∑ k, v k * a k`. -/
def pair (a v : ι → ℝ) : ℝ := ∑ k, v k * a k

omit [DecidableEq ι] in
theorem continuous_pair (a : ι → ℝ) : Continuous (pair a) := by unfold pair; fun_prop

/-- The logarithm of the left-hand side of (2.7). -/
theorem mem_region_iff {m : ι → ℝ × Bool} {l : ℂ} (hl : AsympRegressive m l) (v : ι → ℝ) :
    l ∈ region m v ↔ pair (fun k ↦ weight l (m k)) v < 0 := by
  have hpos : ∀ k ∈ Finset.univ.filter (fun k ↦ (m k).2 = false),
      0 < ‖1 + ((m k).1 : ℂ) * l‖ ^ v k := fun k hk ↦
    Real.rpow_pos_of_pos (norm_pos_iff.2 (hl k (Finset.mem_filter.1 hk).2)) _
  have hprod := Finset.prod_pos hpos
  have hsum : pair (fun k ↦ weight l (m k)) v =
      (∑ k with (m k).2 = true, v k * (m k).1) * l.re +
        ∑ k with (m k).2 = false, v k * Real.log ‖1 + ((m k).1 : ℂ) * l‖ := by
    rw [pair, ← Finset.sum_filter_add_sum_filter_not _ (fun k ↦ (m k).2 = true), Finset.sum_mul]
    simp only [Bool.not_eq_true]
    congr 1 <;> refine Finset.sum_congr rfl fun k hk ↦ ?_
    · simp [weight, (Finset.mem_filter.1 hk).2, mul_assoc]
    · simp [weight, (Finset.mem_filter.1 hk).2]
  rw [region, mem_ofPred_eq]
  rw [← Real.log_neg_iff (by positivity), Real.log_mul (Real.exp_pos _).ne' hprod.ne',
    Real.log_exp, Real.log_prod (fun k hk ↦ (hpos k hk).ne'), hsum]
  rw [Finset.sum_congr rfl fun k hk ↦ Real.log_rpow
    (norm_pos_iff.2 (hl k (Finset.mem_filter.1 hk).2)) (v k)]

/-- Inequality (2.7) holds trivially where a factor with positive exponent vanishes. -/
theorem mem_region_of_zero {m : ι → ℝ × Bool} {l : ℂ} {v : ι → ℝ} {k : ι} (hk : (m k).2 = false)
    (hz : 1 + ((m k).1 : ℂ) * l = 0) (hv : v k ≠ 0) : l ∈ region m v := by
  rw [region, mem_ofPred_eq, Finset.prod_eq_zero (i := k) (by simp [hk]) (by rw [hz, norm_zero, Real.zero_rpow hv])]
  simp

/-- Weighting patterns are only determined up to a positive factor (Definition 2.5). -/
theorem region_smul (m : ι → ℝ × Bool) (v : ι → ℝ) {K : ℝ} (hK : 0 < K) :
    region m (fun k ↦ K * v k) = region m v := by
  ext l
  rw [region, region, mem_ofPred_eq, mem_ofPred_eq]
  have h1 : (∑ k with (m k).2 = true, K * v k * (m k).1) * l.re =
      ((∑ k with (m k).2 = true, v k * (m k).1) * l.re) * K := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : ∏ k with (m k).2 = false, ‖1 + ((m k).1 : ℂ) * l‖ ^ (K * v k) =
      (∏ k with (m k).2 = false, ‖1 + ((m k).1 : ℂ) * l‖ ^ v k) ^ K := by
    rw [← Real.finsetProd_rpow _ _ fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [mul_comm K, Real.rpow_mul (norm_nonneg _)]
  have h3 : 0 ≤ ∏ k with (m k).2 = false, ‖1 + ((m k).1 : ℂ) * l‖ ^ v k :=
    Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [h1, h2, Real.exp_mul, ← Real.mul_rpow (Real.exp_pos _).le h3]
  have h4 : 0 ≤ Real.exp ((∑ k with (m k).2 = true, v k * (m k).1) * l.re) *
      ∏ k with (m k).2 = false, ‖1 + ((m k).1 : ℂ) * l‖ ^ v k := mul_nonneg (Real.exp_pos _).le h3
  refine ⟨fun h ↦ ?_, fun h ↦ Real.rpow_lt_one h4 h hK⟩
  by_contra h5
  exact absurd h (not_lt.2 (Real.one_le_rpow (not_lt.1 h5) hK.le))

/-! ### Averages along a labelled sequence -/

theorem cfreq_nonneg (c : ℕ → ι) (n : ℕ) (k : ι) : 0 ≤ cfreq c n k := freq_nonneg _ _

theorem cfreq_le_one (c : ℕ → ι) (n : ℕ) (k : ι) : cfreq c n k ≤ 1 := freq_le_one _ _

/-- A sum of label-dependent terms is a pairing with the frequency vector. -/
theorem sum_label_eq (c : ℕ → ι) (a : ι → ℝ) {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range n, a (c i) = n * pair a (cfreq c n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [pair, Finset.mul_sum, ← Finset.sum_fiberwise (Finset.range n) c]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ a k) fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2],
    Finset.sum_const, nsmul_eq_mul, cfreq, freq]
  rw [mul_comm (_ / _) (a k), mul_left_comm, mul_div_cancel₀ _ hn', mul_comm]
  congr!

/-- The coupled frequencies add up to one. -/
theorem sum_cfreq (c : ℕ → ι) {n : ℕ} (hn : 0 < n) : ∑ k, cfreq c n k = 1 := by
  have h := sum_label_eq c (fun _ ↦ 1) hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, pair] at h
  exact (mul_left_cancel₀ hn' (by rw [mul_one]; exact h)).symm

omit [DecidableEq ι] in
theorem Labelling.tendsto_sub {g : ℕ → ℝ × Bool} {m : ι → ℝ × Bool} {c : ℕ → ι}
    (h : Labelling g m c) {F : ℝ × Bool → ℝ} (hF : ∀ k, ContinuousAt F (m k)) :
    Tendsto (fun n ↦ F (g n) - F (m (c n))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ k, ∃ δ > 0, ∀ x, Near δ x (m k) → |F x - F (m k)| < ε := by
    intro k
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (Metric.tendsto_nhds.1 (hF k) ε hε)
    obtain ⟨δ, hδ, hu⟩ := Metric.mem_nhds_iff.1 hu
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    have : x ∈ u ×ˢ v :=
      ⟨hu (by simpa [Real.dist_eq] using hx.1), by rw [hx.2]; exact mem_of_mem_nhds hv⟩
    simpa [Real.dist_eq] using huv this
  choose δ hδ hF' using h1
  have h2 : ∀ᶠ n in atTop, ∀ k, Near (δ k) (g n) (m (c n)) :=
    eventually_all.2 fun k ↦ h _ (hδ k)
  filter_upwards [h2] with n hn
  simpa [Real.dist_eq] using hF' _ _ (hn (c n))

/-- Averages along `g` are asymptotic to a pairing with the coupled frequencies. -/
theorem Labelling.average {g : ℕ → ℝ × Bool} {m : ι → ℝ × Bool} {c : ℕ → ι}
    (h : Labelling g m c) {F : ℝ × Bool → ℝ} (hF : ∀ k, ContinuousAt F (m k)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, F (g i) -
      pair (fun k ↦ F (m k)) (cfreq c n)) atTop (𝓝 0) := by
  refine (h.tendsto_sub hF).cesaro.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, sum_label_eq c (fun k ↦ F (m k)) hn, mul_sub,
    inv_mul_cancel_left₀ hn']

theorem continuousAt_fst_mk {F : ℝ × Bool → ℝ} {x : ℝ × Bool}
    (h : ContinuousAt (fun a ↦ F (a, x.2)) x.1) : ContinuousAt F x := by
  have h1 : ∀ᶠ y in 𝓝 x, F y = F (y.1, x.2) := by
    have : ∀ᶠ y in 𝓝 x, y.2 = x.2 := by
      have := (continuous_snd (X := ℝ) (Y := Bool)).tendsto x
      rwa [nhds_discrete Bool, tendsto_pure] at this
    filter_upwards [this] with y hy
    rw [← hy]
  have h2 : ContinuousAt (fun y : ℝ × Bool ↦ F (y.1, x.2)) x :=
    ContinuousAt.comp (f := Prod.fst) (g := fun a ↦ F (a, x.2)) h continuous_fst.continuousAt
  exact h2.congr (h1.mono fun _ h ↦ h.symm)

theorem continuousAt_weight {l : ℂ} {x : ℝ × Bool} (h : x.2 = false → 1 + (x.1 : ℂ) * l ≠ 0) :
    ContinuousAt (weight l) x := by
  refine continuousAt_fst_mk ?_
  cases hx : x.2
  · simp only [weight_false]
    exact ContinuousAt.log (by fun_prop) (norm_ne_zero_iff.2 (h hx))
  · simp only [weight_true]; fun_prop

/-! ### The criterion -/

variable {T : TimeScale} (D : Decomposition T) {m : ι → ℝ × Bool} {c : ℕ → ι}

/-- The average extended graininess is asymptotic to the average of the `m k`. -/
theorem average_length (h : Labelling D.g m c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (D.t n - D.t 0) - pair (fun k ↦ (m k).1) (cfreq c n))
      atTop (𝓝 0) := by
  have := h.average (F := Prod.fst) fun k ↦ continuous_fst.continuousAt
  simpa only [Decomposition.g, D.sum_s] using this

omit [DecidableEq ι] in
theorem pair_le_sum_abs {a v : ι → ℝ} (h0 : ∀ k, 0 ≤ v k) (h1 : ∀ k, v k ≤ 1) :
    pair a v ≤ ∑ k, |a k| := Finset.sum_le_sum fun k _ ↦ by
  nlinarith [h0 k, h1 k, le_abs_self (a k), abs_nonneg (a k)]

omit [DecidableEq ι] in
/-- Only finitely many `sₙ` are singular if `λ` is regressive for the limit values. -/
theorem eventually_regressive (h : Labelling D.g m c) {l : ℂ} (hl : AsympRegressive m l) :
    ∀ᶠ n in atTop, ¬(D.star n = false ∧ 1 + (D.s n : ℂ) * l = 0) := by
  have h1 : ∀ k, ∃ δ > 0, ∀ a : ℝ, |a - (m k).1| < δ → (m k).2 = false → 1 + (a : ℂ) * l ≠ 0 := by
    intro k
    by_cases hk : (m k).2 = false
    · have hc : ContinuousAt (fun a : ℝ ↦ 1 + (a : ℂ) * l) (m k).1 := by fun_prop
      obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_ne (hl k hk))
      exact ⟨δ, hδ, fun a ha _ ↦ h (by rwa [Real.dist_eq])⟩
    · exact ⟨1, one_pos, fun _ _ h ↦ absurd h hk⟩
  choose δ hδ hne using h1
  filter_upwards [eventually_all.2 fun k ↦ h _ (hδ k)] with n hn ⟨h2, h3⟩
  exact hne (c n) _ (hn (c n)).1 ((hn (c n)).2.symm.trans h2) h3

/-- **The criterion in terms of partial coupled frequencies.** The hypothesis `hlen` says that
the average extended graininess stays away from zero; see `exists_length_bound`. -/
theorem mem_S_iff_functional (h : Labelling D.g m c)
    (hlen : ∃ a > 0, ∀ᶠ n in atTop, a ≤ pair (fun k ↦ (m k).1) (cfreq c n))
    {l : ℂ} (hl : AsympRegressive m l) :
    l ∈ S T ↔ ∃ α > 0, ∀ᶠ n in atTop, pair (fun k ↦ weight l (m k)) (cfreq c n) ≤ -α := by
  rw [D.mem_S_iff, or_iff_right (not_frequently.2 (eventually_regressive D h hl))]
  obtain ⟨a, ha, hlen⟩ := hlen
  set B := ∑ k, |(m k).1|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hW := h.average (F := weight l) fun k ↦ continuousAt_weight (hl k)
  have hL := average_length D h
  constructor
  · rintro ⟨α, hα, h1⟩
    refine ⟨α * a / 4, by positivity, ?_⟩
    filter_upwards [h1, hlen, eventually_gt_atTop 0,
      hW.eventually_const_lt (show -(α * a / 4) < 0 by linarith [mul_pos hα ha]),
      hL.eventually_const_lt (show -(a / 2) < 0 by linarith)] with n h1 h2 hn h3 h4
    have hn' : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
    have h5 : a / 2 ≤ (n : ℝ)⁻¹ * (D.t n - D.t 0) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h1 hn'.le
    have h7 : (n : ℝ)⁻¹ * (-α * (D.t n - D.t 0)) = -α * ((n : ℝ)⁻¹ * (D.t n - D.t 0)) := by ring
    rw [h7] at h6
    nlinarith
  · rintro ⟨α, hα, h1⟩
    refine ⟨α / (2 * (B + 1)), by positivity, ?_⟩
    filter_upwards [h1, eventually_gt_atTop 0,
      hW.eventually_lt_const (show 0 < α / 2 by linarith),
      hL.eventually_lt_const (show (0 : ℝ) < 1 by linarith)] with n h1 hn h3 h4
    have hn' : (0 : ℝ) < n := by positivity
    have h5 : D.t n - D.t 0 ≤ n * (B + 1) := by
      have := pair_le_sum_abs (a := fun k ↦ (m k).1) (cfreq_nonneg c n) (cfreq_le_one c n)
      rw [← inv_mul_le_iff₀ hn']; linarith
    have h6 : ∑ i ∈ Finset.range n, weight l (D.g i) ≤ n * (-α / 2) := by
      rw [← inv_mul_le_iff₀ hn']; linarith
    calc _ ≤ _ := h6
      _ = -(α / (2 * (B + 1))) * (n * (B + 1)) := by field_simp
      _ ≤ _ := by
        have : 0 < α / (2 * (B + 1)) := by positivity
        nlinarith

/-- If all asymptotic extended graininesses are positive, the average extended graininess stays
away from zero. -/
theorem exists_length_bound [Nonempty ι] (hm : ∀ k, 0 < (m k).1) (c : ℕ → ι) :
    ∃ a > 0, ∀ᶠ n in atTop, a ≤ pair (fun k ↦ (m k).1) (cfreq c n) := by
  obtain ⟨k₀, hk₀⟩ := Finite.exists_min fun k ↦ (m k).1
  refine ⟨(m k₀).1, hm k₀, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  calc (m k₀).1 = ∑ k, cfreq c n k * (m k₀).1 := by rw [← Finset.sum_mul, sum_cfreq c hn, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hk₀ k) (cfreq_nonneg c n k)

/-- **The singular points.** If `1 + m_k λ = 0` for a scattered label `k` whose partial
frequencies stay away from zero, then `λ ∈ S(T)`. -/
theorem mem_S_of_zero (h : Labelling D.g m c) {l : ℂ} {k : ι} (hk : (m k).2 = false)
    (hz : 1 + ((m k).1 : ℂ) * l = 0) (hfreq : ∃ δ > 0, ∀ᶠ n in atTop, δ ≤ cfreq c n k) :
    l ∈ S T := by
  rw [D.mem_S_iff]
  by_cases hf : ∃ᶠ n in atTop, D.star n = false ∧ 1 + (D.s n : ℂ) * l = 0
  · exact Or.inl hf
  refine Or.inr ⟨1, one_pos, ?_⟩
  obtain ⟨δ, hδ, hfreq⟩ := hfreq
  set B := ∑ k, |(m k).1|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  -- the summands are bounded above by `C` ...
  set C := (B + 1) * ‖l‖
  have hC : 0 ≤ C := by positivity
  have hub : ∀ᶠ n in atTop, weight l (D.g n) ≤ C := by
    filter_upwards [h 1 one_pos] with n hn
    have h1 : D.s n ≤ B + 1 := by
      have h2 : |(m (c n)).1| ≤ B :=
        Finset.single_le_sum (f := fun k ↦ |(m k).1|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
      have h3 := (abs_lt.1 hn.1).2
      change D.s n - _ < 1 at h3
      linarith [le_abs_self (m (c n)).1]
    have h0 := (D.s_pos n).le
    cases hs : D.star n
    · rw [Decomposition.g, hs, weight_false]
      have h4 : ‖1 + (D.s n : ℂ) * l‖ ≤ 1 + D.s n * ‖l‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
      have h5 : D.s n * ‖l‖ ≤ C := mul_le_mul_of_nonneg_right h1 (norm_nonneg l)
      rcases (norm_nonneg (1 + (D.s n : ℂ) * l)).eq_or_lt with h6 | h6
      · rw [← h6, Real.log_zero]; exact hC
      · linarith [Real.log_le_sub_one_of_pos h6]
    · rw [Decomposition.g, hs, weight_true]
      calc D.s n * l.re ≤ D.s n * ‖l‖ := by gcongr; exact Complex.re_le_norm l
        _ ≤ C := mul_le_mul_of_nonneg_right h1 (norm_nonneg l)
  -- ... and by `-M` at the label `k`
  set M := (C + B + 2) / δ
  have hM : 0 ≤ M := by positivity
  have hlow : ∀ᶠ n in atTop, c n = k → weight l (D.g n) ≤ -M := by
    have hc : Tendsto (fun a : ℝ ↦ ‖1 + (a : ℂ) * l‖) (𝓝 (m k).1) (𝓝 0) := by
      have : ContinuousAt (fun a : ℝ ↦ ‖1 + (a : ℂ) * l‖) (m k).1 := by fun_prop
      simpa [ContinuousAt, hz] using this
    obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1
      (hc.eventually_lt_const (Real.exp_pos (-M)))
    filter_upwards [h η hη, not_frequently.1 hf] with n h1 h2 h3
    rw [h3] at h1
    have hs : D.star n = false := h1.2.trans hk
    rw [Decomposition.g, hs, weight_false]
    have h4 : 0 < ‖1 + (D.s n : ℂ) * l‖ := norm_pos_iff.2 fun h5 ↦ h2 ⟨hs, h5⟩
    rw [← Real.log_exp (-M)]
    exact Real.log_le_log h4 (hη' (by rw [Real.dist_eq]; exact h1.1)).le
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hub.and hlow)
  set H : ι → ℝ := fun j ↦ if j = k then -M else C
  have hH : ∀ n ≥ N, weight l (D.g n) ≤ H (c n) := fun n hn ↦ by
    by_cases hc : c n = k
    · simpa [H, hc] using (hN n hn).2 hc
    · simpa [H, hc] using (hN n hn).1
  set K := ∑ i ∈ Finset.range N, |weight l (D.g i) - H (c i)|
  have hsum : ∀ n, ∑ i ∈ Finset.range n, (weight l (D.g i) - H (c i)) ≤ K := by
    intro n
    calc _ ≤ ∑ i ∈ Finset.range n, if i < N then |weight l (D.g i) - H (c i)| else 0 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs with hi
          · exact le_abs_self _
          · linarith [hH i (not_lt.1 hi)]
      _ = ∑ i ∈ (Finset.range n).filter (· < N), |weight l (D.g i) - H (c i)| :=
          (Finset.sum_filter _ _).symm
      _ ≤ K := Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
          simpa using (Finset.mem_filter.1 hi).2) fun _ _ _ ↦ abs_nonneg _
  filter_upwards [hfreq, eventually_gt_atTop 0,
    (average_length D h).eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop K] with n h1 hn h2 h3
  have hn' : (0 : ℝ) < n := by positivity
  have h5 : D.t n - D.t 0 ≤ n * (B + 1) := by
    have := pair_le_sum_abs (a := fun k ↦ (m k).1) (cfreq_nonneg c n) (cfreq_le_one c n)
    rw [← inv_mul_le_iff₀ hn']; linarith
  have h6 := hsum n
  rw [Finset.sum_sub_distrib, sum_label_eq c H hn] at h6
  have h7 : pair H (cfreq c n) ≤ C - (M + C) * cfreq c n k := by
    have h8 : pair H (cfreq c n) =
        ∑ j, (cfreq c n j * C - if j = k then (M + C) * cfreq c n k else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : j = k
        · subst hj; simp [H]; ring
        · simp [H, hj]
    rw [h8, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_cfreq c hn]
    simp
  have h9 : (M + C) * δ ≤ (M + C) * cfreq c n k := by gcongr
  have h10 : M * δ = C + B + 2 := div_mul_cancel₀ _ hδ.ne'
  have h11 : pair H (cfreq c n) ≤ -(B + 2) := by nlinarith [mul_nonneg hC hδ.le]
  nlinarith [mul_le_mul_of_nonneg_left h11 hn'.le]

/-! ### Limiting coupled frequency vectors -/

/-- The limiting vectors of coupled relative frequencies (**Definition 2.4**): all subsequential
limits of the partial coupled frequencies. -/
def limitVectors (c : ℕ → ι) : Set (ι → ℝ) := {v | MapClusterPt v atTop (cfreq c)}

theorem cfreq_mem_cube (c : ℕ → ι) (n : ℕ) : cfreq c n ∈ Icc (0 : ι → ℝ) 1 :=
  ⟨cfreq_nonneg c n, cfreq_le_one c n⟩

/-- A linear functional is eventually bounded away from `0` along the partial frequencies iff it
is negative at every limiting vector. -/
theorem eventually_neg_iff (c : ℕ → ι) (a : ι → ℝ) :
    (∃ α > 0, ∀ᶠ n in atTop, pair a (cfreq c n) ≤ -α) ↔ ∀ v ∈ limitVectors c, pair a v < 0 := by
  constructor
  · rintro ⟨α, hα, h⟩ v hv
    have : pair a v ≤ -α := by
      by_contra hlt
      obtain ⟨n, h1, h2⟩ := ((mapClusterPt_iff_frequently.1 hv _
        ((continuous_pair a).continuousAt.eventually_const_lt (not_le.1 hlt))).and_eventually h).exists
      exact absurd h2 (not_le.2 h1)
    linarith
  · intro h
    have hK : IsCompact (Icc (0 : ι → ℝ) 1) := isCompact_Icc
    by_contra hcon
    push Not at hcon
    -- along a subsequence the functional is `≥ -1/(j+1)`; take a limit point
    have h1 : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j : ℕ, -(1 / (j + 1 : ℝ)) < pair a (cfreq c (φ j)) :=
      extraction_forall_of_frequently fun j ↦ hcon _ (by positivity)
    obtain ⟨φ, hφ, h1⟩ := h1
    obtain ⟨v, -, ψ, hψ, h2⟩ := hK.tendsto_subseq fun j ↦ cfreq_mem_cube c (φ j)
    have hv : v ∈ limitVectors c :=
      h2.mapClusterPt.of_comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
    have h3 : (0 : ℝ) ≤ pair a v := by
      have h4 : Tendsto (fun j ↦ pair a (cfreq c (φ (ψ j)))) atTop (𝓝 (pair a v)) :=
        ((continuous_pair a).tendsto v).comp h2
      have h5 : Tendsto (fun j ↦ -(1 / ((ψ j : ℕ) + 1 : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          hψ.tendsto_atTop).neg
      exact le_of_tendsto_of_tendsto' h5 h4 fun j ↦ (h1 (ψ j)).le
    exact absurd (h v hv) (not_lt.2 h3)

/-- **Theorem 3.1, corrected, pointwise form.** For `λ` with `1 + m_k λ ≠ 0` at the scattered
labels, `λ` is in the region of exponential stability iff inequality (2.7) holds for *every*
limiting vector of coupled frequencies. -/
theorem mem_S_iff_forall_cluster (h : Labelling D.g m c)
    (hlen : ∃ a > 0, ∀ᶠ n in atTop, a ≤ pair (fun k ↦ (m k).1) (cfreq c n))
    {l : ℂ} (hl : AsympRegressive m l) :
    l ∈ S T ↔ ∀ v ∈ limitVectors c, l ∈ region m v := by
  rw [mem_S_iff_functional D h hlen hl, eventually_neg_iff]
  exact forall₂_congr fun v _ ↦ (mem_region_iff hl v).symm

/-- A coordinate stays away from zero iff it is positive at every limiting vector. -/
theorem eventually_pos_iff (c : ℕ → ι) (k : ι) :
    (∃ δ > 0, ∀ᶠ n in atTop, δ ≤ cfreq c n k) ↔ ∀ v ∈ limitVectors c, 0 < v k := by
  have h := eventually_neg_iff c (fun j ↦ if j = k then -1 else 0)
  have hp : ∀ v : ι → ℝ, pair (fun j ↦ if j = k then (-1 : ℝ) else 0) v = -v k := fun v ↦ by
    simp [pair]
  simpa only [hp, neg_le_neg_iff, neg_lt_zero] using h

/-- **Theorem 3.1, corrected.** If every asymptotic graininess keeps a positive frequency, the
region of exponential stability is the *intersection* of the regions (2.7) over all limiting
vectors of coupled frequencies. The paper prints a union. -/
theorem S_eq_iInter_cluster (h : Labelling D.g m c)
    (hlen : ∃ a > 0, ∀ᶠ n in atTop, a ≤ pair (fun k ↦ (m k).1) (cfreq c n))
    (hpos : ∀ v ∈ limitVectors c, ∀ k, 0 < v k) :
    S T = ⋂ v ∈ limitVectors c, region m v := by
  ext l
  rw [mem_iInter₂]
  by_cases hl : AsympRegressive m l
  · exact mem_S_iff_forall_cluster D h hlen hl
  · unfold AsympRegressive at hl
    push Not at hl
    obtain ⟨k, hk, hz⟩ := hl
    exact iff_of_true (mem_S_of_zero D h hk hz ((eventually_pos_iff c k).2 fun v hv ↦ hpos v hv k))
      fun v hv ↦ mem_region_of_zero hk hz (hpos v hv k).ne'

/-! ### Frequencies that move along segments -/

/-- Block structure: `N` lists the block ends, inside each block the label counts are, up to a
bounded error, linear in `n`, and the frequencies at the block ends `N (p j + r)` converge to
`P r`. -/
structure Blocks (c : ℕ → ι) (p : ℕ) (P : Fin p → ι → ℝ) where
  /-- The block ends. -/
  N : ℕ → ℕ
  strictMono : StrictMono N
  /-- The bound for the deviation from linear counts. -/
  C : ℝ
  linear : ∀ j n, N j ≤ n → n ≤ N (j + 1) → ∃ θ ∈ Icc (0 : ℝ) 1,
    (n : ℝ) = (1 - θ) * N j + θ * N (j + 1) ∧
    ∀ k, |n * cfreq c n k - ((1 - θ) * (N j * cfreq c (N j) k) +
      θ * (N (j + 1) * cfreq c (N (j + 1)) k))| ≤ C
  tendsto : ∀ r : Fin p, Tendsto (fun j ↦ cfreq c (N (p * j + r))) atTop (𝓝 (P r))

/-- With a block structure, a linear functional need only be tested at the `P r`. -/
theorem Blocks.eventually_neg_iff {p : ℕ} (hp : 0 < p) {P : Fin p → ι → ℝ} (B : Blocks c p P)
    (a : ι → ℝ) :
    (∃ α > 0, ∀ᶠ n in atTop, pair a (cfreq c n) ≤ -α) ↔ ∀ r, pair a (P r) < 0 := by
  have hsub : ∀ r : Fin p, Tendsto (fun j ↦ B.N (p * j + r)) atTop atTop := fun r ↦
    B.strictMono.tendsto_atTop.comp (tendsto_atTop_mono
      (fun j ↦ (Nat.le_mul_of_pos_left j hp).trans (Nat.le_add_right _ _)) tendsto_id)
  constructor
  · intro h r
    exact (ErgodicPSW.eventually_neg_iff c a).1 h _ ((B.tendsto r).mapClusterPt.of_comp (hsub r))
  · intro h
    haveI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    obtain ⟨r₀, hr₀⟩ := Finite.exists_max fun r ↦ pair a (P r)
    set α := -pair a (P r₀) / 2
    have hα : 0 < α := by have := h r₀; simp only [α]; linarith
    -- at the block ends the functional is eventually `≤ -α`
    have h1 : ∀ᶠ j in atTop, ∀ r : Fin p, pair a (cfreq c (B.N (p * j + r))) < -α := by
      refine eventually_all.2 fun r ↦ ?_
      refine (((continuous_pair a).tendsto _).comp (B.tendsto r)).eventually_lt_const ?_
      have := hr₀ r; simp only [α] at hα ⊢; linarith
    obtain ⟨J, hJ⟩ := eventually_atTop.1 h1
    have h2 : ∀ i ≥ p * J, pair a (cfreq c (B.N i)) < -α := fun i hi ↦ by
      have := hJ (i / p) ((Nat.le_div_iff_mul_le hp).2 (by linarith)) ⟨i % p, Nat.mod_lt _ hp⟩
      simpa [Nat.div_add_mod] using this
    set A := ∑ k, |a k|
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hC : 0 ≤ |B.C| := abs_nonneg _
    refine ⟨α / 2, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (B.N (p * J)), eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (|B.C| * A) / α)] with n hn hn0 hn1
    -- the block of `n`
    have hex : ∃ i, n < B.N (i + 1) := ⟨n, (Nat.lt_succ_self n).trans_le (B.strictMono.id_le _)⟩
    classical
    obtain ⟨i, hi1, hi2⟩ : ∃ i, B.N i ≤ n ∧ n < B.N (i + 1) := by
      refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
      rcases h3 : Nat.find hex with _ | i
      · exact (B.strictMono.monotone (Nat.zero_le _)).trans hn
      · exact not_lt.1 (Nat.find_min hex (by omega))
    have hiJ : p * J ≤ i := by
      by_contra hlt
      have := B.strictMono.monotone (show i + 1 ≤ p * J by omega)
      omega
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hθn, hθ⟩ := B.linear i n hi1 hi2.le
    have h4 := h2 i hiJ
    have h5 := h2 (i + 1) (by omega)
    have h6 : n * pair a (cfreq c n) ≤ (1 - θ) * (B.N i * pair a (cfreq c (B.N i))) +
        θ * (B.N (i + 1) * pair a (cfreq c (B.N (i + 1)))) + |B.C| * A := by
      simp only [pair, A, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h7 := (hθ k).trans (le_abs_self B.C)
      have h8 := mul_le_mul_of_nonneg_right h7 (abs_nonneg (a k))
      rw [← abs_mul] at h8
      have h9 := (le_abs_self _).trans h8
      linarith
    have hn' : (0 : ℝ) < n := by positivity
    have h7 : (1 - θ) * (B.N i * pair a (cfreq c (B.N i))) ≤ (1 - θ) * (B.N i * -α) := by
      have := sub_nonneg.2 hθ1
      gcongr
    have h8 : θ * (B.N (i + 1) * pair a (cfreq c (B.N (i + 1)))) ≤ θ * (B.N (i + 1) * -α) := by
      gcongr
    have h9 : 2 * (|B.C| * A) ≤ n * α := (div_le_iff₀ hα).1 hn1
    have h10 : n * pair a (cfreq c n) ≤ n * (-(α / 2)) := by
      have : (1 - θ) * (B.N i * -α) + θ * (B.N (i + 1) * -α) = -α * n := by rw [hθn]; ring
      linarith
    exact le_of_mul_le_mul_left h10 hn'

/-- **Theorem 3.1, corrected, with finitely many regions.** If the coupled frequencies move along
segments between block ends whose frequency vectors converge to `P 0, …, P (p-1)`, then `S(T)` is
the intersection of the `p` regions `region m (P r)`. -/
theorem S_eq_iInter_blocks (h : Labelling D.g m c)
    (hlen : ∃ a > 0, ∀ᶠ n in atTop, a ≤ pair (fun k ↦ (m k).1) (cfreq c n))
    {p : ℕ} (hp : 0 < p) {P : Fin p → ι → ℝ} (B : Blocks c p P) (hpos : ∀ r k, 0 < P r k) :
    S T = ⋂ r, region m (P r) := by
  ext l
  rw [mem_iInter]
  by_cases hl : AsympRegressive m l
  · rw [mem_S_iff_functional D h hlen hl, B.eventually_neg_iff hp]
    exact forall_congr' fun r ↦ (mem_region_iff hl _).symm
  · unfold AsympRegressive at hl
    push Not at hl
    obtain ⟨k, hk, hz⟩ := hl
    refine iff_of_true (mem_S_of_zero D h hk hz ?_)
      fun r ↦ mem_region_of_zero hk hz (hpos r k).ne'
    have h1 := (B.eventually_neg_iff hp (fun j ↦ if j = k then -1 else 0)).2 fun r ↦ by
      simpa [pair] using hpos r k
    simpa [pair] using h1

end ErgodicPSW
