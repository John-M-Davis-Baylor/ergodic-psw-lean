/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Patterns
import TimeScales.Examples

/-!
# Worked examples of Sections 1 and 2

* The examples after Definition 1.1: `ℝ`, `ℤ`, `q^ℤ ∪ {0}` (`example_1_1_real`, `example_1_1_int`,
  `example_1_1_quantum`), and `P_{a,b}` through `Decomposition.definition_1_1`.
* `quantum_asymptotic`: extended graininesses that tend to infinity have no asymptotic value.
* `example_2_2_region`: the time scale (2.2), with its intervals corrected, has the region
  `{|1 + λ| < 1}`.
* **Example 2.1**: `pab_region`, `T2_region`, `T3_region`, `T4_region`.
-/

open Set Filter Topology

namespace ErgodicPSW

open TimeScale PSW

/-! ### Maximal intervals after Definition 1.1 -/

/-- The maximal interval of `ℝ` through any point is `ℝ`. -/
theorem example_1_1_real (t : ℝ) : IsMaximalInterval reals t univ :=
  Or.inr ⟨sigma_reals t, ⟨mem_univ _, fun _ _ ↦ trivial, ordConnected_univ,
    fun u _ ↦ sigma_reals u⟩, fun _ _ ↦ subset_univ _⟩

/-- The maximal intervals of `ℤ` are the `[n, n + 1)`. -/
theorem example_1_1_int (n : ℤ) : IsMaximalInterval integers n (Ico (n : ℝ) (n + 1)) :=
  Or.inl ⟨intCast_mem_integers n, by rw [sigma_integers]; linarith, by rw [sigma_integers]⟩

/-- In `q^ℤ ∪ {0}` the nonzero points have the maximal intervals `[qⁿ, qⁿ⁺¹)`. -/
theorem example_1_1_quantum {q : ℝ} (hq : 1 < q) (n : ℤ) :
    IsMaximalInterval (qClosure q hq) (q ^ n) (Ico (q ^ n) (q ^ (n + 1))) := by
  have h : q ^ n < q ^ (n + 1) := zpow_lt_zpow_right₀ hq (by omega)
  exact Or.inl ⟨zpow_mem_qClosure hq n, by rwa [sigma_qClosure_zpow], by rw [sigma_qClosure_zpow]⟩

/-- In `q^ℤ ∪ {0}` the maximal interval of `0` is degenerate. -/
theorem example_1_1_quantum_zero {q : ℝ} (hq : 1 < q) :
    IsMaximalInterval (qClosure q hq) 0 {0} := by
  have hq0 : 0 < q := by linarith
  refine Or.inr ⟨sigma_qClosure_zero hq, ⟨rfl, ?_, ordConnected_singleton, ?_⟩, fun J hJ u hu ↦ ?_⟩
  · rintro _ rfl; exact zero_mem_qClosure hq
  · rintro _ rfl; exact sigma_qClosure_zero hq
  · by_contra hne
    have h1 : u = 0 ∨ ∃ n : ℤ, q ^ n = u := hJ.subset hu
    rcases h1 with rfl | ⟨n, rfl⟩
    · exact hne rfl
    · have h2 := hJ.dense _ hu
      rw [sigma_qClosure_zpow] at h2
      exact (zpow_lt_zpow_right₀ hq (show n < n + 1 by omega)).ne' h2

/-- Extended graininesses that tend to infinity, such as `(q - 1) qⁿ` on `q^ℕ`, have no
asymptotic value: `M_∞ = ∅`. -/
theorem quantum_asymptotic {g : ℕ → ℝ × Bool} (h : Tendsto (fun n ↦ (g n).1) atTop atTop) :
    asymptotic g = ∅ := by
  refine eq_empty_of_forall_notMem fun m hm ↦ ?_
  obtain ⟨n, h1, h2⟩ := ((mem_asymptotic_iff.1 hm 1 one_pos).and_eventually
    (h.eventually_ge_atTop (m.1 + 1))).exists
  linarith [(abs_lt.1 h1.1).2]

/-- `M_∞ = ∅` for the graininesses of `q^ℕ`. -/
theorem quantum_asymptotic_nat {q : ℝ} (hq : 1 < q) :
    asymptotic (fun n ↦ ((qNumbers q hq).μ (q ^ n), false)) = ∅ := by
  refine quantum_asymptotic ?_
  simp only [mu_qNumbers]
  exact (tendsto_pow_atTop_atTop_of_one_lt hq).const_mul_atTop (by linarith)

/-! ### Periodic time scales -/

/-- **Definition 2.3(1)**: if `sₙ₊ₖ = sₙ`, the endpoints of the maximal intervals repeat with the
period `p = s₀ + ⋯ + s_{K-1}`. -/
theorem periodic_shift {T : TimeScale} (D : Decomposition T) {K : ℕ}
    (h : ∀ n, D.g (n + K) = D.g n) (n : ℕ) :
    D.t (n + K) = D.t n + ∑ i ∈ Finset.range K, D.s i := by
  induction n with
  | zero => rw [D.sum_s, zero_add]; ring
  | succ n ih =>
    have h1 : D.s (n + K) = D.s n := congrArg Prod.fst (h n)
    simp only [Decomposition.s] at h1 ih ⊢
    rw [show n + 1 + K = n + K + 1 by ring]
    linarith

/-! ### `P_{a,b}` -/

/-- The alternating labels `0, 1, 0, 1, …`. -/
def alt (n : ℕ) : Fin 2 := if n % 2 = 0 then 0 else 1

theorem alt_period (i : ℕ) : alt (i + 2) = alt i := by simp [alt]

theorem alt_count (k : Fin 2) (n : ℕ) : cycleCount {i | alt i = k} 2 n = ![1, 1] k := by
  rw [cycleCount_of_periodic alt_period]; fin_cases k <;> rfl

/-- The extended graininesses `a*, b, a*, b, …` of `P_{a,b}`. -/
noncomputable def pab (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : GrainSeq where
  s n := if n % 2 = 0 then a else b
  star n := decide (n % 2 = 0)
  pos n := by split_ifs <;> assumption
  tendsto := tendsto_sum_of_le (lt_min ha hb) fun n ↦ by
    split_ifs; exacts [min_le_left _ _, min_le_right _ _]
  maximal n h := by simp at h ⊢; omega

theorem pab_isPeriodic {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsPeriodic (pab a b ha hb).D.g :=
  ⟨2, two_pos, fun n ↦ by simp [GrainSeq.D_g, pab]⟩

/-- `S(P_{a,b}) = {exp(a Re λ) |1 + b λ| < 1}`. -/
theorem pab_region {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    S (pab a b ha hb).T = {l | Real.exp (a * l.re) * ‖1 + (b : ℂ) * l‖ < 1} := by
  rw [cyclic_region (pab a b ha hb).D (m := ![(a, true), (b, false)])
    (c := alt) (d := ![1, 1])
    (labelling_of_eq fun n ↦ ?_) two_pos alt_count (fun k ↦ by fin_cases k <;> simp)
    (by simp [pair, Fin.sum_univ_two]; linarith)]
  · ext l
    simp [region, Finset.sum_filter, Finset.prod_filter, Fin.sum_univ_two, Fin.prod_univ_two]
  · rw [GrainSeq.D_g]; by_cases h : n % 2 = 0 <;> simp [pab, alt, h]

/-! ### `T₂` -/

/-- The labels `1, 1, 2, 1, 1, 2, …` of the graininesses of `T₂ = {0, 1, 2, 4, 5, 6, 8, …}`. -/
def c2 (n : ℕ) : Fin 2 := if n % 3 = 2 then 1 else 0

noncomputable def G2 : GrainSeq :=
  GrainSeq.ofLabels ![1, 2] (fun k ↦ by fin_cases k <;> simp) c2

theorem T2_isPeriodic : IsPeriodic G2.D.g :=
  ⟨3, three_pos, fun n ↦ by simp [GrainSeq.D_g, G2, GrainSeq.ofLabels, c2]⟩

/-- **Example 2.1(1), `T₂`**: the weighting pattern is `2 : 1`. -/
theorem T2_region : S G2.T = {l | ‖1 + l‖ ^ 2 * ‖1 + 2 * l‖ < 1} := by
  have hper : ∀ i, c2 (i + 3) = c2 i := fun i ↦ by simp [c2]
  rw [cyclic_region G2.D (m := ![(1, false), (2, false)]) (c := c2) (d := ![2, 1])
    (labelling_of_eq fun n ↦ ?_) three_pos
    (fun k n ↦ by rw [cycleCount_of_periodic hper]; fin_cases k <;> rfl)
    (fun k ↦ by fin_cases k <;> simp) (by simp [pair, Fin.sum_univ_two])]
  · ext l
    simp [region, Finset.sum_filter, Finset.prod_filter, Fin.sum_univ_two, Fin.prod_univ_two]
  · rw [GrainSeq.D_g]; by_cases h : n % 3 = 2 <;> simp [G2, GrainSeq.ofLabels, c2, h]

/-! ### `T₃` -/

/-- The values `1*, 2, 1` of the extended graininesses of `T₃`. -/
def val3 : Fin 3 → ℝ × Bool := ![(1, true), (2, false), (1, false)]

/-- **Example 2.1(2)**: any time scale whose extended graininesses `1*, 2, 1` occur, in any order,
once in every cycle of three terms has the same region. -/
theorem T3_region {T : TimeScale} (D : Decomposition T) {c : ℕ → Fin 3}
    (hg : ∀ n, D.g n = val3 (c n)) (hc : ∀ k n, cycleCount {i | c i = k} 3 n = 1) :
    S T = {l | Real.exp l.re * (‖1 + 2 * l‖ * ‖1 + l‖) < 1} := by
  rw [cyclic_region D (labelling_of_eq hg) three_pos hc (fun _ ↦ one_pos)
    (by simp [pair, val3, Fin.sum_univ_three]; norm_num)]
  ext l
  simp only [region, mem_ofPred_eq, Real.rpow_natCast, Finset.sum_filter, Finset.prod_filter,
    Fin.sum_univ_three, Fin.prod_univ_three]
  simp [val3]

/-- `T₃` is regular. -/
theorem T3_isRegular {T : TimeScale} (D : Decomposition T) {c : ℕ → Fin 3}
    (hg : ∀ n, D.g n = val3 (c n)) (hc : ∀ k n, cycleCount {i | c i = k} 3 n = 1) :
    IsRegular D.g :=
  cyclic_isRegular (labelling_of_eq hg)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp [val3] at h ⊢) three_pos hc
    fun _ ↦ one_pos

/-! ### `T₄` -/

/-- The graininesses of `T₄`, with `i = n + 1`: `4i²/(i²+1)`, `5i/(5i+3)`, `2`, `2eⁱ/(eⁱ+1)`. -/
noncomputable def s4 (n : ℕ) : ℝ :=
  if n % 4 = 0 then 4 * ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) ^ 2 + 1)
  else if n % 4 = 1 then 5 * ((n : ℝ) + 1) / (5 * ((n : ℝ) + 1) + 3)
  else if n % 4 = 2 then 2
  else 2 * Real.exp (n + 1) / (Real.exp (n + 1) + 1)

/-- The labels `4, 1, 2, 2` of the graininesses of `T₄`. -/
def c4 (n : ℕ) : Fin 3 := if n % 4 = 0 then 2 else if n % 4 = 1 then 0 else 1

theorem half_le_s4 (n : ℕ) : 1 / 2 ≤ s4 n := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have he := Real.one_le_exp (show (0 : ℝ) ≤ n + 1 by positivity)
  unfold s4
  split_ifs
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [le_div_iff₀ (by positivity)]; linarith
  · norm_num
  · rw [le_div_iff₀ (by positivity)]; linarith

noncomputable def G4 : GrainSeq where
  s := s4
  star _ := false
  pos n := by linarith [half_le_s4 n]
  tendsto := tendsto_sum_of_le one_half_pos half_le_s4
  maximal := by simp

/-- The values `1, 2, 4`. -/
def val4 : Fin 3 → ℝ × Bool := ![(1, false), (2, false), (4, false)]

/-- `a x / (x + b) → a` in the form `|a x / (x + b) - a| = a b / (x + b)`. -/
theorem tendsto_ratio {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) (a b : ℝ) :
    Tendsto (fun n ↦ a * x n / (x n + b)) atTop (𝓝 a) := by
  have h1 : Tendsto (fun n ↦ a - a * b / (x n + b)) atTop (𝓝 (a - 0)) :=
    tendsto_const_nhds.sub ((tendsto_atTop_add_const_right _ b hx).const_div_atTop _)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hx.eventually_gt_atTop (-b)] with n hn
  have : x n + b ≠ 0 := by linarith
  field_simp; ring

theorem labelling4 : Labelling G4.D.g val4 c4 := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 := tendsto_ratio ((tendsto_pow_atTop two_ne_zero).comp hn) 4 1
  have h2 := tendsto_ratio (hn.const_mul_atTop (show (0 : ℝ) < 5 by norm_num)) 1 3
  have h3 := tendsto_ratio (Real.tendsto_exp_atTop.comp hn) 2 1
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 h1 ε hε, Metric.tendsto_nhds.1 h2 ε hε,
    Metric.tendsto_nhds.1 h3 ε hε] with n h1 h2 h3
  simp only [Function.comp_apply, Real.dist_eq, one_mul] at h1 h2 h3
  rw [GrainSeq.D_g]
  refine ⟨?_, ?_⟩
  · simp only [G4, s4, c4]
    split_ifs
    · simpa [val4] using h1
    · simpa [val4] using h2
    · simpa [val4] using hε
    · simpa [val4] using h3
  · simp only [G4, c4]
    split_ifs <;> rfl

theorem c4_period (i : ℕ) : c4 (i + 4) = c4 i := by simp [c4]

theorem c4_count (k : Fin 3) (n : ℕ) : cycleCount {i | c4 i = k} 4 n = ![1, 2, 1] k := by
  rw [cycleCount_of_periodic c4_period]; fin_cases k <;> rfl

/-- **Example 2.1(3)**: `T₄` is regular. -/
theorem T4_isRegular : IsRegular G4.D.g :=
  cyclic_isRegular labelling4
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp [val4] at h ⊢ <;> norm_num at h)
    four_pos c4_count fun k ↦ by fin_cases k <;> simp

/-- **Example 2.3(2)**: the weighting pattern of `T₄` is `1 : 2 : 1`. -/
theorem T4_region : S G4.T = {l | ‖1 + l‖ * ‖1 + 2 * l‖ ^ 2 * ‖1 + 4 * l‖ < 1} := by
  rw [cyclic_region G4.D labelling4 four_pos c4_count (fun k ↦ by fin_cases k <;> simp)
    (by simp [pair, val4, Fin.sum_univ_three]; norm_num)]
  ext l
  simp only [region, mem_ofPred_eq, Real.rpow_natCast, Finset.sum_filter, Finset.prod_filter,
    Fin.sum_univ_three, Fin.prod_univ_three]
  simp [val4]

/-! ### The time scale (2.2) -/

/-- The extended graininesses `1*, 1, 0.9*, 0.1, 0.81*, 0.19, …` of (2.2), that is of
`[0,1] ∪ ⋃ₙ [n+1, n+1+0.9ⁿ]`. The first gap, from `1` to `2`, has length `1`. -/
noncomputable def G22 : GrainSeq where
  s n := if n % 2 = 0 then (9 / 10) ^ (n / 2) else if n = 1 then 1 else 1 - (9 / 10) ^ (n / 2)
  star n := decide (n % 2 = 0)
  pos n := by
    split_ifs with h1 h2
    · positivity
    · exact one_pos
    · exact sub_pos.2 (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  tendsto := by
    refine tendsto_atTop_mono' _ ?_ ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (Nat.tendsto_div_const_atTop two_ne_zero))
    refine Eventually.of_forall fun n ↦ ?_
    have hs : ∀ k : ℕ, (k : ℝ) ≤ ∑ i ∈ Finset.range (2 * k), (if i % 2 = 0 then (9 / 10 : ℝ) ^ (i / 2)
        else if i = 1 then 1 else 1 - (9 / 10) ^ (i / 2)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
        have e1 : (2 * k) % 2 = 0 := by omega
        have e2 : ¬ (2 * k + 1) % 2 = 0 := by omega
        have e3 : (2 * k + 1) / 2 = k := by omega
        have e4 : 2 * k / 2 = k := by omega
        have : (0 : ℝ) < (9 / 10) ^ k := by positivity
        rw [if_pos e1, if_neg e2, e3, e4]
        push_cast
        split_ifs <;> linarith
    refine (hs (n / 2)).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 (by omega)) fun i _ _ ↦ ?_)
    split_ifs
    · positivity
    · exact zero_le_one
    · exact sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  maximal n h := by simp at h ⊢; omega

/-- The interval lengths of (2.2) tend to `0`, and the gaps tend to `1`. -/
theorem labelling22 : Labelling G22.D.g ![(0, true), (1, false)] alt := by
  have h0 : Tendsto (fun n : ℕ ↦ (9 / 10 : ℝ) ^ (n / 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Nat.tendsto_div_const_atTop two_ne_zero)
  intro ε hε
  filter_upwards [h0.eventually_lt_const hε, eventually_gt_atTop 1] with n h1 h2
  have h3 : (0 : ℝ) < (9 / 10) ^ (n / 2) := by positivity
  rw [GrainSeq.D_g]
  by_cases h : n % 2 = 0
  · refine ⟨?_, by simp [G22, alt, h]⟩
    simp only [G22, alt, h, if_true, Matrix.cons_val_zero, sub_zero]
    rwa [abs_of_pos h3]
  · refine ⟨?_, by simp [G22, alt, h]⟩
    simp only [G22, alt, h, if_false, h2.ne', Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_lt]; constructor <;> linarith

/-- **The example (2.2)**, with its intervals corrected. The interval lengths tend to `0` and do
not contribute: the region is the Hilger disk `{|1 + λ| < 1}`. -/
theorem example_2_2_region : S G22.T = {l | ‖1 + l‖ < 1} := by
  rw [cyclic_region G22.D labelling22 two_pos alt_count (fun k ↦ by fin_cases k <;> simp)
    (by simp [pair, Fin.sum_univ_two])]
  ext l
  simp [region, Finset.sum_filter, Finset.prod_filter, Fin.sum_univ_two, Fin.prod_univ_two]

end ErgodicPSW
