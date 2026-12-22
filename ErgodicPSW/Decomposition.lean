/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import PSW.StabilitySet

/-!
# Maximal intervals and extended graininesses (Jackson–Davis, Section 1)

> B. J. Jackson, J. M. Davis, *An ergodic approach to Pötzsche–Siegmund–Wirth's region of
> exponential stability*, Nonlinear Analysis: Hybrid Systems **36** (2020), 100848.

## Main definitions

* `ErgodicPSW.IsMaximalInterval T t I` (**Definition 1.1**).
* `ErgodicPSW.Decomposition T`: the ordered decomposition `T ∩ [t₀, ∞) = I₀ ∪ I₁ ∪ ⋯` into
  maximal intervals `Iₙ = [tₙ, tₙ₊₁) ∩ T`. The block `n` is either an interval of right-dense
  points (`star n = true`, the paper's asterisk) or a single forward jump.
* `ErgodicPSW.Decomposition.s`: the extended graininesses `sₙ = tₙ₊₁ - tₙ`.

## Main statements

* `definition_1_1`: the blocks are maximal intervals in the sense of Definition 1.1.
* `definition_1_2`: `sₙ = μ_Δ(Iₙ)`.
* `Decomposition.integral_eq_sum`, `Decomposition.mem_S_iff`: equation (2.1), which turns the
  `Δ`-integral in the PSW condition into sums over the extended graininesses.
-/

open Set Filter Topology MeasureTheory

namespace ErgodicPSW

open TimeScale PSW

/-- `I` is an interval of `T` containing `t` with no right-scattered points. -/
structure IsDenseInterval (T : TimeScale) (t : ℝ) (I : Set ℝ) : Prop where
  mem : t ∈ I
  subset : I ⊆ (T : Set ℝ)
  ordConnected : I.OrdConnected
  dense : ∀ u ∈ I, T.σ u = u

/-- **Definition 1.1.** A maximal interval containing `t`: `[t, σ(t))` if `t` is right-scattered,
and otherwise the largest interval of `T` through `t` without right-scattered points. -/
def IsMaximalInterval (T : TimeScale) (t : ℝ) (I : Set ℝ) : Prop :=
  (t ∈ T ∧ t < T.σ t ∧ I = Ico t (T.σ t)) ∨
    (T.σ t = t ∧ IsDenseInterval T t I ∧ ∀ J, IsDenseInterval T t J → J ⊆ I)

/-- Maximal intervals are unique. -/
theorem IsMaximalInterval.unique {T : TimeScale} {t : ℝ} {I J : Set ℝ}
    (hI : IsMaximalInterval T t I) (hJ : IsMaximalInterval T t J) : I = J := by
  rcases hI with ⟨-, h1, rfl⟩ | ⟨h1, hI, hI'⟩ <;> rcases hJ with ⟨-, h2, rfl⟩ | ⟨h2, hJ, hJ'⟩
  · rfl
  · exact absurd h2 h1.ne'
  · exact absurd h1 h2.ne'
  · exact (hJ' _ hI).antisymm (hI' _ hJ)

/-- An ordered decomposition of a time scale, from `t 0` on, into maximal intervals. -/
structure Decomposition (T : TimeScale) where
  /-- The left endpoints of the maximal intervals. -/
  t : ℕ → ℝ
  /-- `star n` marks the blocks that consist of right-dense points. -/
  star : ℕ → Bool
  strictMono : StrictMono t
  tendsto : Tendsto t atTop atTop
  mem : ∀ n, t n ∈ T
  interval : ∀ n, star n = true → Icc (t n) (t (n + 1)) ⊆ (T : Set ℝ)
  jump : ∀ n, star n = false → T.σ (t n) = t (n + 1)
  /-- Two consecutive dense blocks would not be maximal. -/
  maximal : ∀ n, star n = true → star (n + 1) = false

namespace Decomposition

variable {T : TimeScale} (D : Decomposition T)

/-- **Definition 1.2.** The extended graininesses `sₙ`. -/
def s (n : ℕ) : ℝ := D.t (n + 1) - D.t n

theorem lt_succ (n : ℕ) : D.t n < D.t (n + 1) := D.strictMono n.lt_succ_self

theorem s_pos (n : ℕ) : 0 < D.s n := sub_pos.2 (D.lt_succ n)

theorem sum_s (n : ℕ) : ∑ i ∈ Finset.range n, D.s i = D.t n - D.t 0 := by
  simp only [s]; exact Finset.sum_range_sub D.t n

include D in
theorem unboundedAbove : UnboundedAbove T := fun r ↦ by
  obtain ⟨n, hn⟩ := (D.tendsto.eventually_gt_atTop r).exists
  exact ⟨_, D.mem n, hn⟩

/-- **Definition 1.2**: `sₙ` is the `Δ`-measure of the `n`-th maximal interval. -/
theorem _root_.ErgodicPSW.definition_1_2 (n : ℕ) :
    T.deltaMeasure (Ico (D.t n) (D.t (n + 1))) = ENNReal.ofReal (D.s n) :=
  T.deltaMeasure_Ico (D.mem n) (D.mem _)

theorem mu_jump {n : ℕ} (h : D.star n = false) : T.μ (D.t n) = D.s n := by
  simp [TimeScale.μ, D.jump n h, s]

theorem sigma_dense {n : ℕ} (h : D.star n = true) {u : ℝ} (h1 : D.t n ≤ u)
    (h2 : u < D.t (n + 1)) : T.σ u = u := by
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (T.le_sigma u)
  have hm : min (u + ε / 2) (D.t (n + 1)) ∈ T :=
    D.interval n h ⟨le_min (by linarith) (h1.trans h2.le), min_le_right _ _⟩
  calc T.σ u ≤ _ := T.sigma_le_of_lt hm (lt_min (by linarith) h2)
    _ ≤ u + ε / 2 := min_le_left _ _
    _ < u + ε := by linarith

theorem eq_of_jump {n : ℕ} (h : D.star n = false) {u : ℝ} (hu : u ∈ T) (h1 : D.t n ≤ u)
    (h2 : u < D.t (n + 1)) : u = D.t n := by
  rcases h1.eq_or_lt with h1 | h1
  · exact h1.symm
  · exact absurd hu (T.not_mem_of_lt_of_lt_sigma h1 (by rwa [D.jump n h]))

/-- Every `u ≥ t 0` lies in a block. -/
theorem exists_block {u : ℝ} (hu : D.t 0 ≤ u) : ∃ n, D.t n ≤ u ∧ u < D.t (n + 1) := by
  classical
  have hex : ∃ n, u < D.t n := (D.tendsto.eventually_gt_atTop u).exists
  have h0 : Nat.find hex ≠ 0 := fun h ↦ by
    have := Nat.find_spec hex; rw [h] at this; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨k, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
  have := Nat.find_spec hex
  rwa [hk] at this

/-- **Definition 1.1**: the `n`-th block is a maximal interval at each of its points. For the
first block we need that `t 0` is the least point of `T`. -/
theorem _root_.ErgodicPSW.definition_1_1 {n : ℕ} (hn : 0 < n ∨ ∀ u ∈ T, D.t 0 ≤ u) {u : ℝ}
    (hu : u ∈ T) (h1 : D.t n ≤ u) (h2 : u < D.t (n + 1)) :
    IsMaximalInterval T u (Ico (D.t n) (D.t (n + 1))) := by
  cases h : D.star n
  · obtain rfl := D.eq_of_jump h hu h1 h2
    exact Or.inl ⟨D.mem n, by rw [D.jump n h]; exact h2, by rw [D.jump n h]⟩
  · refine Or.inr ⟨D.sigma_dense h h1 h2, ⟨⟨h1, h2⟩, ?_, ordConnected_Ico, ?_⟩, ?_⟩
    · exact fun v hv ↦ D.interval n h ⟨hv.1, hv.2.le⟩
    · exact fun v hv ↦ D.sigma_dense h hv.1 hv.2
    · intro J hJ v hv
      constructor
      · by_contra hlt
        push Not at hlt
        rcases n with _ | k
        · exact absurd (hn.resolve_left (lt_irrefl 0) v (hJ.subset hv)) (not_le.2 hlt)
        · have hk : D.star k = false := by
            by_contra hk
            have := D.maximal k (by simpa using hk)
            simp [h] at this
          have hw : max v ((D.t k + D.t (k + 1)) / 2) ∈ J := by
            refine hJ.ordConnected.out hv hJ.mem ⟨le_max_left _ _, max_le (hlt.le.trans h1) ?_⟩
            linarith [D.lt_succ k]
          refine T.not_mem_of_lt_of_lt_sigma (t := D.t k) ?_ ?_ (hJ.subset hw)
          · exact lt_max_of_lt_right (by linarith [D.lt_succ k])
          · rw [D.jump k hk]; exact max_lt hlt (by linarith [D.lt_succ k])
      · by_contra hge
        push Not at hge
        have hw : D.t (n + 1) ∈ J := hJ.ordConnected.out hJ.mem hv ⟨h2.le, hge⟩
        have := hJ.dense _ hw
        rw [D.jump _ (D.maximal n h)] at this
        exact (D.lt_succ (n + 1)).ne' this

/-- The blocks cover `T ∩ [t 0, ∞)`. -/
theorem iUnion_blocks : ⋃ n, (Ico (D.t n) (D.t (n + 1)) ∩ T) = (T : Set ℝ) ∩ Ici (D.t 0) := by
  ext u
  simp only [mem_iUnion, mem_inter_iff, mem_Ico, mem_Ici]
  constructor
  · rintro ⟨n, ⟨h1, _⟩, h3⟩
    exact ⟨h3, (D.strictMono.monotone n.zero_le).trans h1⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨n, h3, h4⟩ := D.exists_block h2
    exact ⟨n, ⟨h3, h4⟩, h1⟩

end Decomposition

/-! ### Equation (2.1) -/

/-- The contribution of one maximal interval to the integral in (C1): `s Re λ` for an interval of
length `s`, and `log |1 + s λ|` for a jump of size `s`. As everywhere in Lean, `log 0 = 0`. -/
noncomputable def weight (l : ℂ) (g : ℝ × Bool) : ℝ :=
  if g.2 then g.1 * l.re else Real.log ‖1 + (g.1 : ℂ) * l‖

@[simp] theorem weight_true (l : ℂ) (a : ℝ) : weight l (a, true) = a * l.re := by simp [weight]

@[simp] theorem weight_false (l : ℂ) (a : ℝ) :
    weight l (a, false) = Real.log ‖1 + (a : ℂ) * l‖ := by simp [weight]

namespace Decomposition

variable {T : TimeScale} (D : Decomposition T)

/-- The `n`-th extended graininess together with its asterisk. -/
def g (n : ℕ) : ℝ × Bool := (D.s n, D.star n)

theorem isRdContinuous (l : ℂ) : T.IsRdContinuous (hilgerRealPart T fun _ ↦ l) :=
  isRdContinuous_hilgerRealPart (isRdContinuous_const _ l)

/-- On a dense block the integral grows linearly. -/
theorem integral_dense (l : ℂ) {n : ℕ} (h : D.star n = true) {u : ℝ} (hu : u ∈ T)
    (h1 : D.t n ≤ u) (h2 : u ≤ D.t (n + 1)) :
    T.deltaIntegral (hilgerRealPart T fun _ ↦ l) (D.t n) u = (u - D.t n) * l.re := by
  rw [T.deltaIntegral_of_le _ h1]
  have : ∫ v in Ico (D.t n) u, hilgerRealPart T (fun _ ↦ l) v ∂T.deltaMeasure =
      ∫ _v in Ico (D.t n) u, l.re ∂T.deltaMeasure := by
    refine setIntegral_congr_fun measurableSet_Ico fun v hv ↦ ?_
    have := (T.mu_eq_zero_iff v).2 (D.sigma_dense h hv.1 (hv.2.trans_le h2))
    simp [hilgerRealPart, this]
  rw [this, ← T.deltaIntegral_of_le _ h1, T.deltaIntegral_const (D.mem n) hu, smul_eq_mul]

/-- The integral over one maximal interval. -/
theorem integral_block (l : ℂ) (n : ℕ) :
    T.deltaIntegral (hilgerRealPart T fun _ ↦ l) (D.t n) (D.t (n + 1)) = weight l (D.g n) := by
  cases h : D.star n
  · rw [← D.jump n h, T.deltaIntegral_sigma _ (D.mem n), D.mu_jump h, hilgerRealPart,
      D.mu_jump h, logRate_of_ne_zero (D.s_pos n).ne', smul_eq_mul,
      mul_div_cancel₀ _ (D.s_pos n).ne', g, h, weight_false]
  · rw [D.integral_dense l h (D.mem _) (D.lt_succ n).le le_rfl, g, h, weight_true, s]

/-- **Equation (2.1)**, for the integral: a sum over the extended graininesses. -/
theorem integral_eq_sum (l : ℂ) (n : ℕ) :
    T.deltaIntegral (hilgerRealPart T fun _ ↦ l) (D.t 0) (D.t n) =
      ∑ i ∈ Finset.range n, weight l (D.g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← D.integral_block, T.deltaIntegral_add_adjacent
      (isRdContinuous l) (D.mem _) (D.mem _) (D.mem _)]

/-- The upper bounds for (C1) need only be tested at the endpoints of maximal intervals. -/
theorem integral_le (l : ℂ) {α : ℝ} {N : ℕ}
    (h : ∀ n ≥ N, ∑ i ∈ Finset.range n, weight l (D.g i) ≤ -α * (D.t n - D.t 0)) {u : ℝ}
    (hu : u ∈ T) (hN : D.t N ≤ u) :
    T.deltaIntegral (hilgerRealPart T fun _ ↦ l) (D.t 0) u ≤ -α * (u - D.t 0) := by
  obtain ⟨n, h1, h2⟩ := D.exists_block ((D.strictMono.monotone N.zero_le).trans hN)
  have hn : N ≤ n := by
    by_contra hlt
    have := D.strictMono.monotone (show n + 1 ≤ N by omega)
    linarith
  have hA := h n hn
  have hB := h (n + 1) (by omega)
  rw [← D.integral_eq_sum] at hA hB
  rw [← T.deltaIntegral_add_adjacent (isRdContinuous l) (D.mem 0) (D.mem n) (D.mem _)] at hB
  cases hs : D.star n
  · rw [D.eq_of_jump hs hu h1 h2]; exact hA
  · rw [D.integral_dense l hs (D.mem _) (D.lt_succ n).le le_rfl] at hB
    rw [← T.deltaIntegral_add_adjacent (isRdContinuous l) (D.mem 0) (D.mem n) hu,
      D.integral_dense l hs hu h1 h2.le]
    set A := T.deltaIntegral (hilgerRealPart T fun _ ↦ l) (D.t 0) (D.t n)
    rcases le_total (l.re + α) 0 with hc | hc
    · nlinarith
    · nlinarith

/-- Moving the base point of the averages changes them by `O(1/t)`. -/
theorem exists_bound_iff (l : ℂ) (k : ℕ) :
    (∃ α > 0, ∀ᶠ t in atTopT T, avgGrowth T l (D.t k) t ≤ -α) ↔
      ∃ α > 0, ∀ᶠ n in atTop, ∑ i ∈ Finset.range n, weight l (D.g i) ≤ -α * (D.t n - D.t 0) := by
  set I := T.deltaIntegral (hilgerRealPart T fun _ ↦ l)
  have hadd : ∀ u ∈ T, I (D.t 0) u = I (D.t 0) (D.t k) + I (D.t k) u := fun u hu ↦
    (T.deltaIntegral_add_adjacent (isRdContinuous l) (D.mem 0) (D.mem k) hu).symm
  set C := I (D.t 0) (D.t k)
  constructor
  · rintro ⟨α, hα, h⟩
    obtain ⟨R, hR⟩ := eventually_atTopT_iff.1 h
    refine ⟨α / 2, by positivity, ?_⟩
    filter_upwards [D.tendsto.eventually_ge_atTop R, D.tendsto.eventually_gt_atTop (D.t k),
      D.tendsto.eventually_ge_atTop (2 * (C + α * D.t k) / α - D.t 0)] with n h1 h2 h3
    have h4 := hR _ (D.mem n) h1
    rw [← D.integral_eq_sum]
    change I _ _ ≤ _
    rw [hadd _ (D.mem n)]
    have h5 : I (D.t k) (D.t n) ≤ -α * (D.t n - D.t k) := by
      unfold avgGrowth at h4
      rw [inv_mul_le_iff₀ (by linarith)] at h4
      linarith
    have h6 : 2 * (C + α * D.t k) ≤ (D.t n + D.t 0) * α := by
      rw [← div_le_iff₀ hα]; linarith
    nlinarith
  · rintro ⟨α, hα, h⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    refine ⟨α / 2, by positivity, eventually_atTopT_iff.2
      ⟨max (max (D.t N) (D.t k + 1)) (2 * (α * D.t 0 - C) / α - D.t k), fun u hu hR ↦ ?_⟩⟩
    have h1 := D.integral_le l hN hu ((le_max_left _ _).trans ((le_max_left _ _).trans hR))
    have h2 : D.t k + 1 ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
    have h3 := (le_max_right _ _).trans hR
    change I _ _ ≤ _ at h1
    rw [hadd _ hu] at h1
    unfold avgGrowth
    rw [inv_mul_le_iff₀ (by linarith)]
    have h6 : 2 * (α * D.t 0 - C) ≤ (u + D.t k) * α := by
      rw [← div_le_iff₀ hα]; linarith
    change I _ _ ≤ _
    nlinarith

/-- **Equation (2.1)**, for the region of exponential stability: `λ ∈ S(T)` iff `1 + sₙ λ = 0`
for infinitely many jumps, or the averages over the extended graininesses are eventually
at most some `-α < 0`. The paper's (C1) asks the averages to be eventually negative, so *all*
large `n` have to satisfy the inequality. -/
theorem mem_S_iff (l : ℂ) : l ∈ S T ↔
    (∃ᶠ n in atTop, D.star n = false ∧ 1 + (D.s n : ℂ) * l = 0) ∨
      ∃ α > 0, ∀ᶠ n in atTop,
        ∑ i ∈ Finset.range n, weight l (D.g i) ≤ -α * (D.t n - D.t 0) := by
  have hzero : ∀ u ∈ T, D.t 0 ≤ u → 1 + (T.μ u : ℂ) * l = 0 →
      ∃ n, u = D.t n ∧ D.star n = false ∧ 1 + (D.s n : ℂ) * l = 0 := by
    intro u hu h0 hz
    obtain ⟨n, h1, h2⟩ := D.exists_block h0
    cases h : D.star n
    · obtain rfl := D.eq_of_jump h hu h1 h2
      exact ⟨n, rfl, h, by rwa [D.mu_jump h] at hz⟩
    · rw [(T.mu_eq_zero_iff u).2 (D.sigma_dense h h1 h2)] at hz
      simp at hz
  by_cases hf : ∃ᶠ n in atTop, D.star n = false ∧ 1 + (D.s n : ℂ) * l = 0
  · refine iff_of_true (Or.inr ⟨?_, fun r ↦ ?_⟩) (Or.inl hf)
    · obtain ⟨n, -, h⟩ := hf.exists
      have him := congrArg Complex.im h
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, zero_add, Complex.zero_im] at him
      exact (mul_eq_zero.1 him).resolve_left (D.s_pos n).ne'
    · obtain ⟨n, ⟨h1, h2⟩, h3⟩ := (hf.and_eventually (D.tendsto.eventually_gt_atTop r)).exists
      exact ⟨_, D.mem n, h3, by rwa [D.mu_jump h1]⟩
  · rw [or_iff_right hf]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.1 hf)
    have hreg : ∀ u ∈ T, D.t N ≤ u → 1 + (T.μ u : ℂ) * l ≠ 0 := by
      intro u hu hNu hz
      obtain ⟨n, rfl, h⟩ := hzero u hu ((D.strictMono.monotone N.zero_le).trans hNu) hz
      exact hN n (D.strictMono.le_iff_le.1 hNu) h
    rw [← D.exists_bound_iff l N, ← gamma_neg_iff]
    constructor
    · rintro (⟨u, hu, hru, hγ⟩ | ⟨-, h⟩)
      · rwa [gamma_indep D.unboundedAbove (D.mem N) hu hreg hru]
      · obtain ⟨u, hu, h1, h2⟩ := h (D.t N)
        exact absurd h2 (hreg u hu h1.le)
    · exact fun h ↦ Or.inl ⟨_, D.mem N, hreg, h⟩

end Decomposition

end ErgodicPSW
