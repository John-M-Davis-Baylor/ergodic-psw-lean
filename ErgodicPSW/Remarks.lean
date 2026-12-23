/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Algorithm
import ErgodicPSW.Example31
import ErgodicPSW.Examples
import ErgodicPSW.Irregular
import ErgodicPSW.Unbounded
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Remarks and computations between the numbered results

This module contains the claims that the paper makes in passing.

## Main statements

* `example_2_2_limit`, `example_2_2_setTendsto`: the sets `Eₙ` of (2.2) converge to the Hilger disk,
  up to boundary points. The exact limit is the closed disk without `0`.
* `periodic_iff`: Definition 2.3(1) agrees with `p`-periodicity of the time scale.
* `IsRegular.relFreq_rational`: the relative frequencies of a regular time scale are rational.
* `ones_values`, `ends6_values`, `ends5_values`, `T6_frequencies`: the numbers in Example 2.2.
* `T1_counts`, `T2_counts`, `T4_counts`: the coupled partial frequencies in Example 2.3.
* `example_3_1_subset`: the inclusion of `S(T)` in the union of five regions in Example 3.1.
* `growing_unbounded`: the unbounded solutions in the example after Theorem 2.2.
* `T6_growth`: the growth factor in the example after Theorem 3.1.
-/

open Set Filter Topology

namespace ErgodicPSW

open TimeScale PSW

/-! ### The sets `Eₙ` of (2.2) -/

/-- The set `Eₙ` of all `λ` for which the sum in (2.1) over the terms `q, …, n - 1` is negative. The
index `q` stands for the choice of `t₀`. -/
def partialRegion {T : TimeScale} (D : Decomposition T) (q n : ℕ) : Set ℂ :=
  {l | ∑ i ∈ Finset.Ico q n, weight l (D.g i) < 0}

theorem partialRegion_of_mem_S {T : TimeScale} (D : Decomposition T) {l : ℂ} (hl : l ∈ S T)
    (h : ¬∃ᶠ n in atTop, D.star n = false ∧ 1 + (D.s n : ℂ) * l = 0) (q : ℕ) :
    ∀ᶠ n in atTop, l ∈ partialRegion D q n := by
  obtain ⟨α, hα, h1⟩ := ((D.mem_S_iff l).1 hl).resolve_left h
  have h2 := D.tendsto.eventually_gt_atTop
    (D.t 0 - (∑ i ∈ Finset.range q, weight l (D.g i)) / α)
  filter_upwards [h1, h2, eventually_ge_atTop q] with n h1 h2 h3
  change ∑ i ∈ Finset.Ico q n, weight l (D.g i) < 0
  rw [Finset.sum_Ico_eq_sub _ h3]
  have h4 : -(∑ i ∈ Finset.range q, weight l (D.g i)) < (D.t n - D.t 0) * α := by
    rw [← div_lt_iff₀ hα, neg_div]; linarith
  linarith

theorem G22_singular (l : ℂ) :
    ¬∃ᶠ n in atTop, G22.D.star n = false ∧ 1 + (G22.D.s n : ℂ) * l = 0 := by
  intro h
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := (h.and_eventually (eventually_gt_atTop 1)).exists
  obtain ⟨k, ⟨h4, h5⟩, h6⟩ := (h.and_eventually (eventually_gt_atTop (n + 1))).exists
  have hl : l ≠ 0 := by rintro rfl; simp at h2
  have h7 : (G22.D.s n : ℂ) = G22.D.s k :=
    mul_right_cancel₀ hl (add_left_cancel (h2.trans h5.symm))
  have h8 : G22.D.s n = G22.D.s k := by exact_mod_cast h7
  rw [G22.D_s, G22.D_s] at h8
  have h9 : n % 2 ≠ 0 := by simpa [G22] using h1
  have h10 : k % 2 ≠ 0 := by simpa [G22] using h4
  simp only [G22, h9, h10, ite_false, h3.ne', (show k ≠ 1 by omega)] at h8
  have h11 : ((9 : ℝ) / 10) ^ (k / 2) < (9 / 10) ^ (n / 2) :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

/-- **The limit of the sets `Eₙ` for (2.2).** Every point of the open Hilger disk lies in `Eₙ` for all
large `n`, and every point outside the closed disk lies in `Eₙ` for only finitely many `n`. This
holds for every choice of `t₀`. -/
theorem example_2_2_limit (q : ℕ) (l : ℂ) :
    (‖1 + l‖ < 1 → ∀ᶠ n in atTop, l ∈ partialRegion G22.D q n) ∧
    (1 < ‖1 + l‖ → ∀ᶠ n in atTop, l ∉ partialRegion G22.D q n) := by
  constructor
  · intro h
    exact partialRegion_of_mem_S _ (by rw [example_2_2_region]; exact h) (G22_singular l) q
  · intro h
    have hreg : AsympRegressive ![((0 : ℝ), true), (1, false)] l := by
      intro k hk h0
      fin_cases k
      · simp at hk
      · have h0 : 1 + ((1 : ℝ) : ℂ) * l = 0 := h0
        rw [Complex.ofReal_one, one_mul] at h0
        rw [h0, norm_zero] at h; linarith
    have h1 := labelling22.average (F := weight l) fun k ↦ continuousAt_weight (hreg k)
    have h2 : Tendsto (cfreq alt) atTop (𝓝 fun k ↦ ((![1, 1] k : ℕ) : ℝ) / (2 : ℕ)) :=
      tendsto_pi_nhds.2 fun k ↦ tendsto_freq_of_cycleCount two_pos (alt_count k)
    have h3 := h1.add (((continuous_pair fun k ↦
      weight l ((![((0 : ℝ), true), (1, false)] : Fin 2 → ℝ × Bool) k)).tendsto _).comp h2)
    have h4 : 0 < Real.log ‖1 + l‖ := Real.log_pos h
    have h5 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, weight l (G22.D.g i)) atTop
        (𝓝 (Real.log ‖1 + l‖ / 2)) := by
      refine (h3.congr fun n ↦ sub_add_cancel _ _).trans_eq (congrArg 𝓝 ?_)
      simp [pair, Fin.sum_univ_two]; ring
    have h6 := (tendsto_const_div_atTop_nhds_zero_nat
      (∑ i ∈ Finset.range q, weight l (G22.D.g i))).eventually_lt_const (half_pos h4)
    filter_upwards [h5.eventually_const_lt (half_lt_self (half_pos h4) |>.trans_le le_rfl),
      (tendsto_const_div_atTop_nhds_zero_nat
        (∑ i ∈ Finset.range q, weight l (G22.D.g i))).eventually_lt_const
        (half_pos (half_pos h4)), eventually_ge_atTop q, eventually_gt_atTop 0] with n h7 h8 h9 h10
    change ¬∑ i ∈ Finset.Ico q n, weight l (G22.D.g i) < 0
    rw [Finset.sum_Ico_eq_sub _ h9, not_lt, sub_nonneg]
    have h11 : (0 : ℝ) < n := by exact_mod_cast h10
    rw [inv_mul_eq_div] at h7
    exact ((div_lt_div_iff_of_pos_right h11).1 (h8.trans h7)).le

/-- On the boundary of the Hilger disk every point except `0` lies in all later `Eₙ`. -/
theorem example_2_2_boundary (q : ℕ) {l : ℂ} (hl : ‖1 + l‖ = 1) (h0 : l ≠ 0) :
    ∀ᶠ n in atTop, l ∈ partialRegion G22.D q n := by
  have hsq : ∀ s : ℝ, ‖1 + (s : ℂ) * l‖ ^ 2 = 1 + 2 * s * l.re + s ^ 2 * ‖l‖ ^ 2 := fun s ↦ by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have h1 := hsq 1
  rw [Complex.ofReal_one, one_mul, hl] at h1
  have h2 : 0 < ‖l‖ ^ 2 := by positivity
  have hre : l.re < 0 := by linarith
  have hle : ∀ i, weight l (G22.D.g i) ≤ 0 := by
    intro i
    rw [GrainSeq.D_g]
    cases h : G22.star i
    · rw [weight_false]
      refine Real.log_nonpos (norm_nonneg _) ?_
      have hs := G22.pos i
      have hs1 : G22.s i ≤ 1 := by
        have : i % 2 ≠ 0 := by simpa [G22] using h
        simp only [G22, this, ite_false]
        split_ifs
        · exact le_rfl
        · linarith [show (0 : ℝ) < (9 / 10) ^ (i / 2) by positivity]
      rw [← sq_le_one_iff₀ (norm_nonneg _), hsq]
      nlinarith [mul_nonneg (mul_nonneg hs.le (sub_nonneg.2 hs1)) h2.le]
    · rw [weight_true]
      exact (mul_neg_of_pos_of_neg (G22.pos i) hre).le
  filter_upwards [eventually_ge_atTop (q + 2)] with n hn
  change ∑ i ∈ Finset.Ico q n, weight l (G22.D.g i) < 0
  refine Finset.sum_neg' (fun i _ ↦ hle i) ⟨q + q % 2, Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
  have h3 : G22.star (q + q % 2) = true := by simp only [G22, decide_eq_true_eq]; omega
  rw [GrainSeq.D_g, h3, weight_true]
  exact mul_neg_of_pos_of_neg (G22.pos _) hre

/-- **The limit of the sets `Eₙ` for (2.2), exactly**: the closed Hilger disk without the point `0`,
for every choice of `t₀`. -/
theorem example_2_2_setTendsto (q : ℕ) :
    SetTendsto (partialRegion G22.D q) ({l | ‖1 + l‖ ≤ 1} \ {0}) := by
  constructor
  · rintro l ⟨h1, h2⟩
    rcases (show ‖1 + l‖ ≤ 1 from h1).lt_or_eq with h1 | h1
    · exact (example_2_2_limit q l).1 h1
    · exact example_2_2_boundary q h1 h2
  · intro l hl
    by_cases h0 : l = 0
    · refine Eventually.of_forall fun n ↦ ?_
      change ¬∑ i ∈ Finset.Ico q n, weight l (G22.D.g i) < 0
      rw [Finset.sum_eq_zero fun i _ ↦ by simp [weight, h0]]
      exact lt_irrefl _
    · exact (example_2_2_limit q l).2 (not_le.1 fun h ↦ hl ⟨h, h0⟩)

/-! ### Periodic time scales -/

/-- **Definition 2.3(1) and `p`-periodic time scales.** Suppose that `T` has a least point `t₀`, and
that `t₀ + p` is the left endpoint of the maximal interval with index `K`. Then `sₙ₊ₖ = sₙ` for all
`n` (with the same asterisks) if and only if `t + p ∈ T` and `μ(t + p) = μ(t)` for all `t ∈ T`. -/
theorem periodic_iff {T : TimeScale} (D : Decomposition T) (hmin : ∀ u ∈ T, D.t 0 ≤ u) {K : ℕ}
    {p : ℝ} (hp : D.t K = D.t 0 + p) :
    (∀ n, D.g (n + K) = D.g n) ↔ ∀ u ∈ T, u + p ∈ T ∧ T.μ (u + p) = T.μ u := by
  have hmu : ∀ {n : ℕ}, D.star n = true → ∀ u, D.t n ≤ u → u < D.t (n + 1) → T.μ u = 0 :=
    fun h u h1 h2 ↦ (T.mu_eq_zero_iff u).2 (D.sigma_dense h h1 h2)
  constructor
  · intro h u hu
    have hshift : ∀ n, D.t (n + K) = D.t n + p := fun n ↦ by
      rw [periodic_shift D h, D.sum_s, hp]; ring
    have hstar : ∀ n, D.star (n + K) = D.star n := fun n ↦ congrArg Prod.snd (h n)
    have hs : ∀ n, D.s (n + K) = D.s n := fun n ↦ congrArg Prod.fst (h n)
    obtain ⟨n, h1, h2⟩ := D.exists_block (hmin u hu)
    cases hn : D.star n
    · obtain rfl := D.eq_of_jump hn hu h1 h2
      rw [← hshift]
      exact ⟨D.mem _, by rw [D.mu_jump hn, D.mu_jump ((hstar n).trans hn), hs]⟩
    · have hn' := (hstar n).trans hn
      have h3 : D.t (n + K) ≤ u + p := by rw [hshift]; linarith
      have h4 : u + p < D.t (n + K + 1) := by
        rw [show n + K + 1 = n + 1 + K by ring, hshift]; linarith
      exact ⟨D.interval _ hn' ⟨h3, h4.le⟩, by rw [hmu hn u h1 h2, hmu hn' _ h3 h4]⟩
  · intro h
    have hpos : ∀ n, D.star n = false → 0 < T.μ (D.t n) := fun n hn ↦ by
      rw [D.mu_jump hn]; exact D.s_pos n
    have hstar0 : ∀ n, D.star n = true → T.μ (D.t n) = 0 := fun n hn ↦
      hmu hn _ le_rfl (D.lt_succ n)
    have key : ∀ n, D.t (n + K) = D.t n + p →
        D.star (n + K) = D.star n ∧ D.t (n + 1 + K) = D.t (n + 1) + p := by
      intro n hn
      have h1 := (h _ (D.mem n)).2
      rw [← hn] at h1
      rw [show n + 1 + K = n + K + 1 by ring]
      cases h2 : D.star n <;> cases h3 : D.star (n + K)
      · refine ⟨rfl, ?_⟩
        rw [D.mu_jump h2, D.mu_jump h3] at h1
        simp only [Decomposition.s] at h1
        linarith
      · have := hpos n h2; have := hstar0 _ h3; linarith
      · have := hstar0 n h2; have := hpos _ h3; linarith
      · refine ⟨rfl, ?_⟩
        have h4 := hpos _ (D.maximal _ h2)
        have h5 := hpos _ (D.maximal _ h3)
        obtain ⟨h6, h7⟩ := h _ (D.mem (n + 1))
        rcases lt_trichotomy (D.t (n + K + 1)) (D.t (n + 1) + p) with h8 | h8 | h8
        · -- the later endpoint is a shifted point of the interval
          have h9 : D.t (n + K + 1) - p ∈ Ico (D.t n) (D.t (n + 1)) := by
            constructor
            · have := D.lt_succ (n + K); linarith
            · linarith
          have h10 := (h _ (D.interval n h2 (Ico_subset_Icc_self h9))).2
          rw [sub_add_cancel, hmu h2 _ h9.1 h9.2] at h10
          linarith
        · exact h8
        · have h9 := hmu h3 (D.t (n + 1) + p) (by rw [hn]; linarith [D.lt_succ n]) h8
          linarith
    have hall : ∀ n, D.t (n + K) = D.t n + p := by
      intro n
      induction n with
      | zero => rw [zero_add, hp]
      | succ n ih => exact (key n ih).2
    intro n
    refine Prod.ext ?_ (key n (hall n)).1
    change D.t (n + K + 1) - D.t (n + K) = D.t (n + 1) - D.t n
    rw [show n + K + 1 = n + 1 + K by ring, hall, hall]; ring

/-! ### Frequencies -/

/-- The relative frequencies of a regular time scale are rational. -/
theorem IsRegular.relFreq_rational {g : ℕ → ℝ × Bool} (h : IsRegular g) {m : ℝ × Bool}
    (hm : m ∈ asymptotic g) : ∃ r : ℚ, relFreq g m = r := by
  obtain ⟨K, Sm, d, h⟩ := h
  exact ⟨d m / K, by rw [h.relFreq_eq hm]; push_cast; rfl⟩

/-- The frequency `1/π` of `T₅` is irrational. -/
theorem T5_relFreq_irrational : Irrational (relFreq G5.D.g (twoGrain 0)) := by
  rw [T5_relFreq_one, one_div]; exact irrational_pi.inv

/-- `⌊10ⁿ/π⌋` for `n = 1, 2, 3, 4`. -/
theorem ones_values : ones 1 = 3 ∧ ones 2 = 31 ∧ ones 3 = 318 ∧ ones 4 = 3183 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have h0 := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [ones, Nat.floor_eq_iff (by positivity), le_div_iff₀ h0, div_lt_iff₀ h0]
    constructor <;> norm_num at * <;> linarith

/-- The strands of `T₆` in Example 2.2 end after `3, 10, 38, 100, 387, 1000, 3865` terms. -/
theorem ends6_values : ends6 1 = 3 ∧ ends6 2 = 10 ∧ ends6 3 = 38 ∧ ends6 4 = 100 ∧
    ends6 5 = 387 ∧ ends6 6 = 1000 ∧ ends6 7 = 3865 := by
  obtain ⟨h1, h2, h3, h4⟩ := ones_values
  simp [ends6, dec, h1, h2, h3, h4, ones_zero]

/-- The strands of `T₅` in Example 2.2 end after `7, 10, 72, 100, 713, 1000` terms. -/
theorem ends5_values : ends5 1 = 7 ∧ ends5 2 = 10 ∧ ends5 3 = 72 ∧ ends5 4 = 100 ∧
    ends5 5 = 713 ∧ ends5 6 = 1000 := by
  obtain ⟨h1, h2, h3, h4⟩ := ones_values
  simp [ends5, dec, h1, h2, h3, ones_zero]

/-- The partial frequencies `1, 31/38, 318/387, 3183/3865` of the graininess `1` in `T₆`. -/
theorem T6_frequencies : cfreq c6 3 0 = 1 ∧ cfreq c6 38 0 = 31 / 38 ∧
    cfreq c6 387 0 = 318 / 387 ∧ cfreq c6 3865 0 = 3183 / 3865 := by
  obtain ⟨h1, h2, h3, h4⟩ := ones_values
  have e0 := cnt6_odd 0
  have e1 := cnt6_odd 1
  have e2 := cnt6_odd 2
  have e3 := cnt6_odd 3
  norm_num [dec, h1, h2, h3, h4, ones_zero] at e0 e1 e2 e3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [cfreq_eq]
  · rw [e0]; norm_num
  · rw [e1]; norm_num
  · rw [e2]; norm_num
  · rw [e3]; norm_num

theorem cnt_add_mul_period {ι : Type*} [DecidableEq ι] {f : ℕ → ι} {q : ℕ}
    (hf : ∀ i, f (i + q) = f i) (a r : ℕ) (k : ι) :
    cnt f (a + r * q) k = cnt f a k + r * cnt f q k := by
  induction r with
  | zero => simp
  | succ r ih => rw [add_mul, one_mul, ← add_assoc, cnt_add_period hf, ih]; ring

/-- **Example 2.3, `T₁`.** With `r + 1` in place of `r`: at the `(r+1)`-st member of the first kind there
are `2r + 1` terms, `r + 1` and `r` of the two kinds. At the `r`-th member of the second kind
there are `2r` terms, `r` of each kind. -/
theorem T1_counts (r : ℕ) (k : Fin 2) :
    cnt alt (1 + r * 2) k = ![r + 1, r] k ∧ cnt alt (0 + r * 2) k = ![r, r] k := by
  rw [cnt_add_mul_period alt_period, cnt_add_mul_period alt_period]
  have h1 : ∀ k, cnt alt 1 k = ![1, 0] k := by decide
  have h2 : ∀ k, cnt alt 2 k = ![1, 1] k := by decide
  rw [h1, h2]
  constructor <;> fin_cases k <;> simp [cnt] <;> ring

/-- **Example 2.3, `T₂`.** With `r + 1` in place of `r`: at the end of strand `r + 1` of the
graininess `1` there are `3r + 2` terms, `2(r + 1)` and `r` of the two kinds. At the `r`-th member of
the second kind there are `3r` terms, `2r` and `r` of the two kinds. -/
theorem T2_counts (r : ℕ) (k : Fin 2) :
    cnt c2 (2 + r * 3) k = ![2 * (r + 1), r] k ∧ cnt c2 (0 + r * 3) k = ![2 * r, r] k := by
  have hp : ∀ i, c2 (i + 3) = c2 i := fun i ↦ by simp [c2]
  rw [cnt_add_mul_period hp, cnt_add_mul_period hp]
  have h1 : ∀ k, cnt c2 2 k = ![2, 0] k := by decide
  have h2 : ∀ k, cnt c2 3 k = ![2, 1] k := by decide
  rw [h1, h2]
  constructor <;> fin_cases k <;> simp [cnt] <;> ring

/-- **Example 2.3, `T₄`.** The counts of the terms near `1, 2, 4` at the ends of the strands, with
`r + 1` in place of `r`: after `4r + 2`, `4(r + 1)` and `4r + 1` terms. -/
theorem T4_counts (r : ℕ) (k : Fin 3) :
    cnt c4 (2 + r * 4) k = ![r + 1, 2 * r, r + 1] k ∧
    cnt c4 (4 + r * 4) k = ![r + 1, 2 * (r + 1), r + 1] k ∧
    cnt c4 (1 + r * 4) k = ![r, 2 * r, r + 1] k := by
  rw [cnt_add_mul_period c4_period, cnt_add_mul_period c4_period, cnt_add_mul_period c4_period]
  have h1 : ∀ k, cnt c4 1 k = ![0, 0, 1] k := by decide
  have h2 : ∀ k, cnt c4 2 k = ![1, 0, 1] k := by decide
  have h3 : ∀ k, cnt c4 4 k = ![1, 2, 1] k := by decide
  rw [h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases k <;> simp <;> ring

/-! ### Example 3.1 -/

/-- **Example 3.1.** The region is contained in the union of the regions of `P_{3,5}`, `P_{4,5}`,
`ℤ`, `2ℤ` and `5ℤ`. -/
theorem example_3_1_subset : S G31.T ⊆
    {l | Real.exp (3 * l.re) * ‖1 + 5 * l‖ < 1} ∪ {l | Real.exp (4 * l.re) * ‖1 + 5 * l‖ < 1} ∪
      {l | ‖1 + l‖ < 1} ∪ {l | ‖1 + 2 * l‖ < 1} ∪ {l | ‖1 + 5 * l‖ < 1} := by
  intro l hl
  rw [example_3_1_region] at hl
  have h : Real.exp (7 * l.re) * (‖1 + l‖ * ‖1 + 2 * l‖ * ‖1 + 5 * l‖ ^ 2) < 1 := hl.1.1
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := hcon
  refine absurd h (not_lt.2 ?_)
  rw [show 7 * l.re = 3 * l.re + 4 * l.re by ring, Real.exp_add,
    show Real.exp (3 * l.re) * Real.exp (4 * l.re) * (‖1 + l‖ * ‖1 + 2 * l‖ * ‖1 + 5 * l‖ ^ 2) =
      Real.exp (3 * l.re) * ‖1 + 5 * l‖ * (Real.exp (4 * l.re) * ‖1 + 5 * l‖) *
        (‖1 + l‖ * ‖1 + 2 * l‖) by ring]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2)
    (one_le_mul_of_one_le_of_one_le h3 h4)

/-! ### Growth of solutions -/

/-- At a jump of size `s` a solution of `x^Δ = λ x` is multiplied by `1 + s λ`. -/
theorem solution_step {T : TimeScale} (D : Decomposition T) {l : ℂ} {x : ℝ → ℂ} {n : ℕ}
    (hn : D.star n = false) (hx : T.HasDeltaDerivAt x (l * x (D.t n)) (D.t n)) :
    x (D.t (n + 1)) = (1 + (D.s n : ℂ) * l) * x (D.t n) := by
  have h := hx.apply_sigma (D.mem n)
  rw [D.jump n hn] at h
  have h2 : T.μ (D.t n) = D.s n := D.mu_jump hn
  rw [h2] at h
  rw [h, Complex.real_smul]; ring

/-- The solution of `x^Δ = λ x` on a purely discrete time scale. -/
theorem solution_eq_prod {T : TimeScale} (D : Decomposition T) (hstar : ∀ n, D.star n = false)
    {l : ℂ} {x : ℝ → ℂ} {q : ℕ}
    (hx : ∀ n ≥ q, T.HasDeltaDerivAt x (l * x (D.t n)) (D.t n)) (n : ℕ) :
    x (D.t (q + n)) = (∏ i ∈ Finset.range n, (1 + (D.s (q + i) : ℂ) * l)) * x (D.t q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, solution_step D (hstar _) (hx _ (by omega)), ih, Finset.prod_range_succ]; ring

/-- For the graininesses `1, 1, 1, 2, 1, 3, …` and `λ = -1/2`, the solution that starts after the gap
of size `2` has grown by the factor `k!/4ᵏ` after `2k` more steps. -/
theorem growing_solution {x : ℝ → ℂ}
    (hx : ∀ n ≥ 4, growing.T.HasDeltaDerivAt x (-(1 / 2) * x (growing.D.t n)) (growing.D.t n))
    (k : ℕ) : ‖x (growing.D.t (4 + 2 * k))‖ = k.factorial / 4 ^ k * ‖x (growing.D.t 4)‖ := by
  rw [solution_eq_prod growing.D (fun _ ↦ rfl) hx, norm_mul]
  congr 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      norm_mul, norm_mul, ih]
    have h1 : growing.D.s (4 + 2 * k) = 1 := by
      rw [GrainSeq.D_s]; simp only [growing]; rw [ite_eq_left (by omega)]
    have h2 : growing.D.s (4 + (2 * k + 1)) = k + 3 := by
      rw [GrainSeq.D_s]; simp only [growing]
      rw [ite_eq_right (by omega), show (4 + (2 * k + 1)) / 2 = k + 2 by omega]; push_cast; ring
    rw [h1, h2, show (1 : ℂ) + ((1 : ℝ) : ℂ) * -(1 / 2) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) + ((k + 3 : ℝ) : ℂ) * -(1 / 2) = ((-((k + 1) / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (by positivity), Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring

/-- **The example after Theorem 2.2**: these solutions are unbounded. -/
theorem growing_unbounded {x : ℝ → ℂ}
    (hx : ∀ n ≥ 4, growing.T.HasDeltaDerivAt x (-(1 / 2) * x (growing.D.t n)) (growing.D.t n))
    (h0 : x (growing.D.t 4) ≠ 0) :
    Tendsto (fun k ↦ ‖x (growing.D.t (4 + 2 * k))‖) atTop atTop := by
  have h1 : Tendsto (fun k : ℕ ↦ (k.factorial : ℝ) / 4 ^ k) atTop atTop := by
    have h2 := FloorSemiring.tendsto_pow_div_factorial_atTop (4 : ℝ)
    have h3 : Tendsto (fun k : ℕ ↦ (4 : ℝ) ^ k / k.factorial) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall fun k ↦ by
        change (0 : ℝ) < 4 ^ k / k.factorial; positivity⟩
    refine h3.inv_tendsto_nhdsGT_zero.congr fun k ↦ ?_
    simp
  exact (h1.atTop_mul_const (norm_pos_iff.2 h0)).congr fun k ↦ (growing_solution hx k).symm

theorem T6_prod (n : ℕ) : ‖∏ i ∈ Finset.range n, (1 + (G6.D.s i : ℂ) * (-(3 / 2)))‖ =
    2⁻¹ ^ cnt c6 n 0 * 2 ^ cnt c6 n 1 := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    have hs : G6.D.s n = twoVal (c6 n) := congrArg Prod.fst (G6_g n)
    rw [Finset.prod_range_succ, norm_mul, ih, cnt_succ, cnt_succ, hs]
    have h1 : ‖(1 : ℂ) + ((1 : ℝ) : ℂ) * -(3 / 2)‖ = 2⁻¹ := by
      rw [show (1 : ℂ) + ((1 : ℝ) : ℂ) * -(3 / 2) = -(1 / 2) by push_cast; ring, norm_neg]; simp
    have h2 : ‖(1 : ℂ) + ((2 : ℝ) : ℂ) * -(3 / 2)‖ = 2 := by
      rw [show (1 : ℂ) + ((2 : ℝ) : ℂ) * -(3 / 2) = -2 by push_cast; ring, norm_neg]; simp
    generalize c6 n = k
    fin_cases k
    · change _ * ‖(1 : ℂ) + ((1 : ℝ) : ℂ) * -(3 / 2)‖ = _
      rw [h1]; simp [pow_succ]; ring
    · change _ * ‖(1 : ℂ) + ((2 : ℝ) : ℂ) * -(3 / 2)‖ = _
      rw [h2]; simp [pow_succ]; ring

/-- **The example after Theorem 3.1.** On `T₆` with `λ = -3/2`, a solution has grown by the factor
`2 ^ (10ʲ - 2 ⌊10ʲ/π⌋)` after `10ʲ` steps. -/
theorem T6_growth {x : ℝ → ℂ}
    (hx : ∀ n, G6.T.HasDeltaDerivAt x (-(3 / 2) * x (G6.D.t n)) (G6.D.t n)) {j : ℕ} (hj : 0 < j) :
    ‖x (G6.D.t (10 ^ j))‖ = 2 ^ (10 ^ j - 2 * ones j) * ‖x (G6.D.t 0)‖ := by
  have h1 := solution_eq_prod G6.D (fun _ ↦ rfl) (q := 0) (fun n _ ↦ hx n) (10 ^ j)
  rw [zero_add] at h1
  simp only [zero_add] at h1
  rw [h1, norm_mul, T6_prod]
  congr 1
  have h2 : dec j = 10 ^ j := by simp [dec, hj.ne']
  have h3 := cnt6_even j
  rw [h2] at h3
  have h4 : cnt c6 (10 ^ j) 0 + cnt c6 (10 ^ j) 1 = 10 ^ j := by
    have := sum_cfreq c6 (n := 10 ^ j) (by positivity)
    rw [Fin.sum_univ_two, cfreq_eq, cfreq_eq, ← add_div, div_eq_one_iff_eq (by positivity)] at this
    exact_mod_cast this
  have h5 : 2 * ones j ≤ 10 ^ j := by
    have h6 := ones_le j
    have h7 : (10 : ℝ) ^ j / Real.pi ≤ 10 ^ j / 2 := by
      gcongr; linarith [Real.pi_gt_three]
    have h8 : (2 * ones j : ℝ) ≤ 10 ^ j := by linarith
    exact_mod_cast h8
  rw [h3] at h4 ⊢
  rw [show cnt c6 (10 ^ j) 1 = ones j + (10 ^ j - 2 * ones j) by omega, pow_add, ← mul_assoc,
    ← mul_pow]
  norm_num

/-- After `1000` steps, `318` of size `1` and `682` of size `2`, the factor is `2 ^ 364`. -/
theorem T6_growth_1000 {x : ℝ → ℂ}
    (hx : ∀ n, G6.T.HasDeltaDerivAt x (-(3 / 2) * x (G6.D.t n)) (G6.D.t n)) :
    cnt c6 1000 0 = 318 ∧ ‖x (G6.D.t 1000)‖ = 2 ^ 364 * ‖x (G6.D.t 0)‖ := by
  have h1 := T6_growth hx (j := 3) (by norm_num)
  have h2 := cnt6_even 3
  rw [ones_values.2.2.1] at h1 h2
  exact ⟨by simpa [dec] using h2, by norm_num at h1 ⊢; exact h1⟩

end ErgodicPSW
