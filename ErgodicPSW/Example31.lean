/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Patterns

/-!
# Example 3.1

An irregular time scale with `M_∞ = {1, 2, 3*, 4*, 5}`. The coupled frequencies have three limiting
vectors at the ends of the blocks:

* `(1, 1, 1, 1, 2)/6` after `6^(m+1)` terms, the paper's `P(m₂)`;
* `(6, 1, 1, 1, 2)/11` after `2·6^m - 6^(m-1)` terms, the paper's `P(m₁)`;
* `(6, 1, 6, 6, 12)/31` after `6^(m+1) - 6^m + 6^(m-1)` terms, the paper's `P(m₃*) = P(m₄*) = P(m₅)`.

These are the vectors printed in the paper. The region of exponential stability is the
*intersection* of the three regions, not their union: `example_3_1_region`.
-/

open Set Filter Topology

namespace ErgodicPSW

open TimeScale PSW

/-- `M_∞ = {1, 2, 3*, 4*, 5}`. -/
def val31 : Fin 5 → ℝ × Bool := ![(1, false), (2, false), (3, true), (4, true), (5, false)]

/-- The labels `3*, 5, 4*, 5` in the middle blocks. -/
def mid (i : ℕ) : Fin 5 := if i % 4 = 0 then 2 else if i % 4 = 2 then 3 else 4

/-- The labels of the extended graininesses; `i` is the paper's `n - 1`. -/
def c31 (i : ℕ) : Fin 5 :=
  if i < 6 then ![2, 0, 3, 4, 4, 1] (Fin.ofNat 6 i)
  else if i < 11 * 6 ^ (Nat.log 6 i - 1) then 0
  else if i < 31 * 6 ^ (Nat.log 6 i - 1) then mid i
  else 1

/-- The extended graininesses of the paper's Example 3.1, with `n = i + 1`. -/
noncomputable def s31 (i : ℕ) : ℝ :=
  if i < 6 then ![7 / 2, 1, 5, 9 / 2, 7 / 4, 2] (Fin.ofNat 6 i)
  else if i < 11 * 6 ^ (Nat.log 6 i - 1) then 1
  else if i < 31 * 6 ^ (Nat.log 6 i - 1) then
    if i % 4 = 0 then 3 + ((i : ℝ) + 1) / (((i : ℝ) + 1) ^ 2 + 1)
    else if i % 4 = 1 then 5 - 1 / ((i : ℝ) + 1 + 1)
    else if i % 4 = 2 then 3 + ((i : ℝ) + 1 + 1) / ((i : ℝ) + 1)
    else 2 + 3 * ((i : ℝ) + 1) ^ 3 / (((i : ℝ) + 1) ^ 3 + 2)
  else 2 - 1 / (3 * ((i : ℝ) + 1) ^ 4 + 1)

theorem one_le_s31 (i : ℕ) : 1 ≤ s31 i := by
  have hi : (0 : ℝ) ≤ i := i.cast_nonneg
  unfold s31
  split_ifs with h1
  · interval_cases i <;> simp [Fin.ofNat] <;> norm_num
  · exact le_rfl
  · have : 0 ≤ ((i : ℝ) + 1) / (((i : ℝ) + 1) ^ 2 + 1) := by positivity
    linarith
  · have : 1 / ((i : ℝ) + 1 + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith
  · have : 0 ≤ ((i : ℝ) + 1 + 1) / ((i : ℝ) + 1) := by positivity
    linarith
  · have : 0 ≤ 3 * ((i : ℝ) + 1) ^ 3 / (((i : ℝ) + 1) ^ 3 + 2) := by positivity
    linarith
  · have : 1 / (3 * ((i : ℝ) + 1) ^ 4 + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [show 0 ≤ 3 * ((i : ℝ) + 1) ^ 4 by positivity])
    linarith

theorem star31_even {i : ℕ} (h : (val31 (c31 i)).2 = true) : i % 2 = 0 := by
  unfold c31 mid at h
  split_ifs at h with h1 <;> first | omega | (simp [val31] at h; done) | skip
  interval_cases i <;> simp [val31, Fin.ofNat] at h ⊢

/-- The time scale of Example 3.1. -/
noncomputable def G31 : GrainSeq where
  s := s31
  star i := (val31 (c31 i)).2
  pos i := by linarith [one_le_s31 i]
  tendsto := tendsto_sum_of_le one_pos one_le_s31
  maximal i h := by
    by_contra h2
    have h3 := star31_even h
    have h4 := star31_even (Bool.eq_true_of_not_eq_false h2)
    omega

theorem labelling31 : Labelling G31.D.g val31 c31 := by
  have hlim : Tendsto (fun i : ℕ ↦ 6 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop _
  intro ε hε
  filter_upwards [hlim.eventually_lt_const hε, eventually_ge_atTop 6] with i h1 h2
  rw [GrainSeq.D_g]
  refine ⟨?_, rfl⟩
  refine lt_of_le_of_lt ?_ h1
  have hx : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hx0 : (0 : ℝ) ≤ 6 / ((i : ℝ) + 1) := by positivity
  change |s31 i - (val31 (c31 i)).1| ≤ _
  have h6 : ¬ i < 6 := by omega
  unfold s31 c31 mid
  generalize (i : ℝ) + 1 = x at *
  have hx' : 0 < x := by linarith
  by_cases a1 : i < 11 * 6 ^ (Nat.log 6 i - 1)
  · simpa [h6, a1, val31] using hx0
  by_cases a2 : i < 31 * 6 ^ (Nat.log 6 i - 1)
  · have h4 := Nat.mod_lt i four_pos
    interval_cases h5 : i % 4
    · simp only [h6, a1, a2, if_false, if_true, val31]
      change |3 + x / (x ^ 2 + 1) - 3| ≤ _
      rw [add_sub_cancel_left, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) hx']
      nlinarith
    · simp only [h6, a1, a2, if_false, if_true, val31, one_ne_zero, OfNat.one_ne_ofNat]
      change |5 - 1 / (x + 1) - 5| ≤ _
      rw [show 5 - 1 / (x + 1) - 5 = -(1 / (x + 1)) by ring, abs_neg, abs_of_pos (by positivity),
        div_le_div_iff₀ (by positivity) hx']
      nlinarith
    · simp only [h6, a1, a2, if_false, if_true, val31, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      change |3 + (x + 1) / x - 4| ≤ _
      rw [show 3 + (x + 1) / x - 4 = 1 / x by field_simp; ring, abs_of_pos (by positivity)]
      gcongr; norm_num
    · simp only [h6, a1, a2, if_false, if_true, val31, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        show ¬ (3 : ℕ) = 2 by norm_num]
      change |2 + 3 * x ^ 3 / (x ^ 3 + 2) - 5| ≤ _
      rw [show 2 + 3 * x ^ 3 / (x ^ 3 + 2) - 5 = -(6 / (x ^ 3 + 2)) by field_simp; ring, abs_neg,
        abs_of_pos (by positivity)]
      gcongr
      nlinarith [pow_pos hx' 2, mul_self_nonneg (x - 1), mul_nonneg hx'.le (mul_self_nonneg (x - 1))]
  · simp only [h6, a1, a2, if_false, val31]
    change |2 - 1 / (3 * x ^ 4 + 1) - 2| ≤ _
    rw [show 2 - 1 / (3 * x ^ 4 + 1) - 2 = -(1 / (3 * x ^ 4 + 1)) by ring, abs_neg,
      abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) hx']
    have : x ≤ x ^ 4 := le_self_pow₀ hx (by norm_num)
    nlinarith

/-! ### Block ends and counts -/

theorem log31 {j i : ℕ} (h1 : 6 * 6 ^ j ≤ i) (h2 : i < 36 * 6 ^ j) : Nat.log 6 i - 1 = j := by
  rw [Nat.log_eq_of_pow_le_of_lt_pow (m := j + 1) (by rw [pow_succ]; omega)
    (by rw [pow_succ, pow_succ]; omega)]
  omega

theorem c31_first {j i : ℕ} (h1 : 6 * 6 ^ j ≤ i) (h2 : i < 11 * 6 ^ j) : c31 i = 0 := by
  have h := Nat.one_le_pow j 6 (by norm_num)
  simp only [c31]
  rw [log31 h1 (by omega), if_neg (by omega), if_pos h2]

theorem c31_mid {j i : ℕ} (h1 : 11 * 6 ^ j ≤ i) (h2 : i < 31 * 6 ^ j) : c31 i = mid i := by
  have h := Nat.one_le_pow j 6 (by norm_num)
  simp only [c31]
  rw [log31 (j := j) (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]

theorem c31_last {j i : ℕ} (h1 : 31 * 6 ^ j ≤ i) (h2 : i < 36 * 6 ^ j) : c31 i = 1 := by
  have h := Nat.one_le_pow j 6 (by norm_num)
  simp only [c31]
  rw [log31 (j := j) (by omega) h2, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The block ends `6·6^j`, `11·6^j`, `31·6^j`. -/
def ends31 (i : ℕ) : ℕ := (if i % 3 = 0 then 6 else if i % 3 = 1 then 11 else 31) * 6 ^ (i / 3)

theorem ends31_0 (j : ℕ) : ends31 (3 * j) = 6 * 6 ^ j := by
  simp [ends31]

theorem ends31_1 (j : ℕ) : ends31 (3 * j + 1) = 11 * 6 ^ j := by
  simp [ends31, show (3 * j + 1) / 3 = j by omega, show (3 * j + 1) % 3 = 1 by omega]

theorem ends31_2 (j : ℕ) : ends31 (3 * j + 2) = 31 * 6 ^ j := by
  simp [ends31, show (3 * j + 2) / 3 = j by omega, show (3 * j + 2) % 3 = 2 by omega]

theorem ends31_3 (j : ℕ) : ends31 (3 * j + 2 + 1) = 36 * 6 ^ j := by
  rw [show 3 * j + 2 + 1 = 3 * (j + 1) by ring, ends31_0, pow_succ]; ring

theorem exists_third (i : ℕ) : ∃ j, i = 3 * j ∨ i = 3 * j + 1 ∨ i = 3 * j + 2 := ⟨i / 3, by omega⟩

theorem ends31_strictMono : StrictMono ends31 := strictMono_nat_of_lt_succ fun i ↦ by
  obtain ⟨j, rfl | rfl | rfl⟩ := exists_third i <;> have h := Nat.one_le_pow j 6 (by norm_num)
  · rw [ends31_0, ends31_1]; omega
  · rw [ends31_1, ends31_2]; omega
  · rw [ends31_2, ends31_3]; omega

theorem mid_period (i : ℕ) : mid (i + 4) = mid i := by simp [mid]

theorem cnt_mid (a t : ℕ) (k : Fin 5) : cnt mid (a + t * 4) k = cnt mid a k + t * cnt mid 4 k := by
  induction t with
  | zero => simp
  | succ t ih => rw [add_mul, one_mul, ← add_assoc, cnt_add_period mid_period, ih]; ring

/-- The weights at the block ends. -/
def w31 : Fin 3 → Fin 5 → ℕ := ![![1, 1, 1, 1, 2], ![6, 1, 1, 1, 2], ![6, 1, 6, 6, 12]]

theorem cnt31_1 {j : ℕ} {k : Fin 5} (h : cnt c31 (6 * 6 ^ j) k = 6 ^ j * w31 0 k) :
    cnt c31 (11 * 6 ^ j) k = 6 ^ j * w31 1 k := by
  rw [cnt_run (fun i ↦ c31_first (j := j)) (by omega) le_rfl, h,
    show 11 * 6 ^ j - 6 * 6 ^ j = 5 * 6 ^ j by omega]
  fin_cases k <;> simp [w31] <;> ring

theorem cnt31_2 {j : ℕ} {k : Fin 5} (h : cnt c31 (6 * 6 ^ j) k = 6 ^ j * w31 0 k) :
    cnt c31 (31 * 6 ^ j) k = 6 ^ j * w31 2 k := by
  have h1 := cnt_sub_cnt (c := c31) (f := mid) (fun i ↦ c31_mid (j := j))
    (show 11 * 6 ^ j ≤ 31 * 6 ^ j by omega) le_rfl k
  rw [cnt31_1 h, show 31 * 6 ^ j = 11 * 6 ^ j + (5 * 6 ^ j) * 4 by ring, cnt_mid] at h1
  rw [show 31 * 6 ^ j = 11 * 6 ^ j + (5 * 6 ^ j) * 4 by ring]
  have h2 : cnt mid 4 k = ![0, 0, 1, 1, 2] k := by fin_cases k <;> rfl
  rw [h2] at h1
  have h3 : 6 ^ j * w31 1 k + 5 * 6 ^ j * ![0, 0, 1, 1, 2] k = 6 ^ j * w31 2 k := by
    fin_cases k <;> simp [w31] <;> ring
  omega

theorem cnt31_0 (j : ℕ) (k : Fin 5) : cnt c31 (6 * 6 ^ j) k = 6 ^ j * w31 0 k := by
  induction j with
  | zero => fin_cases k <;> rfl
  | succ j ih =>
    rw [show 6 * 6 ^ (j + 1) = 36 * 6 ^ j by ring,
      cnt_run (fun i ↦ c31_last (j := j)) (by omega) le_rfl, cnt31_2 ih,
      show 36 * 6 ^ j - 31 * 6 ^ j = 5 * 6 ^ j by omega]
    fin_cases k <;> simp [w31, pow_succ] <;> ring

/-- The three limiting vectors of coupled relative frequencies in Example 3.1. -/
noncomputable def P31 (r : Fin 3) (k : Fin 5) : ℝ := (![6, 11, 31] r)⁻¹ * w31 r k

noncomputable def blocks31 : Blocks c31 3 P31 := by
  refine Blocks.ofPatterns ends31_strictMono four_pos
    (L := fun i ↦ if i % 3 = 0 then fun _ ↦ 0 else if i % 3 = 1 then mid else fun _ ↦ 1)
    (fun i n ↦ ?_) (fun i n h1 h2 ↦ ?_) fun r ↦ ?_
  · split_ifs; exacts [rfl, mid_period n, rfl]
  · obtain ⟨j, rfl | rfl | rfl⟩ := exists_third i
    · rw [ends31_0] at h1; rw [ends31_1] at h2
      simpa using c31_first h1 h2
    · rw [ends31_1] at h1; rw [ends31_2] at h2
      simpa [show (3 * j + 1) % 3 = 1 by omega] using c31_mid h1 h2
    · rw [ends31_2] at h1; rw [ends31_3] at h2
      simpa [show (3 * j + 2) % 3 = 2 by omega] using c31_last h1 h2
  · refine tendsto_const_nhds.congr fun j ↦ ?_
    funext k
    have h6 : (6 : ℝ) ^ j ≠ 0 := by positivity
    rw [cfreq_eq]
    fin_cases r
    · change P31 0 k = cnt c31 (ends31 (3 * j)) k / (ends31 (3 * j) : ℕ)
      rw [ends31_0, cnt31_0]
      change (6 : ℝ)⁻¹ * w31 0 k = _; push_cast; field_simp
    · change P31 1 k = cnt c31 (ends31 (3 * j + 1)) k / (ends31 (3 * j + 1) : ℕ)
      rw [ends31_1, cnt31_1 (cnt31_0 j k)]
      change (11 : ℝ)⁻¹ * w31 1 k = _; push_cast; field_simp
    · change P31 2 k = cnt c31 (ends31 (3 * j + 2)) k / (ends31 (3 * j + 2) : ℕ)
      rw [ends31_2, cnt31_2 (cnt31_0 j k)]
      change (31 : ℝ)⁻¹ * w31 2 k = _; push_cast; field_simp

theorem P31_pos (r : Fin 3) (k : Fin 5) : 0 < P31 r k := by
  refine mul_pos (inv_pos.2 (by fin_cases r <;> simp)) ?_
  fin_cases r <;> fin_cases k <;> simp [w31]

theorem region31 (r : Fin 3) : region val31 (P31 r) = region val31 fun k ↦ (w31 r k : ℝ) :=
  region_smul _ _ (inv_pos.2 (by fin_cases r <;> simp))

/-- **Example 3.1, corrected.** The region of exponential stability is the intersection of the
three regions with the weighting patterns `1:1:1:1:2`, `6:1:1:1:2` and `6:1:6:6:12`. -/
theorem example_3_1_region : S G31.T =
    {l | Real.exp (7 * l.re) * (‖1 + l‖ * ‖1 + 2 * l‖ * ‖1 + 5 * l‖ ^ 2) < 1} ∩
    {l | Real.exp (7 * l.re) * (‖1 + l‖ ^ 6 * ‖1 + 2 * l‖ * ‖1 + 5 * l‖ ^ 2) < 1} ∩
    {l | Real.exp (42 * l.re) * (‖1 + l‖ ^ 6 * ‖1 + 2 * l‖ * ‖1 + 5 * l‖ ^ 12) < 1} := by
  have h1 : (3 : ℝ) + 4 = 7 := by norm_num
  have h2 : (6 : ℝ) * 3 + 6 * 4 = 42 := by norm_num
  have key : ∀ r l, l ∈ region val31 (P31 r) ↔
      Real.exp ((w31 r 2 * 3 + w31 r 3 * 4) * l.re) * (‖1 + l‖ ^ w31 r 0 * ‖1 + 2 * l‖ ^ w31 r 1 *
        ‖1 + 5 * l‖ ^ w31 r 4) < 1 := fun r l ↦ by
    rw [region31]
    simp only [region, mem_ofPred_eq, Real.rpow_natCast, Finset.sum_filter, Finset.prod_filter,
      Fin.sum_univ_five, Fin.prod_univ_five]
    simp [val31]
  rw [S_eq_iInter_blocks G31.D labelling31 (exists_length_bound
    (fun k ↦ by fin_cases k <;> simp [val31]) c31) three_pos blocks31 P31_pos]
  ext l
  simp only [mem_iInter, key, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨⟨by simpa [w31, h1] using h 0, by simpa [w31, h1] using h 1⟩,
      by simpa [w31, h2] using h 2⟩
  · rintro ⟨⟨a0, a1⟩, a2⟩ r
    fin_cases r
    · simpa [w31, h1] using a0
    · simpa [w31, h1] using a1
    · simpa [w31, h2] using a2

/-- The time scale of Example 3.1 is irregular. -/
theorem example_3_1_irregular : ¬IsRegular G31.D.g := by
  refine blocks31.not_isRegular labelling31 (fun i j h ↦ ?_) three_pos (P31_pos 0 0)
    (r' := 1) (by simp [P31, w31]; norm_num)
  fin_cases i <;> fin_cases j <;> simp [val31] at h ⊢ <;> norm_num at h

end ErgodicPSW
