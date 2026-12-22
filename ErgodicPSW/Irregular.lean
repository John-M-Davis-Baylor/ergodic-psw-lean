/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Runs

/-!
# The irregular time scales `T₅` and `T₆` (Jackson–Davis, Examples 2.2, 2.3 and 3.3)

Both have graininesses `1` and `2`, and exactly `⌊10ʲ/π⌋` of the first `10ʲ` graininesses are `1`.
Within each decade `T₅` takes the `2`s first and `T₆` takes the `1`s first.

## Main statements

* `T5_relFreq_one`, `T5_relFreq_two`, `T6_relFreq_one`, `T6_relFreq_two` (**Example 2.2**).
* `T5_irregular`, `T6_irregular`.
* `T5_region`, `T6_region`: **Example 3.3, corrected**: the region of exponential stability is the
  intersection of the two regions of the paper.
* `theorem_3_1_union_false`: **the printed union is wrong**. For `T₆`, `λ = -3/2` lies in one of
  the two regions but `x^Δ = λ x` is not exponentially stable.
-/

open Set Filter Topology

namespace ErgodicPSW

open TimeScale PSW

/-- `⌊10ʲ/π⌋`, the number of `1`s among the first `10ʲ` graininesses. -/
noncomputable def ones (j : ℕ) : ℕ := ⌊(10 : ℝ) ^ j / Real.pi⌋₊

/-- The start of the `j`-th decade: `0, 10, 100, …`. -/
def dec (j : ℕ) : ℕ := if j = 0 then 0 else 10 ^ j

theorem ones_zero : ones 0 = 0 := by
  rw [ones, pow_zero, Nat.floor_eq_zero, div_lt_one Real.pi_pos]
  linarith [Real.pi_gt_three]

theorem ones_le (j : ℕ) : (ones j : ℝ) ≤ 10 ^ j / Real.pi := Nat.floor_le (by positivity)

theorem lt_ones (j : ℕ) : (10 : ℝ) ^ j / Real.pi < ones j + 1 := Nat.lt_floor_add_one _

theorem ones_lt_succ (j : ℕ) : ones j < ones (j + 1) := by
  have h1 := ones_le j
  have h2 := lt_ones (j + 1)
  have h3 : (1 : ℝ) ≤ 10 ^ j := one_le_pow₀ (by norm_num)
  have h4 : (10 : ℝ) ^ (j + 1) / Real.pi = 10 ^ j / Real.pi + 9 * 10 ^ j / Real.pi := by
    rw [pow_succ]; ring
  have h5 : 2 ≤ 9 * (10 : ℝ) ^ j / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]; nlinarith [Real.pi_le_four]
  have : (ones j : ℝ) < ones (j + 1) := by linarith
  exact_mod_cast this

theorem dec_succ (j : ℕ) : dec (j + 1) = 10 ^ (j + 1) := by simp [dec]

/-- Each decade also contains `2`s. -/
theorem dec_add_lt (j : ℕ) : dec j + (ones (j + 1) - ones j) < dec (j + 1) := by
  have h1 := ones_le (j + 1)
  have h2 : (10 : ℝ) ^ (j + 1) / Real.pi ≤ 10 ^ (j + 1) / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) Real.pi_gt_three.le
  have h3 : 3 * ones (j + 1) ≤ 10 ^ (j + 1) := by
    have : (3 : ℝ) * ones (j + 1) ≤ 10 ^ (j + 1) := by linarith
    exact_mod_cast this
  have h4 : 0 < 10 ^ j := by positivity
  rw [dec_succ, pow_succ] at *
  unfold dec
  split_ifs <;> omega

/-- `ones j / 10ʲ → 1/π`. -/
theorem tendsto_ones : Tendsto (fun j ↦ (ones j : ℝ) / 10 ^ j) atTop (𝓝 (1 / Real.pi)) := by
  have h1 : Tendsto (fun j : ℕ ↦ 1 / Real.pi - (1 / 10 : ℝ) ^ j) atTop (𝓝 (1 / Real.pi)) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 10 : ℝ)) (by norm_num) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun j ↦ ?_) fun j ↦ ?_
  · have := lt_ones j
    have h2 : (0 : ℝ) < 10 ^ j := by positivity
    simp only [one_div, inv_pow]
    rw [le_div_iff₀ h2, sub_mul, inv_mul_cancel₀ h2.ne', inv_mul_eq_div]
    linarith
  · have h2 : (0 : ℝ) < 10 ^ j := by positivity
    simp only
    rw [div_le_iff₀ h2, one_div_mul_eq_div]
    exact ones_le j

theorem tendsto_ones_succ :
    Tendsto (fun j ↦ (ones (j + 1) : ℝ) / 10 ^ j) atTop (𝓝 (10 / Real.pi)) := by
  have := (tendsto_ones.comp (tendsto_add_atTop_nat 1)).const_mul 10
  rw [show 10 * (1 / Real.pi) = 10 / Real.pi by ring] at this
  refine this.congr fun j ↦ ?_
  simp only [Function.comp, pow_succ]; field_simp

/-- The two graininesses. -/
def twoVal : Fin 2 → ℝ := ![1, 2]

theorem twoVal_pos (k : Fin 2) : 0 < twoVal k := by fin_cases k <;> simp [twoVal]

/-- The graininesses as extended graininesses. -/
def twoGrain (k : Fin 2) : ℝ × Bool := (twoVal k, false)

theorem twoGrain_injective : Function.Injective twoGrain := by
  intro a b h
  have h1 : twoVal a = twoVal b := congrArg Prod.fst h
  fin_cases a <;> fin_cases b <;> simp_all [twoVal]

/-- The partial frequency vectors of a two-label sequence converge with their first entry. -/
theorem tendsto_two {c : ℕ → Fin 2} {N : ℕ → ℕ} (hN : ∀ᶠ j in atTop, 0 < N j) {a b : ℝ}
    (hab : a + b = 1) (h : Tendsto (fun j ↦ cfreq c (N j) 0) atTop (𝓝 a)) :
    Tendsto (fun j ↦ cfreq c (N j)) atTop (𝓝 ![a, b]) := by
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  fin_cases k
  · exact h
  · have h1 : Tendsto (fun j ↦ 1 - cfreq c (N j) 0) atTop (𝓝 (1 - a)) := h.const_sub 1
    rw [show 1 - a = b by linarith] at h1
    refine h1.congr' ?_
    filter_upwards [hN] with j hj
    have := sum_cfreq c hj
    rw [Fin.sum_univ_two] at this
    simp only [Fin.mk_one, Fin.isValue]
    linarith

/-- Membership in a region with the two graininesses `1`, `2`. -/
theorem mem_region_two {l : ℂ} {v : Fin 2 → ℝ} :
    l ∈ region twoGrain v ↔ ‖1 + l‖ ^ v 0 * ‖1 + 2 * l‖ ^ v 1 < 1 := by
  simp [region, twoGrain, twoVal, Finset.filter_true_of_mem, Fin.prod_univ_two]

/-! ### Definition of `T₅` and `T₆` -/

/-- The run ends of `T₆`: in each decade the `1`s come first. -/
noncomputable def ends6 (i : ℕ) : ℕ :=
  if i % 2 = 0 then dec (i / 2) else dec (i / 2) + (ones (i / 2 + 1) - ones (i / 2))

/-- The run ends of `T₅`: in each decade the `2`s come first. -/
noncomputable def ends5 (i : ℕ) : ℕ :=
  if i % 2 = 0 then dec (i / 2) else dec (i / 2 + 1) - (ones (i / 2 + 1) - ones (i / 2))

theorem ends6_even (j : ℕ) : ends6 (2 * j) = dec j := by simp [ends6]

theorem ends6_odd (j : ℕ) : ends6 (2 * j + 1) = dec j + (ones (j + 1) - ones j) := by
  simp only [ends6, show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega,
    one_ne_zero, if_false]

theorem ends5_even (j : ℕ) : ends5 (2 * j) = dec j := by simp [ends5]

theorem ends5_odd (j : ℕ) : ends5 (2 * j + 1) = dec (j + 1) - (ones (j + 1) - ones j) := by
  simp only [ends5, show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega,
    one_ne_zero, if_false]

theorem ends6_strictMono : StrictMono ends6 := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  have h1 := ones_lt_succ (i / 2)
  have h2 := dec_add_lt (i / 2)
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · rw [ends6_even, ends6_odd]; simp at h1; omega
  · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, ends6_even, ends6_odd]
    rw [show (2 * j + 1) / 2 = j by omega] at h2; exact h2

theorem ends5_strictMono : StrictMono ends5 := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  have h1 := ones_lt_succ (i / 2)
  have h2 := dec_add_lt (i / 2)
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · rw [ends5_even, ends5_odd]; simp at h1 h2; omega
  · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, ends5_even, ends5_odd]
    rw [show (2 * j + 1) / 2 = j by omega] at h1 h2; omega

theorem ends6_zero : ends6 0 = 0 := by simp [ends6, dec]
theorem ends5_zero : ends5 0 = 0 := by simp [ends5, dec]

/-- Labels alternating along runs, starting with `a`. -/
def altLabel (a b : Fin 2) (i : ℕ) : Fin 2 := if i % 2 = 0 then a else b

/-- The labels of `T₆`. -/
noncomputable def c6 : ℕ → Fin 2 := runLabel ends6_strictMono ends6_zero (altLabel 0 1)

/-- The labels of `T₅`. -/
noncomputable def c5 : ℕ → Fin 2 := runLabel ends5_strictMono ends5_zero (altLabel 1 0)

theorem c6_eq : ∀ j i, ends6 j ≤ i → i < ends6 (j + 1) → c6 i = altLabel 0 1 j :=
  runLabel_eq _ _ _

theorem c5_eq : ∀ j i, ends5 j ≤ i → i < ends5 (j + 1) → c5 i = altLabel 1 0 j :=
  runLabel_eq _ _ _

/-- The extended graininesses of `T₆ = {0, 1, 2, 3, 5, 7, …}`. -/
noncomputable def G6 : GrainSeq := GrainSeq.ofLabels twoVal twoVal_pos c6

/-- The extended graininesses of `T₅ = {0, 2, 4, …, 14, 15, 16, 17, …}`. -/
noncomputable def G5 : GrainSeq := GrainSeq.ofLabels twoVal twoVal_pos c5

/-- The time scale `T₅` of **Example 2.2**. -/
noncomputable abbrev T5 : TimeScale := G5.T

/-- The time scale `T₆` of **Example 2.2**. -/
noncomputable abbrev T6 : TimeScale := G6.T

theorem G6_g (n : ℕ) : G6.D.g n = twoGrain (c6 n) := G6.D_g n
theorem G5_g (n : ℕ) : G5.D.g n = twoGrain (c5 n) := G5.D_g n

/-! ### Counting the ones -/

theorem cnt6_even (j : ℕ) : cnt c6 (dec j) 0 = ones j := by
  induction j with
  | zero => simp [dec, cnt, ones_zero]
  | succ j ih =>
    have h1 := cnt_run (c6_eq (2 * j)) (ends6_strictMono (2 * j).lt_succ_self).le le_rfl 0
    have h2 := cnt_run (c6_eq (2 * j + 1)) (ends6_strictMono (2 * j + 1).lt_succ_self).le le_rfl 0
    rw [show (2 * j + 1).succ = 2 * (j + 1) by omega] at h2
    rw [Nat.succ_eq_add_one] at h1
    rw [ends6_even, ends6_odd] at h1 h2
    rw [h2, h1, ih]
    have := ones_lt_succ j
    simp [altLabel, show (2 * j + 1) % 2 = 1 by omega]
    omega

theorem cnt6_odd (j : ℕ) : cnt c6 (dec j + (ones (j + 1) - ones j)) 0 = ones (j + 1) := by
  have h1 := cnt_run (c6_eq (2 * j)) (ends6_strictMono (2 * j).lt_succ_self).le le_rfl 0
  rw [ends6_even, ends6_odd] at h1
  rw [h1, cnt6_even]
  have := ones_lt_succ j
  simp [altLabel]
  omega

theorem cnt5_even (j : ℕ) : cnt c5 (dec j) 0 = ones j := by
  induction j with
  | zero => simp [dec, cnt, ones_zero]
  | succ j ih =>
    have h1 := cnt_run (c5_eq (2 * j)) (ends5_strictMono (2 * j).lt_succ_self).le le_rfl 0
    have h2 := cnt_run (c5_eq (2 * j + 1)) (ends5_strictMono (2 * j + 1).lt_succ_self).le le_rfl 0
    rw [show (2 * j + 1).succ = 2 * (j + 1) by omega] at h2
    rw [Nat.succ_eq_add_one] at h1
    rw [ends5_even, ends5_odd] at h1 h2
    rw [h2, h1, ih]
    have := ones_lt_succ j
    have := dec_add_lt j
    simp [altLabel, show (2 * j + 1) % 2 = 1 by omega]
    omega

theorem cnt5_odd (j : ℕ) : cnt c5 (dec (j + 1) - (ones (j + 1) - ones j)) 0 = ones j := by
  have h1 := cnt_run (c5_eq (2 * j)) (ends5_strictMono (2 * j).lt_succ_self).le le_rfl 0
  rw [ends5_even, ends5_odd] at h1
  rw [h1, cnt5_even]
  simp [altLabel]

/-! ### The limiting frequency vectors (Example 2.3) -/

theorem tendsto_dec : Tendsto (fun j ↦ (ones j : ℝ) / dec j) atTop (𝓝 (1 / Real.pi)) := by
  refine tendsto_ones.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  simp [dec, hj.ne']

/-- The limiting coupled vectors of `T₆` at the ends of the decades (`P(m₂)`) and of the runs of
`1`s (`P(m₁)`). -/
noncomputable def P6 : Fin 2 → Fin 2 → ℝ :=
  ![![1 / Real.pi, (Real.pi - 1) / Real.pi],
    ![10 / (Real.pi + 9), (Real.pi - 1) / (Real.pi + 9)]]

/-- The limiting coupled vectors of `T₅` at the ends of the decades (`P(m₁)`) and of the runs of
`2`s (`P(m₂)`). -/
noncomputable def P5 : Fin 2 → Fin 2 → ℝ :=
  ![![1 / Real.pi, (Real.pi - 1) / Real.pi],
    ![1 / (10 * Real.pi - 9), 10 * (Real.pi - 1) / (10 * Real.pi - 9)]]

/-- The block structure of `T₆`; the vectors `P6` are those of **Example 2.3**. -/
noncomputable def blocks6 : Blocks c6 2 P6 := by
  have hπ := Real.pi_pos
  refine Blocks.ofRuns ends6_strictMono c6_eq fun r ↦ ?_
  have hpos : ∀ r : Fin 2, ∀ᶠ j in atTop, 0 < ends6 (2 * j + r) := fun r ↦ by
    filter_upwards [eventually_gt_atTop 0] with j hj
    exact ends6_zero ▸ ends6_strictMono (by omega)
  refine Fin.cases ?_ (fun r ↦ ?_) r
  · refine tendsto_two (hpos 0) (by field_simp; ring) (tendsto_dec.congr fun j ↦ ?_)
    simp only [Fin.val_zero, add_zero]
    rw [cfreq_eq, ends6_even, cnt6_even]
  · obtain rfl : r = 0 := Subsingleton.elim _ _
    refine tendsto_two (hpos 1) (by field_simp; ring) ?_
    have h1 : Tendsto (fun j : ℕ ↦ (ones (j + 1) : ℝ) / 10 ^ j /
        (1 + ((ones (j + 1) : ℝ) / 10 ^ j - ones j / 10 ^ j))) atTop
        (𝓝 (10 / Real.pi / (1 + (10 / Real.pi - 1 / Real.pi)))) :=
      tendsto_ones_succ.div (tendsto_const_nhds.add (tendsto_ones_succ.sub tendsto_ones))
        (by have : 0 < 1 + (10 / Real.pi - 1 / Real.pi) := by
              rw [← sub_div]; have : (0 : ℝ) < (10 - 1) / Real.pi := by positivity
              linarith
            exact this.ne')
    have h2 : 10 / Real.pi / (1 + (10 / Real.pi - 1 / Real.pi)) = 10 / (Real.pi + 9) := by
      field_simp; ring
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    change _ = cfreq c6 (ends6 (2 * j + 1)) 0
    rw [cfreq_eq, ends6_odd, cnt6_odd, dec, if_neg hj.ne', Nat.cast_add,
      Nat.cast_sub (ones_lt_succ j).le]
    push_cast
    have h3 : (0 : ℝ) < 10 ^ j := by positivity
    field_simp

/-- The block structure of `T₅`; the vectors `P5` are those of **Example 2.3**. -/
noncomputable def blocks5 : Blocks c5 2 P5 := by
  have hπ := Real.pi_gt_three
  refine Blocks.ofRuns ends5_strictMono c5_eq fun r ↦ ?_
  have hpos : ∀ r : Fin 2, ∀ᶠ j in atTop, 0 < ends5 (2 * j + r) := fun r ↦ by
    filter_upwards [eventually_gt_atTop 0] with j hj
    exact ends5_zero ▸ ends5_strictMono (by omega)
  have hne : 10 * Real.pi - 9 ≠ 0 := by linarith
  refine Fin.cases ?_ (fun r ↦ ?_) r
  · refine tendsto_two (hpos 0) (by field_simp; ring) (tendsto_dec.congr fun j ↦ ?_)
    simp only [Fin.val_zero, add_zero]
    rw [cfreq_eq, ends5_even, cnt5_even]
  · obtain rfl : r = 0 := Subsingleton.elim _ _
    refine tendsto_two (hpos 1) (by field_simp; ring) ?_
    have h4 : 10 - (10 / Real.pi - 1 / Real.pi) ≠ 0 := by
      rw [← sub_div]
      have : (10 - 1) / Real.pi < 10 := by rw [div_lt_iff₀ (by linarith)]; linarith
      linarith
    have h1 : Tendsto (fun j : ℕ ↦ (ones j : ℝ) / 10 ^ j /
        (10 - ((ones (j + 1) : ℝ) / 10 ^ j - ones j / 10 ^ j))) atTop
        (𝓝 (1 / Real.pi / (10 - (10 / Real.pi - 1 / Real.pi)))) :=
      tendsto_ones.div (tendsto_const_nhds.sub (tendsto_ones_succ.sub tendsto_ones)) h4
    have h2 : 1 / Real.pi / (10 - (10 / Real.pi - 1 / Real.pi)) = 1 / (10 * Real.pi - 9) := by
      have : Real.pi ≠ 0 := by linarith
      rw [div_div]; congr 1; field_simp; ring
    rw [h2] at h1
    refine h1.congr fun j ↦ ?_
    change _ = cfreq c5 (ends5 (2 * j + 1)) 0
    have h5 := dec_add_lt j
    rw [cfreq_eq, ends5_odd, cnt5_odd, Nat.cast_sub (by omega), dec_succ,
      Nat.cast_sub (ones_lt_succ j).le]
    push_cast
    have h3 : (0 : ℝ) < 10 ^ j := by positivity
    rw [pow_succ, div_div]
    congr 1
    field_simp

theorem P6_pos (r k : Fin 2) : 0 < P6 r k := by
  have h := Real.pi_gt_three
  have h1 : 0 < 1 / Real.pi := by positivity
  have h2 : 0 < (Real.pi - 1) / Real.pi := div_pos (by linarith) (by linarith)
  have h3 : 0 < 10 / (Real.pi + 9) := by positivity
  have h4 : 0 < (Real.pi - 1) / (Real.pi + 9) := div_pos (by linarith) (by linarith)
  fin_cases r <;> fin_cases k <;> assumption

theorem P5_pos (r k : Fin 2) : 0 < P5 r k := by
  have h := Real.pi_gt_three
  have h1 : 0 < 1 / Real.pi := by positivity
  have h2 : 0 < (Real.pi - 1) / Real.pi := div_pos (by linarith) (by linarith)
  have h3 : 0 < 1 / (10 * Real.pi - 9) := div_pos one_pos (by linarith)
  have h4 : 0 < 10 * (Real.pi - 1) / (10 * Real.pi - 9) := div_pos (by linarith) (by linarith)
  fin_cases r <;> fin_cases k <;> assumption

/-! ### Example 3.3, corrected -/

theorem length_bound_two (c : ℕ → Fin 2) :
    ∃ a > 0, ∀ᶠ n in atTop, a ≤ pair (fun k ↦ (twoGrain k).1) (cfreq c n) :=
  exists_length_bound twoVal_pos c

/-- **Example 3.3 for `T₆`, corrected**: an intersection instead of a union. -/
theorem T6_region : S T6 = region twoGrain (P6 0) ∩ region twoGrain (P6 1) := by
  rw [S_eq_iInter_blocks G6.D (labelling_of_eq G6_g) (length_bound_two c6) two_pos blocks6 P6_pos]
  ext l; simp [Fin.forall_fin_two]

/-- **Example 3.3 for `T₅`, corrected**: an intersection instead of a union. -/
theorem T5_region : S T5 = region twoGrain (P5 0) ∩ region twoGrain (P5 1) := by
  rw [S_eq_iInter_blocks G5.D (labelling_of_eq G5_g) (length_bound_two c5) two_pos blocks5 P5_pos]
  ext l; simp [Fin.forall_fin_two]

/-- `λ = -3/2`: here `|1 + λ| = 1/2` and `|1 + 2 λ| = 2`. -/
theorem mem_region_neg_three_halves {v : Fin 2 → ℝ} :
    (-(3 / 2) : ℂ) ∈ region twoGrain v ↔ v 1 < v 0 := by
  rw [mem_region_two, show (1 : ℂ) + -(3 / 2) = -(1 / 2) by ring,
    show (1 : ℂ) + 2 * -(3 / 2) = -2 by ring, norm_neg, norm_neg]
  have h1 : ‖(1 / 2 : ℂ)‖ = 2⁻¹ := by simp
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h1, h2, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
    ← Real.rpow_add (by norm_num), Real.rpow_lt_one_iff_of_pos (by norm_num)]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith
  · intro h; left; constructor <;> linarith

/-- **The union in Theorem 3.1 and Example 3.3 is wrong.** For `T₆` the point `λ = -3/2`
satisfies inequality (2.7) for the limiting vector `P(m₁) = (10, π - 1)/(π + 9)`, but
`x^Δ = λ x` is not exponentially stable, because (2.7) fails for `P(m₂) = (1, π - 1)/π`. -/
theorem theorem_3_1_union_false :
    (-(3 / 2) : ℂ) ∈ region twoGrain (P6 1) ∧
      ¬IsExpStable T6 (fun _ ↦ BPCh5.scalarOp (-(3 / 2) : ℂ)) := by
  have h1 := Real.pi_gt_three
  have h2 := Real.pi_le_four
  constructor
  · rw [mem_region_neg_three_halves]
    simp only [P6, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    rw [div_lt_div_iff_of_pos_right (by linarith)]; linarith
  · rw [isExpStable_scalar_iff G6.D.unboundedAbove, T6_region]
    intro h
    have h3 := mem_region_neg_three_halves.1 h.1
    simp only [P6, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one] at h3
    rw [div_lt_div_iff_of_pos_right (by linarith)] at h3; linarith

/-- The two regions of Example 3.3 for `T₆` have a union strictly larger than `S(T₆)`. -/
theorem T6_region_ssubset_union :
    S T6 ⊂ region twoGrain (P6 0) ∪ region twoGrain (P6 1) := by
  refine ⟨by rw [T6_region]; exact fun l hl ↦ Or.inl hl.1, fun h ↦ theorem_3_1_union_false.2 ?_⟩
  rw [isExpStable_scalar_iff G6.D.unboundedAbove]
  exact h (Or.inr theorem_3_1_union_false.1)

/-! ### Relative frequencies (Example 2.2) and irregularity -/

theorem frequently_label {c : ℕ → Fin 2} {P : Fin 2 → Fin 2 → ℝ} (B : Blocks c 2 P)
    (hP : ∀ r k, 0 < P r k) (k : Fin 2) : ∃ᶠ n in atTop, c n = k := by
  rw [Nat.frequently_atTop_iff_infinite]
  intro hfin
  have h1 : Tendsto (freq {i | c i = k}) atTop (𝓝 0) := by
    refine squeeze_zero (freq_nonneg _) (fun n ↦ ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (hfin.toFinset.card : ℝ))
    have h2 := freq_le_of_diff_finite (Q := {i | c i = k}) (R := ∅)
      (by rw [diff_empty]; exact hfin) n
    have h3 : freq ∅ n = 0 := by simp [freq]
    rw [h3, zero_add] at h2
    simpa using h2
  have hsub : Tendsto (fun j ↦ B.N (2 * j + (0 : Fin 2))) atTop atTop :=
    B.strictMono.tendsto_atTop.comp (tendsto_atTop_mono (fun j ↦ by simp; omega) tendsto_id)
  exact (hP 0 k).ne' (tendsto_nhds_unique ((tendsto_pi_nhds.1 (B.tendsto 0)) k) (h1.comp hsub))

theorem relFreq_two {G : GrainSeq} {c : ℕ → Fin 2} (hg : ∀ n, G.D.g n = twoGrain (c n))
    {P : Fin 2 → Fin 2 → ℝ} (B : Blocks c 2 P) (hP : ∀ r k, 0 < P r k) (k r₀ : Fin 2)
    (hr₀ : ∀ r, P r k ≤ P r₀ k) : relFreq G.D.g (twoGrain k) = P r₀ k := by
  rw [relFreq_eq_upperFreq hg twoGrain_injective (frequently_label B hP k),
    B.upperFreq_eq two_pos k hr₀]

/-- **Example 2.2**: in `T₅` the graininess `1` has relative frequency `1/π`. -/
theorem T5_relFreq_one : relFreq G5.D.g (twoGrain 0) = 1 / Real.pi := by
  have := Real.pi_gt_three
  refine relFreq_two G5_g blocks5 P5_pos 0 0 fun r ↦ ?_
  fin_cases r
  · exact le_rfl
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- **Example 2.3**: in `T₅` the graininess `2` has relative frequency `10(π-1)/(10π-9)`. -/
theorem T5_relFreq_two :
    relFreq G5.D.g (twoGrain 1) = 10 * (Real.pi - 1) / (10 * Real.pi - 9) := by
  have := Real.pi_gt_three
  refine relFreq_two G5_g blocks5 P5_pos 1 1 fun r ↦ ?_
  fin_cases r
  · change (Real.pi - 1) / Real.pi ≤ 10 * (Real.pi - 1) / (10 * Real.pi - 9)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · exact le_rfl

/-- **Example 2.2**: in `T₆` the graininess `1` has relative frequency `10/(π+9)`. -/
theorem T6_relFreq_one : relFreq G6.D.g (twoGrain 0) = 10 / (Real.pi + 9) := by
  have := Real.pi_gt_three
  refine relFreq_two G6_g blocks6 P6_pos 0 1 fun r ↦ ?_
  fin_cases r
  · change 1 / Real.pi ≤ 10 / (Real.pi + 9)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · exact le_rfl

/-- **Example 2.2**: in `T₆` the graininess `2` has relative frequency `(π-1)/π`. -/
theorem T6_relFreq_two : relFreq G6.D.g (twoGrain 1) = (Real.pi - 1) / Real.pi := by
  have := Real.pi_gt_three
  refine relFreq_two G6_g blocks6 P6_pos 1 0 fun r ↦ ?_
  fin_cases r
  · exact le_rfl
  · exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)

/-- A sequence on two graininesses whose frequencies differ at the block ends is irregular. -/
theorem not_isRegular_two {G : GrainSeq} {c : ℕ → Fin 2} (hg : ∀ n, G.D.g n = twoGrain (c n))
    {P : Fin 2 → Fin 2 → ℝ} (B : Blocks c 2 P) (hP : ∀ r k, 0 < P r k)
    (hne : P 0 0 ≠ P 1 0) : ¬IsRegular G.D.g := by
  rintro ⟨K, Sm, d, h⟩
  have hf := frequently_label B hP 0
  have hm : twoGrain 0 ∈ asymptotic G.D.g := mem_asymptotic_iff.2 fun ε hε ↦
    hf.mono fun n hn ↦ by rw [hg, hn]; exact ⟨by simpa using hε, rfl⟩
  have hsub : {i | c i = 0} ∈ Sub G.D.g (twoGrain 0) :=
    mem_sub_iff.2 ⟨Nat.frequently_atTop_iff_infinite.1 hf, fun ε hε ↦ ⟨0, fun n _ hn ↦ by
      rw [hg, show c n = 0 from hn]; exact ⟨by simpa using hε, rfl⟩⟩⟩
  have hSm := h.maximal _ hm
  obtain ⟨ε, hε, hiso⟩ := exists_isolating (finite_range twoGrain) (twoGrain 0)
  have hdiff : (Sm (twoGrain 0) \ {i | c i = 0}).Finite := by
    obtain ⟨N, hN⟩ := (mem_sub_iff.1 hSm.1).2 ε hε
    refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
    by_contra hge
    have h1 := hN n (not_lt.1 hge) hn.1
    have h2 := hiso _ ⟨c n, (hg n).symm⟩ h1.1.le h1.2
    rw [hg] at h2
    exact hn.2 (twoGrain_injective h2)
  exact B.not_tendsto two_pos 0 hne _
    (tendsto_freq_congr hdiff (hSm.2 _ hsub) (h.tendsto_freq hm))

theorem T5_irregular : ¬IsRegular G5.D.g := by
  have := Real.pi_gt_three
  refine not_isRegular_two G5_g blocks5 P5_pos (ne_of_gt ?_)
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

theorem T6_irregular : ¬IsRegular G6.D.g := by
  have := Real.pi_gt_three
  refine not_isRegular_two G6_g blocks6 P6_pos (ne_of_lt ?_)
  change 1 / Real.pi < 10 / (Real.pi + 9)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

end ErgodicPSW
