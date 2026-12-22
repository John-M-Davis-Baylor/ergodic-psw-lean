/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Patterns

/-!
# Example 3.2

A purely discrete time scale with `M_∞ = {1/4, 1, 3, 5}` in which the graininesses come in runs:
`1` up to the index `2·4^m + m`, then `3` up to `(7/2)·4^m + 3m + 1`, then `1/4` up to
`(15/2)·4^m + 6m + 2`, then `5` up to `31·4^(m-1) + 6m + 3`.

The run of `5`s of round `m - 1` ends before `2·4^m + m` only for `m ≥ 5`, so we ask for these
ranges for large `m` only. The coupled frequencies at the ends of the four runs converge to

* `(16, 1, 6, 1)/24` after the `1`s,
* `(16, 1, 24, 1)/42` after the `3`s,
* `(64, 1, 24, 1)/90` after the `1/4`s,
* `(64, 1, 24, 4)/93` after the `5`s,

in the order `1/4, 1, 3, 5`. The vectors printed in the paper are different.

## Main statement

* `example_3_2_region`: `S(T)` is the intersection of the four regions with these weights.
-/

open Set Filter Topology

namespace ErgodicPSW

open TimeScale PSW

/-- `M_∞ = {1/4, 1, 3, 5}`. -/
noncomputable def val32 : Fin 4 → ℝ × Bool :=
  ![(1 / 4, false), (1, false), (3, false), (5, false)]

/-- The ends of the runs of round `j + 2`, in terms of `4^j`; the first one is the end of the
previous round. -/
def ends32 (r j : ℕ) : ℕ :=
  if r = 0 then 31 * 4 ^ j + 6 * j + 9 else if r = 1 then 32 * 4 ^ j + j + 2
  else if r = 2 then 56 * 4 ^ j + 3 * j + 7 else 120 * 4 ^ j + 6 * j + 14

/-- The run ends are those of the paper with `m = j + 2`. -/
theorem ends32_eq (j : ℕ) :
    (ends32 0 j : ℝ) = 31 * 4 ^ ((j + 1 : ℕ) - 1 : ℕ) + 6 * (j + 1) + 3 ∧
    (ends32 1 j : ℝ) = 2 * 4 ^ (j + 2) + (j + 2) - 0 ∧
    (ends32 2 j : ℝ) = 7 / 2 * 4 ^ (j + 2) + 3 * (j + 2) + 1 ∧
    (ends32 3 j : ℝ) = 15 / 2 * 4 ^ (j + 2) + 6 * (j + 2) + 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ends32, pow_succ] <;> ring

theorem ends32_next (j : ℕ) : ends32 0 (j + 1) = 124 * 4 ^ j + 6 * j + 15 := by
  simp [ends32, pow_succ]; ring

theorem pow_bound {j : ℕ} (hj : 3 ≤ j) : 5 * j + 8 ≤ 4 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [pow_succ]; omega

/-- The labels in the four runs: `1`, `3`, `1/4`, `5`. -/
def lab32 : Fin 4 → Fin 4 := ![1, 2, 0, 3]

/-- The labels follow the ranges of Example 3.2 for all large rounds. -/
structure Ranges32 (c : ℕ → Fin 4) (J : ℕ) : Prop where
  large : 3 ≤ J
  one : ∀ j ≥ J, ∀ i, ends32 0 j ≤ i → i < ends32 1 j → c i = 1
  three : ∀ j ≥ J, ∀ i, ends32 1 j ≤ i → i < ends32 2 j → c i = 2
  quarter : ∀ j ≥ J, ∀ i, ends32 2 j ≤ i → i < ends32 3 j → c i = 0
  five : ∀ j ≥ J, ∀ i, ends32 3 j ≤ i → i < ends32 0 (j + 1) → c i = 3

variable {c : ℕ → Fin 4} {J : ℕ}

/-- The numbers of terms that the runs of round `j` add to each label. -/
def add32 (r j : ℕ) (k : Fin 4) : ℝ :=
  (if 1 ≤ r ∧ k = 1 then (4 : ℝ) ^ j - 5 * j - 7 else 0) +
  (if 2 ≤ r ∧ k = 2 then 24 * (4 : ℝ) ^ j + 2 * j + 5 else 0) +
  (if 3 ≤ r ∧ k = 0 then 64 * (4 : ℝ) ^ j + 3 * j + 7 else 0) +
  if 4 ≤ r ∧ k = 3 then 4 * (4 : ℝ) ^ j + 1 else 0

theorem cnt32_run {c : ℕ → Fin 4} {a b : ℕ} (hab : a ≤ b) {l : Fin 4}
    (h : ∀ i, a ≤ i → i < b → c i = l) (k : Fin 4) :
    (cnt c b k : ℝ) = cnt c a k + if k = l then (b : ℝ) - a else 0 := by
  rw [cnt_run h hab le_rfl]
  by_cases hk : k = l
  · simp [hk, Nat.cast_sub hab]
  · simp [hk, Ne.symm hk]

theorem cnt32 (H : Ranges32 c J) {j : ℕ} (hj : J ≤ j) (k : Fin 4) :
    (cnt c (ends32 1 j) k : ℝ) = cnt c (ends32 0 j) k + add32 1 j k ∧
    (cnt c (ends32 2 j) k : ℝ) = cnt c (ends32 0 j) k + add32 2 j k ∧
    (cnt c (ends32 3 j) k : ℝ) = cnt c (ends32 0 j) k + add32 3 j k ∧
    (cnt c (ends32 0 (j + 1)) k : ℝ) = cnt c (ends32 0 j) k + add32 4 j k := by
  have hb := pow_bound (H.large.trans hj)
  have e := ends32_next j
  have h1 := cnt32_run (by simp only [ends32]; norm_num; omega) (H.one j hj) k
  have h2 := cnt32_run (by simp only [ends32]; norm_num; omega) (H.three j hj) k
  have h3 := cnt32_run (by simp only [ends32]; norm_num; omega) (H.quarter j hj) k
  have h4 := cnt32_run (by rw [e]; simp only [ends32]; norm_num; omega) (H.five j hj) k
  have e0 : (ends32 0 j : ℝ) = 31 * 4 ^ j + 6 * j + 9 := by simp [ends32]
  have e1 : (ends32 1 j : ℝ) = 32 * 4 ^ j + j + 2 := by simp [ends32]
  have e2 : (ends32 2 j : ℝ) = 56 * 4 ^ j + 3 * j + 7 := by simp [ends32]
  have e3 : (ends32 3 j : ℝ) = 120 * 4 ^ j + 6 * j + 14 := by simp [ends32]
  have e4 : (ends32 0 (j + 1) : ℝ) = 124 * 4 ^ j + 6 * j + 15 := by rw [e]; push_cast; ring
  rw [e0, e1] at h1; rw [e1, e2] at h2; rw [e2, e3] at h3; rw [e3, e4] at h4
  generalize (cnt c (ends32 0 j) k : ℝ) = x0 at *
  generalize (cnt c (ends32 1 j) k : ℝ) = x1 at *
  generalize (cnt c (ends32 2 j) k : ℝ) = x2 at *
  generalize (cnt c (ends32 3 j) k : ℝ) = x3 at *
  generalize (cnt c (ends32 0 (j + 1)) k : ℝ) = x4 at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases k <;> simp [add32] at h1 h2 h3 h4 ⊢ <;> linarith

/-! ### Limits of the scaled counts -/

theorem tendsto_index : Tendsto (fun j : ℕ ↦ (j : ℝ) / 4 ^ j) atTop (𝓝 0) := by
  simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 4 by norm_num)

theorem tendsto_one_div : Tendsto (fun j : ℕ ↦ (1 : ℝ) / 4 ^ j) atTop (𝓝 0) := by
  simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 (show (1 : ℝ) < 4 by norm_num)

/-- `(a 4^j + b j + d)/4^j → a`. -/
theorem tendsto_affine (a b d : ℝ) :
    Tendsto (fun j : ℕ ↦ (a * 4 ^ j + b * j + d) / 4 ^ j) atTop (𝓝 a) := by
  have h := (tendsto_const_nhds (x := a)).add
    ((tendsto_index.const_mul b).add (tendsto_one_div.const_mul d))
  simp only [mul_zero, add_zero] at h
  refine h.congr fun j ↦ ?_
  field_simp; ring

/-- The limits of the scaled added counts. -/
def lim32 (r : ℕ) (k : Fin 4) : ℝ :=
  (if 1 ≤ r ∧ k = 1 then 1 else 0) + (if 2 ≤ r ∧ k = 2 then 24 else 0) +
  (if 3 ≤ r ∧ k = 0 then 64 else 0) + if 4 ≤ r ∧ k = 3 then 4 else 0

theorem tendsto_add32 (r : ℕ) (k : Fin 4) :
    Tendsto (fun j ↦ add32 r j k / 4 ^ j) atTop (𝓝 (lim32 r k)) := by
  have h0 : ∀ (p : Prop) [Decidable p] (a b d : ℝ),
      Tendsto (fun j : ℕ ↦ (if p then a * 4 ^ j + b * j + d else 0) / 4 ^ j) atTop
        (𝓝 (if p then a else 0)) := by
    intro p _ a b d
    split_ifs
    · exact tendsto_affine a b d
    · simp
  have := (((h0 (1 ≤ r ∧ k = 1) 1 (-5) (-7)).add (h0 (2 ≤ r ∧ k = 2) 24 2 5)).add
    (h0 (3 ≤ r ∧ k = 0) 64 3 7)).add (h0 (4 ≤ r ∧ k = 3) 4 0 1)
  refine this.congr fun j ↦ ?_
  rw [← add_div, ← add_div, ← add_div, add32]
  congr 1
  split_ifs <;> ring

/-- The scaled counts at the start of a round converge. -/
theorem tendsto_cnt32 (H : Ranges32 c J) (k : Fin 4) :
    Tendsto (fun t ↦ (cnt c (ends32 0 (t + J)) k : ℝ) / 4 ^ (t + J)) atTop
      (𝓝 (lim32 4 k / 3)) := by
  have h1 : Tendsto (fun t ↦ add32 4 (t + J) k / 4 ^ (t + J) / 4) atTop (𝓝 (lim32 4 k / 4)) :=
    ((tendsto_add32 4 k).comp (tendsto_add_atTop_nat J)).div_const 4
  rw [show lim32 4 k / 3 = 4 / 3 * (lim32 4 k / 4) by ring]
  refine tendsto_of_contraction h1 fun t ↦ ?_
  rw [show t + 1 + J = t + J + 1 by ring, (cnt32 H (Nat.le_add_left J t) k).2.2.2, pow_succ]
  field_simp

/-! ### The block structure -/

/-- The scaled lengths of the initial segments at the ends of the runs. -/
def len32 : Fin 4 → ℝ := ![31, 32, 56, 120]

/-- The four limiting vectors of coupled relative frequencies. -/
noncomputable def P32 (r k : Fin 4) : ℝ := (lim32 4 k / 3 + lim32 r k) / len32 r

theorem tendsto_ends32 (r : Fin 4) :
    Tendsto (fun j ↦ (ends32 r j : ℝ) / 4 ^ j) atTop (𝓝 (len32 r)) := by
  fin_cases r
  · refine (tendsto_affine 31 6 9).congr fun j ↦ ?_; simp [ends32]
  · refine (tendsto_affine 32 1 2).congr fun j ↦ ?_; simp [ends32]
  · refine (tendsto_affine 56 3 7).congr fun j ↦ ?_; simp [ends32]
  · refine (tendsto_affine 120 6 14).congr fun j ↦ ?_; simp [ends32]

theorem tendsto_cfreq32 (H : Ranges32 c J) (r : Fin 4) :
    Tendsto (fun t ↦ cfreq c (ends32 r (t + J))) atTop (𝓝 (P32 r)) := by
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  have h1 := (tendsto_cnt32 H k).add ((tendsto_add32 r k).comp (tendsto_add_atTop_nat J))
  have h2 := (tendsto_ends32 r).comp (tendsto_add_atTop_nat J)
  have h3 : len32 r ≠ 0 := by fin_cases r <;> simp [len32]
  refine (h1.div h2 h3).congr fun t ↦ ?_
  have h4 : (cnt c (ends32 r (t + J)) k : ℝ) =
      cnt c (ends32 0 (t + J)) k + add32 r (t + J) k := by
    obtain ⟨a1, a2, a3, -⟩ := cnt32 H (Nat.le_add_left J t) k
    fin_cases r
    · simp [add32]
    · exact a1
    · exact a2
    · exact a3
  simp only [Pi.div_apply, Function.comp_apply]
  rw [cfreq_eq, h4, ← add_div, div_div_div_cancel_right₀ (by positivity)]

theorem exists_quarter (i : ℕ) : ∃ t, ∃ r : Fin 4, i = 4 * t + r :=
  ⟨i / 4, ⟨i % 4, Nat.mod_lt _ four_pos⟩, (Nat.div_add_mod i 4).symm⟩

/-- All run ends, from round `J` on. -/
def N32 (J i : ℕ) : ℕ := ends32 (i % 4) (i / 4 + J)

theorem N32_eq (J t : ℕ) (r : Fin 4) : N32 J (4 * t + r) = ends32 r (t + J) := by
  rw [N32, show (4 * t + r) % 4 = r by omega, show (4 * t + r) / 4 = t by omega]

theorem N32_succ (J t : ℕ) : N32 J (4 * t + 3 + 1) = ends32 0 (t + J + 1) := by
  rw [N32, show (4 * t + 3 + 1) % 4 = 0 by omega, show (4 * t + 3 + 1) / 4 = t + 1 by omega]
  congr 1; ring

theorem N32_strictMono (hJ : 3 ≤ J) : StrictMono (N32 J) := strictMono_nat_of_lt_succ fun i ↦ by
  obtain ⟨t, r, rfl⟩ := exists_quarter i
  have hb := pow_bound (hJ.trans (Nat.le_add_left J t))
  have e0 : N32 J (4 * t) = _ := N32_eq J t 0
  have e1 : N32 J (4 * t + 1) = _ := N32_eq J t 1
  have e2 : N32 J (4 * t + 2) = _ := N32_eq J t 2
  have e3 : N32 J (4 * t + 3) = _ := N32_eq J t 3
  have e4 := N32_succ J t
  rw [ends32_next] at e4
  fin_cases r
  · change N32 J (4 * t) < N32 J (4 * t + 1)
    rw [e0, e1]; simp only [ends32]; norm_num; omega
  · change N32 J (4 * t + 1) < N32 J (4 * t + 2)
    rw [e1, e2]; simp only [ends32]; norm_num; omega
  · change N32 J (4 * t + 2) < N32 J (4 * t + 3)
    rw [e2, e3]; simp only [ends32]; norm_num; omega
  · change N32 J (4 * t + 3) < N32 J (4 * t + 3 + 1)
    rw [e3, e4]; simp only [ends32]; norm_num

noncomputable def blocks32 (H : Ranges32 c J) : Blocks c 4 P32 := by
  refine Blocks.ofRuns (N := N32 J) (L := fun i ↦ lab32 (Fin.ofNat 4 i)) ?_ ?_ fun r ↦ ?_
  · exact N32_strictMono H.large
  · intro i n h1 h2
    obtain ⟨t, r, rfl⟩ := exists_quarter i
    have ht := Nat.le_add_left J t
    have hl : (Fin.ofNat 4 (4 * t + r) : Fin 4) = r := by
      ext; simp [Fin.ofNat, Nat.mod_eq_of_lt r.2]
    beta_reduce
    rw [hl]
    rw [N32_eq] at h1
    fin_cases r
    · exact H.one _ ht n h1 (h2.trans_eq (N32_eq J t 1))
    · exact H.three _ ht n h1 (h2.trans_eq (N32_eq J t 2))
    · exact H.quarter _ ht n h1 (h2.trans_eq (N32_eq J t 3))
    · exact H.five _ ht n h1 (h2.trans_eq (N32_succ J t))
  · refine (tendsto_cfreq32 H r).congr fun t ↦ ?_
    rw [N32_eq]

/-- The weighting patterns, in the order `1/4, 1, 3, 5`. -/
def w32 : Fin 4 → Fin 4 → ℕ :=
  ![![64, 1, 24, 4], ![16, 1, 6, 1], ![16, 1, 24, 1], ![64, 1, 24, 1]]

/-- The limiting vectors are the normalized weighting patterns. -/
theorem P32_eq (r k : Fin 4) : P32 r k = (![93, 24, 42, 90] r)⁻¹ * w32 r k := by
  fin_cases r <;> fin_cases k <;> simp [P32, lim32, len32, w32] <;> norm_num

theorem P32_pos (r k : Fin 4) : 0 < P32 r k := by
  rw [P32_eq]
  refine mul_pos (inv_pos.2 (by fin_cases r <;> simp)) ?_
  fin_cases r <;> fin_cases k <;> simp [w32]

/-- **Example 3.2, corrected.** The region of exponential stability is the intersection of four
regions, with the weighting patterns `w32`. -/
theorem example_3_2_region {T : TimeScale} (D : Decomposition T) (h : Labelling D.g val32 c)
    (H : Ranges32 c J) :
    S T = ⋂ r, {l | ‖1 + 1 / 4 * l‖ ^ w32 r 0 * ‖1 + l‖ ^ w32 r 1 * ‖1 + 3 * l‖ ^ w32 r 2 *
      ‖1 + 5 * l‖ ^ w32 r 3 < 1} := by
  rw [S_eq_iInter_blocks D h (exists_length_bound
    (fun k ↦ by fin_cases k <;> simp [val32]) c) four_pos (blocks32 H) P32_pos]
  refine iInter_congr fun r ↦ ?_
  rw [show P32 r = fun k ↦ (![93, 24, 42, 90] r)⁻¹ * (w32 r k : ℝ) from funext (P32_eq r),
    region_smul _ _ (inv_pos.2 (by fin_cases r <;> simp))]
  ext l
  simp only [region, mem_ofPred_eq, Real.rpow_natCast, Finset.sum_filter, Finset.prod_filter,
    Fin.sum_univ_four, Fin.prod_univ_four]
  simp [val32]

/-! ### Such a time scale exists -/

/-- The run ends, preceded by `0`. -/
def N32' : ℕ → ℕ
  | 0 => 0
  | i + 1 => N32 3 i

theorem N32'_strictMono : StrictMono N32' := strictMono_nat_of_lt_succ fun i ↦ by
  cases i with
  | zero => decide
  | succ i => exact N32_strictMono le_rfl i.lt_succ_self

/-- Labels that follow the ranges of Example 3.2 from round `5` on. -/
noncomputable def c32 : ℕ → Fin 4 :=
  runLabel N32'_strictMono rfl fun i ↦ lab32 (Fin.ofNat 4 (i - 1))

theorem c32_eq (t : ℕ) (r : Fin 4) (i : ℕ) (h1 : N32 3 (4 * t + r) ≤ i)
    (h2 : i < N32 3 (4 * t + r + 1)) : c32 i = lab32 r := by
  have h := runLabel_eq N32'_strictMono rfl (fun i ↦ lab32 (Fin.ofNat 4 (i - 1)))
    (4 * t + r + 1) i h1 h2
  rw [c32, h]
  congr 1
  ext; simp [Fin.ofNat, Nat.mod_eq_of_lt r.2]

theorem ranges32 : Ranges32 c32 3 where
  large := le_rfl
  one j hj i h1 h2 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact c32_eq t 0 i ((N32_eq 3 t 0).trans_le h1) (h2.trans_eq (N32_eq 3 t 1).symm)
  three j hj i h1 h2 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact c32_eq t 1 i ((N32_eq 3 t 1).trans_le h1) (h2.trans_eq (N32_eq 3 t 2).symm)
  quarter j hj i h1 h2 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact c32_eq t 2 i ((N32_eq 3 t 2).trans_le h1) (h2.trans_eq (N32_eq 3 t 3).symm)
  five j hj i h1 h2 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact c32_eq t 3 i ((N32_eq 3 t 3).trans_le h1) (h2.trans_eq (N32_succ 3 t).symm)

/-- A time scale with constant graininesses in the runs of Example 3.2. -/
noncomputable def G32 : GrainSeq :=
  GrainSeq.ofLabels (fun k ↦ (val32 k).1) (fun k ↦ by fin_cases k <;> simp [val32]) c32

theorem labelling32 : Labelling G32.D.g val32 c32 := labelling_of_eq fun n ↦ by
  rw [GrainSeq.D_g]
  refine Prod.ext rfl ?_
  change false = (val32 (c32 n)).2
  generalize c32 n = k
  fin_cases k <;> rfl

/-- The time scale of Example 3.2 is irregular. -/
theorem example_3_2_irregular : ¬IsRegular G32.D.g := by
  refine (blocks32 ranges32).not_isRegular labelling32 (fun i j h ↦ ?_) four_pos (P32_pos 0 0)
    (r' := 2) (by simp only [P32_eq, w32]; norm_num [Matrix.cons_val_zero])
  fin_cases i <;> fin_cases j <;> simp [val32] at h ⊢ <;> norm_num at h

end ErgodicPSW
