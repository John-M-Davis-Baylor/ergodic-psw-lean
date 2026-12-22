/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Regular
import ErgodicPSW.Construct

/-!
# Sequences built from runs

Tools for the examples of Sections 2 and 3: a sequence of labels that is constant on the runs
`[N j, N (j+1))` has the block structure of `ErgodicPSW.Blocks`, and its relative frequencies can
be read off at the ends of the runs.
-/

open Set Filter Topology

namespace ErgodicPSW

open TimeScale PSW

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of terms with label `k` among the first `n`. -/
def cnt (c : ℕ → ι) (n : ℕ) (k : ι) : ℕ := ((Finset.range n).filter fun i ↦ c i = k).card

omit [Fintype ι] in
theorem cfreq_eq (c : ℕ → ι) (n : ℕ) (k : ι) : cfreq c n k = cnt c n k / n := by
  unfold cfreq freq cnt; congr!

omit [Fintype ι] in
theorem mul_cfreq (c : ℕ → ι) (n : ℕ) (k : ι) : n * cfreq c n k = cnt c n k := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [cnt]
  · rw [cfreq_eq, mul_div_cancel₀ _ (by positivity)]

omit [Fintype ι] in
theorem cnt_succ (c : ℕ → ι) (n : ℕ) (k : ι) :
    cnt c (n + 1) k = cnt c n k + if c n = k then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

omit [Fintype ι] in
/-- The count along a run. -/
theorem cnt_run {c : ℕ → ι} {a b : ℕ} {l : ι} (h : ∀ i, a ≤ i → i < b → c i = l) {n : ℕ}
    (h1 : a ≤ n) (h2 : n ≤ b) (k : ι) : cnt c n k = cnt c a k + if l = k then n - a else 0 := by
  induction n, h1 using Nat.le_induction with
  | base => simp
  | succ n h1 ih =>
    rw [cnt_succ, ih (by omega), h n h1 (by omega)]
    split_ifs <;> omega

/-- A sequence of labels that is constant on runs has a block structure. -/
def Blocks.ofRuns {c : ℕ → ι} {N : ℕ → ℕ} (hN : StrictMono N) {L : ℕ → ι}
    (h : ∀ j i, N j ≤ i → i < N (j + 1) → c i = L j) {p : ℕ} {P : Fin p → ι → ℝ}
    (hP : ∀ r : Fin p, Tendsto (fun j ↦ cfreq c (N (p * j + r))) atTop (𝓝 (P r))) :
    Blocks c p P where
  N := N
  strictMono := hN
  C := 0
  tendsto := hP
  linear j n h1 h2 := by
    have hlt : (0 : ℝ) < N (j + 1) - N j := sub_pos.2 (by exact_mod_cast hN j.lt_succ_self)
    have h1' : (N j : ℝ) ≤ n := by exact_mod_cast h1
    have h2' : (n : ℝ) ≤ N (j + 1) := by exact_mod_cast h2
    refine ⟨(n - N j) / (N (j + 1) - N j), ⟨div_nonneg (by linarith) hlt.le,
      (div_le_one hlt).2 (by linarith)⟩, by field_simp; ring, fun k ↦ ?_⟩
    simp only [mul_cfreq]
    rw [cnt_run (h j) h1 h2 k, cnt_run (h j) (hN j.lt_succ_self).le le_rfl k]
    refine (abs_eq_zero.2 ?_).le
    split_ifs
    · push_cast [h1, (hN j.lt_succ_self).le]; field_simp; ring
    · push_cast; field_simp; ring

/-- The run that contains the index `i`. -/
theorem exists_run {N : ℕ → ℕ} (hN : StrictMono N) (h0 : N 0 = 0) (i : ℕ) :
    ∃ j, N j ≤ i ∧ i < N (j + 1) := by
  have hex : ∃ j, i < N (j + 1) := ⟨i, (Nat.lt_succ_self i).trans_le (hN.id_le _)⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | j
  · omega
  · exact not_lt.1 (Nat.find_min hex (by omega))

theorem run_unique {N : ℕ → ℕ} (hN : StrictMono N) {i j j' : ℕ} (h1 : N j ≤ i)
    (h2 : i < N (j + 1)) (h3 : N j' ≤ i) (h4 : i < N (j' + 1)) : j = j' := by
  have h5 := hN.lt_iff_lt.1 (h1.trans_lt h4)
  have h6 := hN.lt_iff_lt.1 (h3.trans_lt h2)
  omega

/-- The sequence with label `L j` on the run `[N j, N (j+1))`. -/
noncomputable def runLabel {N : ℕ → ℕ} (hN : StrictMono N) (h0 : N 0 = 0) (L : ℕ → ι) (i : ℕ) :
    ι := L (exists_run hN h0 i).choose

omit [Fintype ι] [DecidableEq ι] in
theorem runLabel_eq {N : ℕ → ℕ} (hN : StrictMono N) (h0 : N 0 = 0) (L : ℕ → ι) (j i : ℕ)
    (h1 : N j ≤ i) (h2 : i < N (j + 1)) : runLabel hN h0 L i = L j := by
  have h := (exists_run hN h0 i).choose_spec
  exact congrArg L (run_unique hN h.1 h.2 h1 h2)

/-- **Relative frequencies from the block ends**: the upper frequency of a label is the largest
of its limiting frequencies at the block ends. -/
theorem Blocks.upperFreq_eq {c : ℕ → ι} {p : ℕ} (hp : 0 < p) {P : Fin p → ι → ℝ}
    (B : Blocks c p P) (k : ι) {r₀ : Fin p} (hr₀ : ∀ r, P r k ≤ P r₀ k) :
    upperFreq {i | c i = k} = P r₀ k := by
  have hsub : Tendsto (fun j ↦ B.N (p * j + r₀)) atTop atTop :=
    B.strictMono.tendsto_atTop.comp (tendsto_atTop_mono
      (fun j ↦ (Nat.le_mul_of_pos_left j hp).trans (Nat.le_add_right _ _)) tendsto_id)
  have h1 : Tendsto (fun j ↦ freq {i | c i = k} (B.N (p * j + r₀))) atTop (𝓝 (P r₀ k)) :=
    (tendsto_pi_nhds.1 (B.tendsto r₀)) k
  have hsum : ∀ r, ∑ j, P r j = 1 := by
    intro r
    have h2 := tendsto_finsetSum Finset.univ fun j _ ↦ (tendsto_pi_nhds.1 (B.tendsto r)) j
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with j hj
    refine (sum_cfreq c ?_).symm
    exact (Nat.zero_le _).trans_lt (B.strictMono
      (show 0 < p * j + r by have := Nat.mul_pos hp hj; omega))
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · obtain ⟨α, hα, h3⟩ := (B.eventually_neg_iff hp
      (fun j ↦ (if j = k then 1 else 0) - (P r₀ k + ε))).2 fun r ↦ by
        simp only [pair, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum r]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        linarith [hr₀ r]
    refine limsup_le_of_le (isCoboundedUnder_freq _) ?_
    filter_upwards [h3, eventually_gt_atTop 0] with n h3 hn
    simp only [pair, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_cfreq c hn] at h3
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h3
    change cfreq c n k ≤ _
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h4 : P r₀ k - ε ≤ upperFreq {i | c i = k} := by
      refine le_limsup_of_frequently_le ?_ (isBoundedUnder_freq _)
      exact hsub.frequently ((h1.eventually_const_lt (by linarith)).mono fun _ h ↦ h.le).frequently
    linarith

/-- If a label has different limiting frequencies at two block ends, its frequencies diverge. -/
theorem Blocks.not_tendsto {c : ℕ → ι} {p : ℕ} (hp : 0 < p) {P : Fin p → ι → ℝ}
    (B : Blocks c p P) (k : ι) {r r' : Fin p} (hne : P r k ≠ P r' k) (a : ℝ) :
    ¬Tendsto (freq {i | c i = k}) atTop (𝓝 a) := by
  intro h
  have hsub : ∀ r : Fin p, Tendsto (fun j ↦ B.N (p * j + r)) atTop atTop := fun r ↦
    B.strictMono.tendsto_atTop.comp (tendsto_atTop_mono
      (fun j ↦ (Nat.le_mul_of_pos_left j hp).trans (Nat.le_add_right _ _)) tendsto_id)
  have h1 : ∀ r, P r k = a := fun r ↦
    tendsto_nhds_unique ((tendsto_pi_nhds.1 (B.tendsto r)) k) (h.comp (hsub r))
  exact hne ((h1 r).trans (h1 r').symm)

/-- The purely discrete sequence with values `v (c n)`. -/
def GrainSeq.ofLabels (v : ι → ℝ) (hv : ∀ k, 0 < v k) [Nonempty ι] (c : ℕ → ι) : GrainSeq where
  s n := v (c n)
  star _ := false
  pos n := hv _
  tendsto := by
    obtain ⟨k, hk⟩ := Finite.exists_min v
    exact tendsto_sum_of_le (hv k) fun n ↦ hk _
  maximal := by simp

/-- A sequence that takes only the values `m k` is labelled exactly. -/
theorem labelling_of_eq {g : ℕ → ℝ × Bool} {m : ι → ℝ × Bool} {c : ℕ → ι}
    (h : ∀ n, g n = m (c n)) : Labelling g m c := fun ε hε ↦
  Eventually.of_forall fun n ↦ by rw [h]; exact ⟨by simpa using hε, rfl⟩

/-- Relative frequencies when the sequence takes finitely many values. -/
theorem relFreq_eq_upperFreq {g : ℕ → ℝ × Bool} {m : ι → ℝ × Bool} {c : ℕ → ι}
    (h : ∀ n, g n = m (c n)) (hm : Function.Injective m) {k : ι}
    (hk : ∃ᶠ n in atTop, c n = k) : relFreq g (m k) = upperFreq {i | c i = k} := by
  obtain ⟨ε, hε, hiso⟩ := exists_isolating (finite_range m) (m k)
  have h1 : {n | g n = m k} = {i | c i = k} := by ext n; simp [h, hm.eq_iff]
  rw [← h1]
  exact relFreq_eq_of_isolated (hk.mono fun n hn ↦ by rw [h, hn]) hε
    fun n hn ↦ hiso _ ⟨c n, (h n).symm⟩ hn.1.le hn.2

end ErgodicPSW
