/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Runs
import ErgodicPSW.Algorithm

/-!
# Block structures with periodic patterns

* `Blocks.ofPatterns`: a sequence of labels that is periodic with a fixed period on each block has a
  block structure.
* `cyclic_region`: the region of exponential stability when the labels occur with fixed counts in
  every cycle.
* `tendsto_of_contraction`: limits of the scaled block counts.
-/

open Set Filter Topology

namespace ErgodicPSW

open TimeScale PSW

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem cnt_le (c : ℕ → ι) (n : ℕ) (k : ι) : cnt c n k ≤ n := by
  simpa [cnt] using Finset.card_filter_le (Finset.range n) fun i ↦ c i = k

omit [Fintype ι] in
theorem cnt_add_period {f : ℕ → ι} {q : ℕ} (hf : ∀ i, f (i + q) = f i) (n : ℕ) (k : ι) :
    cnt f (n + q) k = cnt f n k + cnt f q k := by
  induction n with
  | zero => simp [cnt]
  | succ n ih => rw [show n + 1 + q = n + q + 1 by ring, cnt_succ, ih, cnt_succ, hf]; ring

omit [Fintype ι] in
/-- The counts of a periodic sequence deviate from linear growth by at most the period. -/
theorem abs_cnt_sub_le {f : ℕ → ι} {q : ℕ} (hq : 0 < q) (hf : ∀ i, f (i + q) = f i) (n : ℕ)
    (k : ι) : |(cnt f n k : ℝ) - n * (cnt f q k / q)| ≤ q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n q with h | h
    · have h1 : (cnt f n k : ℝ) ≤ n := by exact_mod_cast cnt_le f n k
      have h2 : (cnt f q k : ℝ) / q ≤ 1 := (div_le_one hq').2 (by exact_mod_cast cnt_le f q k)
      have h3 : (0 : ℝ) ≤ cnt f q k / q := by positivity
      have h4 : (n : ℝ) ≤ q := by exact_mod_cast h.le
      have h5 : (0 : ℝ) ≤ cnt f n k := by positivity
      have h6 : (0 : ℝ) ≤ n := by positivity
      rw [abs_le]; constructor <;> nlinarith
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h
      have := ih r (by omega)
      rw [cnt_add_period hf]
      push_cast
      rwa [show (cnt f r k : ℝ) + cnt f q k - (r + q) * (cnt f q k / q) =
        cnt f r k - r * (cnt f q k / q) by field_simp; ring]

omit [Fintype ι] in
theorem cnt_sub_cnt {c f : ℕ → ι} {a b : ℕ} (h : ∀ i, a ≤ i → i < b → c i = f i) {n : ℕ}
    (h1 : a ≤ n) (h2 : n ≤ b) (k : ι) : cnt c n k + cnt f a k = cnt c a k + cnt f n k := by
  induction n, h1 using Nat.le_induction with
  | base => ring
  | succ n h1 ih =>
    have := ih (by omega)
    rw [cnt_succ, cnt_succ, h n h1 (by omega)]; omega

/-- A sequence of labels that has period `q` on every block has a block structure. -/
noncomputable def Blocks.ofPatterns {c : ℕ → ι} {N : ℕ → ℕ} (hN : StrictMono N) {q : ℕ}
    (hq : 0 < q) {L : ℕ → ℕ → ι} (hL : ∀ j i, L j (i + q) = L j i)
    (h : ∀ j i, N j ≤ i → i < N (j + 1) → c i = L j i) {p : ℕ} {P : Fin p → ι → ℝ}
    (hP : ∀ r : Fin p, Tendsto (fun j ↦ cfreq c (N (p * j + r))) atTop (𝓝 (P r))) :
    Blocks c p P where
  N := N
  strictMono := hN
  C := 4 * q
  tendsto := hP
  linear j n h1 h2 := by
    have hlt : (0 : ℝ) < N (j + 1) - N j := sub_pos.2 (by exact_mod_cast hN j.lt_succ_self)
    have h1' : (N j : ℝ) ≤ n := by exact_mod_cast h1
    have h2' : (n : ℝ) ≤ N (j + 1) := by exact_mod_cast h2
    set θ := ((n : ℝ) - N j) / (N (j + 1) - N j)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hlt.le
    have hθ1 : θ ≤ 1 := (div_le_one hlt).2 (by linarith)
    have hθ : θ * (N (j + 1) - N j) = n - N j := div_mul_cancel₀ _ hlt.ne'
    refine ⟨θ, ⟨hθ0, hθ1⟩, by linarith, fun k ↦ ?_⟩
    simp only [mul_cfreq]
    have e1 : (cnt c n k : ℝ) + cnt (L j) (N j) k = cnt c (N j) k + cnt (L j) n k := by
      exact_mod_cast cnt_sub_cnt (h j) h1 h2 k
    have e2 : (cnt c (N (j + 1)) k : ℝ) + cnt (L j) (N j) k =
        cnt c (N j) k + cnt (L j) (N (j + 1)) k := by
      exact_mod_cast cnt_sub_cnt (h j) (hN j.lt_succ_self).le le_rfl k
    set ρ : ℝ := cnt (L j) q k / q
    have a1 := abs_le.1 (abs_cnt_sub_le hq (hL j) n k)
    have a2 := abs_le.1 (abs_cnt_sub_le hq (hL j) (N j) k)
    have a3 := abs_le.1 (abs_cnt_sub_le hq (hL j) (N (j + 1)) k)
    have key : (cnt c n k : ℝ) - ((1 - θ) * cnt c (N j) k + θ * cnt c (N (j + 1)) k) =
        (cnt (L j) n k - n * ρ) - (cnt (L j) (N j) k - N j * ρ) -
          θ * ((cnt (L j) (N (j + 1)) k - N (j + 1) * ρ) - (cnt (L j) (N j) k - N j * ρ)) := by
      linear_combination e1 - θ * e2 - ρ * hθ
    rw [key, abs_le]
    set x := (cnt (L j) (N (j + 1)) k - N (j + 1) * ρ) - (cnt (L j) (N j) k - N j * ρ)
    have hx1 : -(2 * q) ≤ x := by simp only [x]; linarith [a3.1, a2.2]
    have hx2 : x ≤ 2 * q := by simp only [x]; linarith [a3.2, a2.1]
    have hq0 : (0 : ℝ) ≤ q := by positivity
    have hy1 : θ * x ≤ 2 * q := by nlinarith
    have hy2 : -(2 * q) ≤ θ * x := by nlinarith
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- **Labels with fixed counts in every cycle.** If every cycle of `K` terms has `d k` terms with
label `k`, then `S(T)` is the region (2.7) with the weights `d k`. An asymptotic interval length
may be zero here, as in the example (2.2). -/
theorem cyclic_region {T : TimeScale} (D : Decomposition T) {m : ι → ℝ × Bool} {c : ℕ → ι}
    (h : Labelling D.g m c) {K : ℕ} (hK : 0 < K) {d : ι → ℕ}
    (hd : ∀ k n, cycleCount {i | c i = k} K n = d k) (hpos : ∀ k, 0 < d k)
    (hm : 0 < pair (fun k ↦ (m k).1) fun k ↦ (d k : ℝ)) :
    S T = region m fun k ↦ (d k : ℝ) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hlim : Tendsto (cfreq c) atTop (𝓝 fun k ↦ (K : ℝ)⁻¹ * d k) := tendsto_pi_nhds.2 fun k ↦ by
    have := tendsto_freq_of_cycleCount hK (hd k)
    rwa [div_eq_inv_mul] at this
  have h1 : pair (fun k ↦ (m k).1) (fun k ↦ (K : ℝ)⁻¹ * d k) =
      (K : ℝ)⁻¹ * pair (fun k ↦ (m k).1) fun k ↦ (d k : ℝ) := by
    simp only [pair, Finset.mul_sum, mul_assoc]
  have h2 : 0 < pair (fun k ↦ (m k).1) (fun k ↦ (K : ℝ)⁻¹ * d k) := by rw [h1]; positivity
  have h3 : ∀ k, 0 < (K : ℝ)⁻¹ * d k := fun k ↦
    mul_pos (inv_pos.2 hK') (by exact_mod_cast hpos k)
  rw [S_eq_iInter_cluster D h ⟨_, half_pos h2,
      (((continuous_pair _).tendsto _).comp hlim |>.eventually_const_lt (half_lt_self h2)).mono
        fun _ h ↦ h.le⟩
      (by rw [limitVectors_eq_of_tendsto hlim]; rintro _ rfl; exact h3),
    limitVectors_eq_of_tendsto hlim, biInter_singleton, region_smul _ _ (inv_pos.2 hK')]

/-- Labels with fixed counts in every cycle make the time scale regular. -/
theorem cyclic_isRegular {g : ℕ → ℝ × Bool} {m : ι → ℝ × Bool} {c : ℕ → ι} (h : Labelling g m c)
    (hm : Function.Injective m) {K : ℕ} (hK : 0 < K) {d : ι → ℕ}
    (hd : ∀ k n, cycleCount {i | c i = k} K n = d k) (hpos : ∀ k, 0 < d k) : IsRegular g := by
  classical
  have hfreq : ∀ k, ∃ᶠ n in atTop, c n = k := fun k ↦ frequently_atTop.2 fun N ↦ by
    obtain ⟨i, hi, hc⟩ := cycleCount_pos_iff.1 ((hd k N).symm ▸ hpos k)
    rw [cycle, Finset.mem_Ico] at hi
    exact ⟨i, (Nat.le_mul_of_pos_right N hK).trans hi.1, hc⟩
  have hcases : ∀ x ∈ asymptotic g, ∃ k, x = m k := by
    intro x hx
    by_contra hcon
    push Not at hcon
    obtain ⟨ε, hε, hiso⟩ := exists_isolating (finite_range m) x
    obtain ⟨n, h1, h2⟩ := ((mem_asymptotic_iff.1 hx (ε / 2) (by positivity)).and_eventually
      (h (ε / 2) (by positivity))).exists
    have h4 := abs_lt.1 h1.1; have h5 := abs_lt.1 h2.1
    exact hcon (c n) (hiso _ ⟨c n, rfl⟩ (abs_le.2 ⟨by linarith, by linarith⟩)
      (h2.2.symm.trans h1.2)).symm
  refine ⟨K, fun x ↦ {i | m (c i) = x}, fun x ↦ cycleCount {i | m (c i) = x} K 0, hK, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, rfl⟩ := hcases x hx
    simpa only [hm.eq_iff] using isMaximalSub_label h hm (hfreq k)
  · intro x hx n
    obtain ⟨k, rfl⟩ := hcases x hx
    simp only [hm.eq_iff, hd]

/-- Counts of a label in the cycles of a periodic sequence of labels. -/
theorem cycleCount_of_periodic {c : ℕ → ι} {K : ℕ} (hc : ∀ i, c (i + K) = c i) (k : ι) (n : ℕ) :
    cycleCount {i | c i = k} K n = cnt c K k := by
  classical
  have h1 : ∀ n, cnt c (n * K) k = n * cnt c K k := by
    intro n
    induction n with
    | zero => simp [cnt]
    | succ n ih => rw [add_mul, one_mul, cnt_add_period hc, ih]; ring
  have h2 : cnt c ((n + 1) * K) k = cnt c (n * K) k + cycleCount {i | c i = k} K n := by
    unfold cnt cycleCount cycle
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico,
        mem_ofPred_eq, add_mul]
      by_cases c i = k <;> simp_all <;> omega
    · rw [Finset.disjoint_left]
      intro i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
  rw [h1, h1] at h2
  linarith

theorem Blocks.tendsto_N {c : ℕ → ι} {p : ℕ} (hp : 0 < p) {P : Fin p → ι → ℝ} (B : Blocks c p P)
    (r : Fin p) : Tendsto (fun j ↦ B.N (p * j + r)) atTop atTop :=
  B.strictMono.tendsto_atTop.comp (tendsto_atTop_mono
    (fun j ↦ (Nat.le_mul_of_pos_left j hp).trans (Nat.le_add_right _ _)) tendsto_id)

/-- A label with a positive limiting frequency at one of the block ends occurs infinitely often. -/
theorem Blocks.frequently_label {c : ℕ → ι} {p : ℕ} (hp : 0 < p) {P : Fin p → ι → ℝ}
    (B : Blocks c p P) {r : Fin p} {k : ι} (hP : 0 < P r k) : ∃ᶠ n in atTop, c n = k := by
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
  exact hP.ne' (tendsto_nhds_unique ((tendsto_pi_nhds.1 (B.tendsto r)) k)
    (h1.comp (B.tendsto_N hp r)))

/-- A time scale whose coupled frequencies differ at two block ends is irregular. -/
theorem Blocks.not_isRegular {g : ℕ → ℝ × Bool} {m : ι → ℝ × Bool} {c : ℕ → ι}
    (h : Labelling g m c) (hm : Function.Injective m) {p : ℕ} (hp : 0 < p) {P : Fin p → ι → ℝ}
    (B : Blocks c p P) {k : ι} {r r' : Fin p} (hP : 0 < P r k) (hne : P r k ≠ P r' k) :
    ¬IsRegular g := by
  rintro ⟨K, Sm, d, hreg⟩
  have h1 := isMaximalSub_label h hm (B.frequently_label hp hP)
  have hmem : m k ∈ asymptotic g := mem_asymptotic_iff.2 fun ε hε ↦
    ((B.frequently_label hp hP).and_eventually (h ε hε)).mono fun n hn ↦ by
      rw [← hn.1]; exact hn.2
  have h2 := hreg.maximal _ hmem
  exact B.not_tendsto hp k hne _ (tendsto_freq_congr (h1.2 _ h2.1) (h2.2 _ h1.1)
    (hreg.tendsto_freq hmem))

/-- If `x (j+1) = x j / 4 + y j` and `y j → y`, then `x j → 4 y / 3`. -/
theorem tendsto_of_contraction {x y : ℕ → ℝ} {b : ℝ} (hy : Tendsto y atTop (𝓝 b))
    (h : ∀ j, x (j + 1) = x j / 4 + y j) : Tendsto x atTop (𝓝 (4 / 3 * b)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy (ε / 4) (by positivity)
  set M := |x N - 4 / 3 * b|
  have key : ∀ i, |x (N + i) - 4 / 3 * b| ≤ M * (1 / 4) ^ i + ε / 3 := by
    intro i
    induction i with
    | zero => simp only [add_zero, pow_zero, mul_one, M]; linarith
    | succ i ih =>
      have h1 := hN (N + i) (by omega)
      rw [Real.dist_eq, abs_lt] at h1
      rw [abs_le] at ih
      rw [← add_assoc, h, pow_succ, abs_le]
      constructor <;> linarith [ih.1, ih.2, h1.1, h1.2]
  have h2 : Tendsto (fun i : ℕ ↦ M * (1 / 4 : ℝ) ^ i) atTop (𝓝 (M * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul M
  rw [mul_zero] at h2
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (h2.eventually_lt_const (show 0 < ε / 3 by positivity))
  refine ⟨N + N', fun n hn ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  rw [Real.dist_eq]
  linarith [key i, hN' i (by omega)]

end ErgodicPSW
