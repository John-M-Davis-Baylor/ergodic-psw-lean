/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Criterion

/-!
# Periodic, almost periodic and regular time scales (Jackson–Davis, Definition 2.3, Theorem 2.2)

## Main definitions

* `IsPeriodic`, `IsAlmostPeriodic`, `IsRegular` (**Definition 2.3**) for the sequence of extended
  graininesses. In the almost periodic case we require every term to belong to `M_∞`, as the
  paper's wording "permutations of the `K` points" suggests; the printed counting condition alone
  does not imply regularity.

## Main statements

* `IsPeriodic.isAlmostPeriodic`, `IsAlmostPeriodic.isRegular`: the inclusions after Example 2.1.
* `RegularData.tendsto_freq`, `RegularData.relFreq_eq`: for a regular sequence the partial
  frequencies converge, and `p_m = d_m / K`.
* `theorem_2_2`: **Theorem 2.2** for bounded graininess.
* `equation_3_1`: the oscillation bound (3.1).
-/

open Set Filter Topology

namespace ErgodicPSW

open TimeScale PSW

/-- The `n`-th cycle of `K` consecutive indices. -/
def cycle (K n : ℕ) : Finset ℕ := Finset.Ico (n * K) ((n + 1) * K)

open Classical in
/-- The number of members of `Q` in the `n`-th cycle. -/
noncomputable def cycleCount (Q : Set ℕ) (K n : ℕ) : ℕ := ((cycle K n).filter (· ∈ Q)).card

theorem cycleCount_pos_iff {Q : Set ℕ} {K n : ℕ} :
    0 < cycleCount Q K n ↔ ∃ i ∈ cycle K n, i ∈ Q := by
  classical
  unfold cycleCount
  rw [Finset.card_pos]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩,
    fun ⟨i, h1, h2⟩ ↦ ⟨i, Finset.mem_filter.2 ⟨h1, h2⟩⟩⟩

/-- **Definition 2.3(1).** -/
def IsPeriodic (g : ℕ → ℝ × Bool) : Prop := ∃ K > 0, ∀ n, g (n + K) = g n

/-- **Definition 2.3(2).** Every term belongs to `M_∞`, and each `m ∈ M_∞` occurs equally often in
every cycle. -/
def IsAlmostPeriodic (g : ℕ → ℝ × Bool) : Prop :=
  ∃ K > 0, ∃ d : ℝ × Bool → ℕ, (∀ n, g n ∈ asymptotic g) ∧
    ∀ m ∈ asymptotic g, ∀ n, cycleCount {i | g i = m} K n = d m

/-- The data of **Definition 2.3(3)**: a cycle length `K`, maximal subsequences `S m`, and the
number `d m` of members of `S m` in each cycle. -/
structure RegularData (g : ℕ → ℝ × Bool) (K : ℕ) (S : ℝ × Bool → Set ℕ) (d : ℝ × Bool → ℕ) :
    Prop where
  pos : 0 < K
  maximal : ∀ m ∈ asymptotic g, IsMaximalSub g m (S m)
  count : ∀ m ∈ asymptotic g, ∀ n, cycleCount (S m) K n = d m

/-- **Definition 2.3(3).** -/
def IsRegular (g : ℕ → ℝ × Bool) : Prop := ∃ K S d, RegularData g K S d

/-- **Definition 2.3(1) implies (2).** -/
theorem IsPeriodic.isAlmostPeriodic {g : ℕ → ℝ × Bool} (h : IsPeriodic g) :
    IsAlmostPeriodic g := by
  classical
  obtain ⟨K, hK, h⟩ := h
  have hmul : ∀ j n, g (n + j * K) = g n := by
    intro j; induction j with
    | zero => simp
    | succ j ih => intro n; rw [add_mul, one_mul, ← add_assoc, h, ih]
  refine ⟨K, hK, fun m ↦ cycleCount {i | g i = m} K 0, fun n ↦ ?_, fun m _ n ↦ ?_⟩
  · refine mem_asymptotic_iff.2 fun ε hε ↦ frequently_atTop.2 fun N ↦ ⟨n + N * K, ?_, ?_⟩
    · nlinarith
    · rw [hmul]; exact ⟨by simpa using hε, rfl⟩
  · unfold cycleCount
    symm
    refine Finset.card_bij (fun i _ ↦ i + n * K) ?_ (fun _ _ _ _ h ↦ by omega) ?_
    · intro i hi
      simp only [cycle, Finset.mem_filter, Finset.mem_Ico, mem_ofPred_eq, zero_mul, zero_add,
        one_mul, add_mul, hmul] at hi ⊢
      exact ⟨⟨by omega, by omega⟩, hi.2⟩
    · intro i hi
      simp only [cycle, Finset.mem_filter, Finset.mem_Ico, mem_ofPred_eq, zero_mul, zero_add,
        one_mul, add_mul] at hi ⊢
      refine ⟨i - n * K, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      rw [← hmul n (i - n * K), Nat.sub_add_cancel hi.1.1]; exact hi.2

theorem mem_cycle_div {K : ℕ} (hK : 0 < K) (n : ℕ) : n ∈ cycle K (n / K) := by
  rw [cycle, Finset.mem_Ico, mul_comm, mul_comm _ K, Nat.mul_add, mul_one]
  exact ⟨Nat.mul_div_le n K, by have := Nat.lt_div_mul_add hK (a := n); linarith⟩

/-- **Definition 2.3(2) implies (3).** -/
theorem IsAlmostPeriodic.isRegular {g : ℕ → ℝ × Bool} (h : IsAlmostPeriodic g) :
    IsRegular g := by
  classical
  obtain ⟨K, hK, d, hg, hd⟩ := h
  -- every value of `g` already occurs in the first cycle
  have hval : range g ⊆ g '' (Finset.range K : Set ℕ) := by
    rintro _ ⟨n, rfl⟩
    have h1 : 0 < cycleCount {i | g i = g n} K (n / K) :=
      cycleCount_pos_iff.2 ⟨n, mem_cycle_div hK n, rfl⟩
    rw [hd _ (hg n), ← hd _ (hg n) 0] at h1
    obtain ⟨i, hi⟩ := cycleCount_pos_iff.1 h1
    rw [cycle, Finset.mem_Ico] at hi
    exact ⟨i, by simpa using hi.1, hi.2⟩
  have hfin : (range g).Finite := (((Finset.range K).finite_toSet).image g).subset hval
  refine ⟨K, fun m ↦ {i | g i = m}, d, hK, fun m hm ↦ ?_, hd⟩
  obtain ⟨ε, hε, hiso⟩ := exists_isolating hfin m
  have hnear : ∀ n, Near ε (g n) m → g n = m := fun n hn ↦ hiso _ ⟨n, rfl⟩ hn.1.le hn.2
  refine ⟨mem_sub_iff.2 ⟨Nat.frequently_atTop_iff_infinite.1
    ((mem_asymptotic_iff.1 hm ε hε).mono hnear), fun δ hδ ↦ ⟨0, fun n _ hn ↦ ?_⟩⟩, fun Q hQ ↦ ?_⟩
  · rw [show g n = m from hn]; exact ⟨by simpa using hδ, rfl⟩
  · obtain ⟨N, hN⟩ := (mem_sub_iff.1 hQ).2 ε hε
    refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
    by_contra h
    exact hn.2 (hnear n (hN n (not_lt.1 h) hn.1))

/-! ### Frequencies of regular sequences -/

/-- If every cycle of length `K` contains `d` members of `Q`, then the partial frequency of `Q`
after `n` terms differs from `d / K` by at most `d / n`. -/
theorem abs_freq_sub_le_of_cycleCount {Q : Set ℕ} {K d : ℕ} (hK : 0 < K)
    (h : ∀ n, cycleCount Q K n = d) {n : ℕ} (hn : 0 < n) : |freq Q n - d / K| ≤ d / n := by
  classical
  set N : ℕ → ℕ := fun n ↦ ((Finset.range n).filter (· ∈ Q)).card
  have hN : ∀ q, N (q * K) = q * d := by
    intro q
    induction q with
    | zero => simp [N]
    | succ q ih =>
      have : (Finset.range ((q + 1) * K)).filter (· ∈ Q) =
          (Finset.range (q * K)).filter (· ∈ Q) ∪ (cycle K q).filter (· ∈ Q) := by
        rw [← Finset.filter_union]; congr 1
        ext i; simp only [cycle, Finset.mem_union, Finset.mem_range, Finset.mem_Ico, add_mul]
        omega
      have hdisj : Disjoint ((Finset.range (q * K)).filter (· ∈ Q))
          ((cycle K q).filter (· ∈ Q)) := by
        refine Finset.disjoint_filter_filter (Finset.disjoint_left.2 fun i h1 h2 ↦ ?_)
        rw [Finset.mem_range] at h1; rw [cycle, Finset.mem_Ico] at h2; omega
      have h2 := h q
      unfold cycleCount at h2
      simp only [N] at ih ⊢
      rw [this, Finset.card_union_of_disjoint hdisj, ih, h2]; ring
  have hmono : Monotone N := fun a b hab ↦
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb : ∀ n : ℕ, |(N n : ℝ) - n * (d / K)| ≤ d := by
    intro n
    have h1 := hmono (Nat.div_mul_le_self n K)
    have h2 := hmono (Nat.lt_succ_iff.1 (Nat.lt_succ_of_lt (Nat.lt_div_mul_add hK (a := n))))
    rw [show n / K * K + K = (n / K + 1) * K by ring, hN] at h2
    rw [hN] at h1
    have h3 : ((n / K : ℕ) : ℝ) * K ≤ n := by exact_mod_cast Nat.div_mul_le_self n K
    have h4 : (n : ℝ) ≤ ((n / K : ℕ) + 1) * K := by
      have := (Nat.lt_div_mul_add hK (a := n)).le
      calc (n : ℝ) ≤ ((n / K * K + K : ℕ) : ℝ) := by exact_mod_cast this
        _ = _ := by push_cast; ring
    have h1' : ((n / K : ℕ) : ℝ) * d ≤ N n := by exact_mod_cast h1
    have h2' : (N n : ℝ) ≤ ((n / K : ℕ) + 1) * d := by exact_mod_cast h2
    have hd : (0 : ℝ) ≤ d / K := by positivity
    have h5 := mul_le_mul_of_nonneg_right h3 hd
    have h6 := mul_le_mul_of_nonneg_right h4 hd
    rw [mul_assoc, mul_div_cancel₀ _ hK'.ne'] at h5 h6
    rw [abs_le]; constructor <;> linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn',
    show |freq Q n - d / K| * n = |(freq Q n - d / K) * n| by rw [abs_mul, abs_of_pos hn'], sub_mul]
  have : freq Q n * n = N n := by unfold freq; rw [div_mul_cancel₀ _ hn'.ne']
  rw [this, mul_comm (_ / _)]
  exact hb n

/-- If every cycle of length `K` contains `d` members of `Q`, then `Q` has frequency `d / K`. -/
theorem tendsto_freq_of_cycleCount {Q : Set ℕ} {K d : ℕ} (hK : 0 < K)
    (h : ∀ n, cycleCount Q K n = d) : Tendsto (freq Q) atTop (𝓝 (d / K)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact abs_freq_sub_le_of_cycleCount hK h hn

variable {g : ℕ → ℝ × Bool} {K : ℕ} {S : ℝ × Bool → Set ℕ} {d : ℝ × Bool → ℕ}

theorem RegularData.tendsto_freq (h : RegularData g K S d) {m : ℝ × Bool}
    (hm : m ∈ asymptotic g) : Tendsto (freq (S m)) atTop (𝓝 (d m / K)) :=
  tendsto_freq_of_cycleCount h.pos (h.count m hm)

/-- **Relative frequencies of regular time scales**: `p_m = d_m / K`. -/
theorem RegularData.relFreq_eq (h : RegularData g K S d) {m : ℝ × Bool}
    (hm : m ∈ asymptotic g) : relFreq g m = d m / K := by
  rw [relFreq_eq_of_isMaximalSub (h.maximal m hm), upperFreq_eq_of_tendsto (h.tendsto_freq hm)]

theorem RegularData.d_pos (h : RegularData g K S d) {m : ℝ × Bool} (hm : m ∈ asymptotic g) :
    0 < d m := by
  classical
  obtain ⟨n, hn⟩ := (h.maximal m hm).1.1.nonempty
  rw [← h.count m hm (n / K)]
  exact cycleCount_pos_iff.2 ⟨n, mem_cycle_div h.pos n, hn⟩

/-! ### Labelling a sequence with finitely many limit values -/

/-- A bounded sequence with finite `M_∞` can be labelled by `M_∞`; the labels agree with any given
maximal subsequences up to finitely many terms. -/
theorem exists_labelling {g : ℕ → ℝ × Bool} (hbdd : ∃ C, ∀ n, |(g n).1| ≤ C)
    [Fintype (asymptotic g)] {S : ℝ × Bool → Set ℕ}
    (hS : ∀ m ∈ asymptotic g, IsMaximalSub g m (S m)) :
    ∃ c : ℕ → asymptotic g, Labelling g (Subtype.val : asymptotic g → ℝ × Bool) c ∧
      ∀ k : asymptotic g, ({i | c i = k} \ S k).Finite ∧ (S k \ {i | c i = k}).Finite := by
  classical
  obtain ⟨C, hC⟩ := hbdd
  have hK : IsCompact (Icc (-C) C ×ˢ (univ : Set Bool)) := isCompact_Icc.prod isCompact_univ
  have hgK : ∀ n, g n ∈ Icc (-C) C ×ˢ (univ : Set Bool) := fun n ↦ ⟨abs_le.1 (hC n), mem_univ _⟩
  -- all but finitely many terms are labelled by some `m`
  have hcov : ∀ᶠ n in atTop, ∃ k : asymptotic g, n ∈ S k := by
    by_contra hcon
    rw [not_eventually] at hcon
    obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop hcon
    obtain ⟨m, -, ψ, hψ, h2⟩ := hK.tendsto_subseq fun n ↦ hgK (φ n)
    have hm : m ∈ asymptotic g :=
      h2.mapClusterPt.of_comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
    have hQ : range (φ ∘ ψ) ∈ Sub g m := by
      refine mem_sub_iff.2 ⟨infinite_range_of_injective (hφ.comp hψ).injective, fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_iff_near.1 h2 ε hε)
      refine ⟨(φ ∘ ψ) N, ?_⟩
      rintro _ hn ⟨j, rfl⟩
      exact hN j ((hφ.comp hψ).le_iff_le.1 hn)
    refine (infinite_range_of_injective (hφ.comp hψ).injective)
      (((hS m hm).2 _ hQ).subset ?_)
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j, rfl⟩, fun h ↦ h1 (ψ j) ⟨⟨m, hm⟩, h⟩⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hcov
  let c : ℕ → asymptotic g := fun n ↦
    if h : ∃ k : asymptotic g, n ∈ S k then h.choose else (hN₀ N₀ le_rfl).choose
  have hc : ∀ n ≥ N₀, n ∈ S (c n) := fun n hn ↦ by
    simp only [c, hN₀ n hn, dif_pos]; exact (hN₀ n hn).choose_spec
  have hnear : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ k : asymptotic g, n ∈ S k → Near ε (g n) k := by
    intro ε hε
    choose N hN using fun k : asymptotic g ↦ (mem_sub_iff.1 (hS k k.2).1).2 ε hε
    exact ⟨Finset.univ.sup N, fun n hn k hk ↦
      hN k n ((Finset.le_sup (Finset.mem_univ k)).trans hn) hk⟩
  refine ⟨c, fun ε hε ↦ ?_, fun k ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨N, hN⟩ := hnear ε hε
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop N₀] with n h1 h2
    exact hN n h1 _ (hc n h2)
  · refine (Set.finite_lt_nat N₀).subset fun n hn ↦ ?_
    by_contra h
    have h1 := hc n (not_lt.1 h)
    rw [show c n = k from hn.1] at h1
    exact hn.2 h1
  · obtain ⟨ε, hε, hiso⟩ := exists_isolating (asymptotic g).toFinite (k : ℝ × Bool)
    obtain ⟨N, hN⟩ := hnear (ε / 2) (by positivity)
    refine (Set.finite_lt_nat (max N N₀)).subset fun n hn ↦ ?_
    by_contra h
    have h1 := max_le_iff.1 (not_lt.1 (show ¬ n < max N N₀ from h))
    have h2 := hN n h1.1 k hn.1
    have h3 := hN n h1.1 _ (hc n h1.2)
    refine hn.2 (Subtype.ext (hiso _ (c n).2 ?_ (h3.2.symm.trans h2.2)))
    have h4 := abs_lt.1 h2.1; have h5 := abs_lt.1 h3.1
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tendsto_freq_congr {Q R : Set ℕ} (h1 : (Q \ R).Finite) (h2 : (R \ Q).Finite) {a : ℝ}
    (h : Tendsto (freq Q) atTop (𝓝 a)) : Tendsto (freq R) atTop (𝓝 a) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n : ℕ ↦ freq Q n - h1.toFinset.card / n)
    (h := fun n : ℕ ↦ freq Q n + h2.toFinset.card / n) ?_ ?_ ?_ ?_
  · simpa using h.sub (tendsto_const_div_atTop_nhds_zero_nat (h1.toFinset.card : ℝ))
  · simpa using h.add (tendsto_const_div_atTop_nhds_zero_nat (h2.toFinset.card : ℝ))
  · exact fun n ↦ by have := freq_le_of_diff_finite h1 n; simp only; linarith
  · exact fun n ↦ freq_le_of_diff_finite h2 n

theorem limitVectors_eq_of_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℕ → ι}
    {v : ι → ℝ} (h : Tendsto (cfreq c) atTop (𝓝 v)) : limitVectors c = {v} := by
  ext w
  rw [mem_singleton_iff]
  constructor
  · intro hw
    by_contra hne
    obtain ⟨u, u', hu, hu', h1, h2, h3⟩ := t2_separation hne
    obtain ⟨n, h4, h5⟩ := ((mapClusterPt_iff_frequently.1 hw _ (hu.mem_nhds h1)).and_eventually
      (h (hu'.mem_nhds h2))).exists
    exact h3.le_bot ⟨h4, h5⟩
  · rintro rfl; exact h.mapClusterPt

/-- **Theorem 2.2.** Let the extended graininesses of `T` be regular and bounded, with finitely
many asymptotic values, all positive, and let `d m` be the number of members of the maximal
subsequence of `m` in each cycle. Then `λ ∈ S(T)` iff

`exp ((∑ d(m*) m*) Re λ) ∏ |1 + m λ| ^ d(m) < 1`,

the sum over the interval lengths and the product over the scattered graininesses in `M_∞`.
Boundedness is not assumed in the paper, but is needed: see `ErgodicPSW.unbounded_regular`. -/
theorem theorem_2_2 {T : TimeScale} (D : Decomposition T) (hreg : RegularData D.g K S d)
    (hbdd : ∃ C, ∀ n, D.s n ≤ C) [Fintype (asymptotic D.g)]
    (hpos : ∀ m ∈ asymptotic D.g, 0 < m.1) (l : ℂ) :
    l ∈ PSW.S T ↔
      Real.exp ((∑ k : asymptotic D.g with k.1.2 = true, d k * k.1.1) * l.re) *
        ∏ k : asymptotic D.g with k.1.2 = false, ‖1 + (k.1.1 : ℂ) * l‖ ^ d k < 1 := by
  classical
  have hbdd' : ∃ C, ∀ n, |(D.g n).1| ≤ C := by
    obtain ⟨C, hC⟩ := hbdd
    exact ⟨C, fun n ↦ (abs_of_pos (D.s_pos n)).le.trans (hC n)⟩
  obtain ⟨c, hc, hcS⟩ := exists_labelling hbdd' hreg.maximal
  haveI : Nonempty (asymptotic D.g) := ⟨c 0⟩
  have hK : (0 : ℝ) < K := by exact_mod_cast hreg.pos
  set v : asymptotic D.g → ℝ := fun k ↦ (K : ℝ)⁻¹ * d k
  have hlim : Tendsto (cfreq c) atTop (𝓝 v) := tendsto_pi_nhds.2 fun k ↦ by
    have := hreg.tendsto_freq k.2
    rw [div_eq_inv_mul] at this
    exact tendsto_freq_congr (hcS k).2 (hcS k).1 this
  have hv : ∀ k, 0 < v k := fun k ↦ mul_pos (inv_pos.2 hK) (by exact_mod_cast hreg.d_pos k.2)
  rw [S_eq_iInter_cluster D hc (exists_length_bound (fun k ↦ hpos _ (Subtype.property k)) c)
      (by rw [limitVectors_eq_of_tendsto hlim]; rintro _ rfl; exact hv),
    limitVectors_eq_of_tendsto hlim, biInter_singleton, region_smul _ _ (inv_pos.2 hK), region,
    mem_ofPred_eq]
  simp only [Real.rpow_natCast]

/-- **Equation (3.1).** If the last member of a maximal subsequence in the `r`-th cycle sits at
position `j ∈ [c, K]`, its partial frequency there is `r c / ((r-1) K + j)`. Two consecutive
values differ by at most `(K - c)/(K + c) · c/K`. -/
theorem equation_3_1 {K c r j j' : ℝ} (hc : 0 < c) (hr : 2 ≤ r) (hj : c ≤ j) (hjK : j ≤ K)
    (hj' : c ≤ j') (hjK' : j' ≤ K) :
    |(r + 1) * c / (r * K + j') - r * c / ((r - 1) * K + j)| ≤ (K - c) / (K + c) * (c / K) := by
  have hK : 0 < K := by linarith
  -- each value lies between `c/K` and `c/K + (K-c)/(K+c) · c/K`
  have key : ∀ r j : ℝ, 2 ≤ r → c ≤ j → j ≤ K → c / K ≤ r * c / ((r - 1) * K + j) ∧
      r * c / ((r - 1) * K + j) ≤ c / K + (K - c) / (K + c) * (c / K) := by
    intro r j hr hj hjK
    have h1 : 0 < (r - 1) * K + j := by nlinarith
    constructor
    · rw [div_le_div_iff₀ hK h1]; nlinarith
    · have : c / K + (K - c) / (K + c) * (c / K) = 2 * c / (K + c) := by field_simp; ring
      rw [this, div_le_div_iff₀ h1 (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 (hj.trans hjK)),
        mul_nonneg hc.le (mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 (hj.trans hjK)))]
  have h1 := key r j hr hj hjK
  have h2 := key (r + 1) j' (by linarith) hj' hjK'
  rw [show r + 1 - 1 = r by ring] at h2
  rw [abs_le]; constructor <;> linarith

end ErgodicPSW
