/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import Mathlib

/-!
# Asymptotic extended graininesses and relative frequencies (Jackson–Davis, Section 2)

An extended graininess is a pair `(s, star) : ℝ × Bool`; `star = true` is the paper's asterisk.
Since `Bool` is discrete, a sequence of pairs converges to `(m, b)` iff its first components
converge to `m` and its asterisks are eventually `b`.

## Main definitions

* `asymptotic g` (**Definition 2.1**): the set `M_∞` of asymptotic extended graininesses.
* `Sub g m`: the subsequences converging to `m` (the paper's `Q_m`), as sets of indices.
* `freq Q n`, `upperFreq Q`, `relFreq g m` (**Definition 2.2**).
* `IsMaximalSub g m S`: `S` contains every subsequence converging to `m`, up to finitely many
  terms.

## Main statements

* `exists_upperFreq_eq_relFreq`: the supremum in Definition 2.2 is attained.
* `exists_isMaximalSub`: if `m` is an isolated point of `M_∞`, a maximal subsequence exists. The
  paper uses this for finite `M_∞`.
* `relFreq_eq_of_isMaximalSub`: the maximal subsequence realizes the relative frequency.
-/

open Set Filter Topology

namespace ErgodicPSW

/-- **Definition 2.1.** The set `M_∞` of asymptotic extended graininesses. -/
def asymptotic (g : ℕ → ℝ × Bool) : Set (ℝ × Bool) := {m | MapClusterPt m atTop g}

/-- `s` is within `ε` of `m` and carries the same asterisk. -/
def Near (ε : ℝ) (s m : ℝ × Bool) : Prop := |s.1 - m.1| < ε ∧ s.2 = m.2

theorem tendsto_iff_near {α : Type*} {F : Filter α} {g : α → ℝ × Bool} {m : ℝ × Bool} :
    Tendsto g F (𝓝 m) ↔ ∀ ε > 0, ∀ᶠ n in F, Near ε (g n) m := by
  rw [Prod.tendsto_iff, nhds_discrete Bool, tendsto_pure, Metric.tendsto_nhds]
  simp only [Real.dist_eq, Near, eventually_and]
  exact ⟨fun h ε hε ↦ ⟨h.1 ε hε, h.2⟩, fun h ↦ ⟨fun ε hε ↦ (h ε hε).1, (h 1 one_pos).2⟩⟩

theorem mem_asymptotic_iff {g : ℕ → ℝ × Bool} {m : ℝ × Bool} :
    m ∈ asymptotic g ↔ ∀ ε > 0, ∃ᶠ n in atTop, Near ε (g n) m := by
  change MapClusterPt m atTop g ↔ _
  rw [mapClusterPt_iff_frequently]
  constructor
  · intro h ε hε
    exact h _ ((tendsto_iff_near.1 (tendsto_id (x := 𝓝 m))) ε hε)
  · intro h U hU
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hU
    obtain ⟨ε, hε, hu⟩ := Metric.mem_nhds_iff.1 hu
    refine (h ε hε).mono fun n hn ↦ huv ⟨hu (by simpa [Real.dist_eq] using hn.1), ?_⟩
    rw [hn.2]; exact mem_of_mem_nhds hv

/-- **Definition 2.1**, in terms of subsequences. -/
theorem definition_2_1 (g : ℕ → ℝ × Bool) (m : ℝ × Bool) :
    m ∈ asymptotic g ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ (g (φ n)).1) atTop (𝓝 m.1) ∧
      ∀ᶠ n in atTop, (g (φ n)).2 = m.2 := by
  constructor
  · intro h
    obtain ⟨φ, hφ, h⟩ := MapClusterPt.tendsto_subseq h
    refine ⟨φ, hφ, (continuous_fst.tendsto m).comp h, ?_⟩
    have := (continuous_snd.tendsto m).comp h
    rw [nhds_discrete, tendsto_pure] at this
    exact this
  · rintro ⟨φ, hφ, h1, h2⟩
    have : Tendsto (g ∘ φ) atTop (𝓝 m) := by
      rw [← Prod.mk.eta (p := m), nhds_prod_eq]
      exact h1.prodMk (by rw [nhds_discrete, tendsto_pure]; exact h2)
    exact this.mapClusterPt.of_comp hφ.tendsto_atTop

/-- `Q_m`: the subsequences of `g` converging to `m`, given by their sets of indices. -/
def Sub (g : ℕ → ℝ × Bool) (m : ℝ × Bool) : Set (Set ℕ) :=
  {Q | Q.Infinite ∧ Tendsto g (atTop ⊓ 𝓟 Q) (𝓝 m)}

open Classical in
/-- The partial relative frequency `(1/n) ∑_{i<n} χ_Q(sᵢ)` (equations (2.5), (2.6)). -/
noncomputable def freq (Q : Set ℕ) (n : ℕ) : ℝ := ((Finset.range n).filter (· ∈ Q)).card / n

/-- `limsup (1/n) ∑_{i<n} χ_Q(sᵢ)`. -/
noncomputable def upperFreq (Q : Set ℕ) : ℝ := limsup (freq Q) atTop

/-- **Definition 2.2**: the relative frequency of `m` (equations (2.3), (2.4)). -/
noncomputable def relFreq (g : ℕ → ℝ × Bool) (m : ℝ × Bool) : ℝ := sSup (upperFreq '' Sub g m)

theorem freq_nonneg (Q : Set ℕ) (n : ℕ) : 0 ≤ freq Q n := by unfold freq; positivity

theorem freq_le_one (Q : Set ℕ) (n : ℕ) : freq Q n ≤ 1 := by
  classical
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range n).le

theorem isBoundedUnder_freq (Q : Set ℕ) : IsBoundedUnder (· ≤ ·) atTop (freq Q) :=
  isBoundedUnder_of ⟨1, freq_le_one Q⟩

theorem isCoboundedUnder_freq (Q : Set ℕ) : IsCoboundedUnder (· ≤ ·) atTop (freq Q) :=
  (isBoundedUnder_of ⟨0, freq_nonneg Q⟩ : IsBoundedUnder (· ≥ ·) atTop (freq Q)).isCoboundedUnder_le

theorem upperFreq_nonneg (Q : Set ℕ) : 0 ≤ upperFreq Q :=
  le_limsup_of_frequently_le (Frequently.of_forall (freq_nonneg Q)) (isBoundedUnder_freq Q)

theorem upperFreq_le_one (Q : Set ℕ) : upperFreq Q ≤ 1 :=
  limsup_le_of_le (isCoboundedUnder_freq Q) (Eventually.of_forall (freq_le_one Q))

/-- Removing finitely many terms does not increase the partial frequencies by more than `C/n`. -/
theorem freq_le_of_diff_finite {Q R : Set ℕ} (h : (Q \ R).Finite) (n : ℕ) :
    freq Q n ≤ freq R n + h.toFinset.card / n := by
  classical
  unfold freq
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
  norm_cast
  refine le_trans (Finset.card_le_card fun i hi ↦ ?_) (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_union, Finite.mem_toFinset, mem_diff] at hi ⊢
  tauto

theorem upperFreq_le_of_diff_finite {Q R : Set ℕ} (h : (Q \ R).Finite) :
    upperFreq Q ≤ upperFreq R := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine limsup_le_of_le (isCoboundedUnder_freq Q) ?_
  have h1 : ∀ᶠ n in atTop, freq R n < upperFreq R + ε / 2 :=
    eventually_lt_of_limsup_lt (by change upperFreq R < _; linarith) (isBoundedUnder_freq R)
  have h2 : ∀ᶠ n : ℕ in atTop, (h.toFinset.card : ℝ) / n < ε / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually_lt_const (by positivity)
  filter_upwards [h1, h2] with n h1 h2
  linarith [freq_le_of_diff_finite h n]

/-- If the partial frequencies converge, the limit is the upper frequency. -/
theorem upperFreq_eq_of_tendsto {Q : Set ℕ} {a : ℝ} (h : Tendsto (freq Q) atTop (𝓝 a)) :
    upperFreq Q = a := h.limsup_eq

theorem bddAbove_upperFreq (g : ℕ → ℝ × Bool) (m : ℝ × Bool) :
    BddAbove (upperFreq '' Sub g m) := ⟨1, by rintro _ ⟨Q, -, rfl⟩; exact upperFreq_le_one Q⟩

theorem upperFreq_le_relFreq {g : ℕ → ℝ × Bool} {m : ℝ × Bool} {Q : Set ℕ} (hQ : Q ∈ Sub g m) :
    upperFreq Q ≤ relFreq g m := le_csSup (bddAbove_upperFreq g m) ⟨Q, hQ, rfl⟩

/-- `S` is a maximal subsequence converging to `m`: it converges to `m`, and contains every other
such subsequence up to finitely many terms. -/
def IsMaximalSub (g : ℕ → ℝ × Bool) (m : ℝ × Bool) (S : Set ℕ) : Prop :=
  S ∈ Sub g m ∧ ∀ Q ∈ Sub g m, (Q \ S).Finite

/-- The maximal subsequence realizes the relative frequency. -/
theorem relFreq_eq_of_isMaximalSub {g : ℕ → ℝ × Bool} {m : ℝ × Bool} {S : Set ℕ}
    (hS : IsMaximalSub g m S) : relFreq g m = upperFreq S := by
  refine le_antisymm (csSup_le ⟨_, S, hS.1, rfl⟩ ?_) (upperFreq_le_relFreq hS.1)
  rintro _ ⟨Q, hQ, rfl⟩
  exact upperFreq_le_of_diff_finite (hS.2 Q hQ)

theorem mem_sub_iff {g : ℕ → ℝ × Bool} {m : ℝ × Bool} {Q : Set ℕ} : Q ∈ Sub g m ↔
    Q.Infinite ∧ ∀ ε > 0, ∃ N, ∀ n ≥ N, n ∈ Q → Near ε (g n) m := by
  refine and_congr_right fun _ ↦ ?_
  rw [tendsto_iff_near]
  simp only [eventually_inf_principal, eventually_atTop]

/-- **The set of members near `m`** is a maximal subsequence when `m` is isolated in `M_∞`. -/
theorem isMaximalSub_near {g : ℕ → ℝ × Bool} {m : ℝ × Bool} (hm : m ∈ asymptotic g) {ε : ℝ}
    (hε : 0 < ε) (hiso : ∀ m' ∈ asymptotic g, |m'.1 - m.1| ≤ ε → m'.2 = m.2 → m' = m) :
    IsMaximalSub g m {n | Near ε (g n) m} := by
  refine ⟨⟨Nat.frequently_atTop_iff_infinite.1 (mem_asymptotic_iff.1 hm ε hε), ?_⟩, fun Q hQ ↦ ?_⟩
  · have hK : IsCompact (Icc (m.1 - ε) (m.1 + ε) ×ˢ ({m.2} : Set Bool)) :=
      isCompact_Icc.prod isCompact_singleton
    refine hK.tendsto_nhds_of_unique_mapClusterPt ?_ fun m' h1 h2 ↦ ?_
    · refine mem_inf_of_right fun n hn ↦ ?_
      have := abs_lt.1 hn.1
      exact ⟨⟨by linarith, by linarith⟩, hn.2⟩
    · refine hiso m' (ClusterPt.mono h2 (map_mono inf_le_left)) ?_ h1.2
      exact abs_le.2 ⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩
  · obtain ⟨N, hN⟩ := (mem_sub_iff.1 hQ).2 ε hε
    refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
    by_contra h
    exact hn.2 (hN n (not_lt.1 h) hn.1)

/-- A member of a finite `M_∞` is isolated. -/
theorem exists_isolating {M : Set (ℝ × Bool)} (hfin : M.Finite) (m : ℝ × Bool) :
    ∃ ε > 0, ∀ m' ∈ M, |m'.1 - m.1| ≤ ε → m'.2 = m.2 → m' = m := by
  have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m' ∈ M, |m'.1 - m.1| ≤ ε → m'.2 = m.2 → m' = m := by
    rw [hfin.eventually_all]
    intro m' _
    by_cases h : m'.1 = m.1
    · exact Eventually.of_forall fun ε _ h2 ↦ Prod.ext h h2
    · filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 (sub_ne_zero.2 h))] with ε hε h2
      exact absurd h2 (not_le.2 hε.2)
  obtain ⟨ε, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

/-- If `M_∞` is finite, each of its members has a maximal subsequence. -/
theorem exists_isMaximalSub {g : ℕ → ℝ × Bool} (hfin : (asymptotic g).Finite) {m : ℝ × Bool}
    (hm : m ∈ asymptotic g) : ∃ S, IsMaximalSub g m S := by
  obtain ⟨ε, hε, h⟩ := exists_isolating hfin m
  exact ⟨_, isMaximalSub_near hm hε h⟩

/-- **The supremum in Definition 2.2 is attained**, for every sequence and every `m ∈ M_∞`. The
paper's argument takes the set-theoretic upper limit of near-optimal subsequences, which can be
empty; we splice longer and longer pieces of them instead. -/
theorem exists_upperFreq_eq_relFreq {g : ℕ → ℝ × Bool} {m : ℝ × Bool} (hm : m ∈ asymptotic g) :
    ∃ S ∈ Sub g m, upperFreq S = relFreq g m := by
  classical
  have hne : (Sub g m).Nonempty := by
    obtain ⟨φ, hφ, h⟩ := MapClusterPt.tendsto_subseq hm
    refine ⟨range φ, infinite_range_of_injective hφ.injective, ?_⟩
    rw [tendsto_iff_near]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_iff_near.1 h ε hε)
    rw [eventually_inf_principal, eventually_atTop]
    refine ⟨φ N, ?_⟩
    rintro _ hn ⟨k, rfl⟩
    exact hN k (hφ.le_iff_le.1 hn)
  set r := relFreq g m
  -- near-optimal subsequences
  have h1 : ∀ z : ℕ, ∃ Q ∈ Sub g m, r - 1 / (z + 1 : ℝ) < upperFreq Q := by
    intro z
    obtain ⟨_, ⟨Q, hQ, rfl⟩, h⟩ := exists_lt_of_lt_csSup (hne.image upperFreq)
      (show r - 1 / (z + 1 : ℝ) < sSup (upperFreq '' Sub g m) by
        change _ < r; have : (0 : ℝ) < 1 / (z + 1) := by positivity
        linarith)
    exact ⟨Q, hQ, h⟩
  choose Q hQ hr using h1
  -- from `A z` on, `Q z` is `1/(z+1)`-close to `m`
  have h2 : ∀ z : ℕ, ∃ A, ∀ n ≥ A, n ∈ Q z → Near (1 / (z + 1 : ℝ)) (g n) m :=
    fun z ↦ (mem_sub_iff.1 (hQ z)).2 _ (by positivity)
  choose A hA using h2
  -- after any `L` there is a time at which `Q z` has almost its upper frequency, not counting
  -- the terms before `L`
  have h3 : ∀ z L : ℕ, ∃ n > L, r - 2 / (z + 1 : ℝ) < freq (Q z \ {i | i < L}) n := by
    intro z L
    have hfin : (Q z \ (Q z \ {i | i < L})).Finite :=
      (Set.finite_lt_nat L).subset fun i hi ↦ by
        by_contra h; exact hi.2 ⟨hi.1, h⟩
    have h4 := (hr z).trans_le (upperFreq_le_of_diff_finite hfin)
    have h5 := frequently_lt_of_lt_limsup (isCoboundedUnder_freq _) h4
    obtain ⟨n, h6, h7⟩ := (h5.and_eventually (eventually_gt_atTop L)).exists
    refine ⟨n, h7, lt_trans ?_ h6⟩
    have : (0 : ℝ) < 1 / (z + 1) := by positivity
    have h8 : 2 / (z + 1 : ℝ) = 1 / (z + 1) + 1 / (z + 1) := by ring
    linarith
  choose F hF1 hF2 using h3
  -- breakpoints: `B z` starts the piece of `Q z`
  let B : ℕ → ℕ := fun z ↦ Nat.rec (A 0) (fun z b ↦ max (F z b) (A (z + 1))) z
  have hBs : ∀ z, B (z + 1) = max (F z (B z)) (A (z + 1)) := fun z ↦ rfl
  have hBA : ∀ z, A z ≤ B z := by
    rintro (_ | z)
    · exact le_rfl
    · rw [hBs]; exact le_max_right _ _
  have hBF : ∀ z, F z (B z) ≤ B (z + 1) := fun z ↦ by rw [hBs]; exact le_max_left _ _
  have hBmono : StrictMono B := strictMono_nat_of_lt_succ fun z ↦ (hF1 z (B z)).trans_le (hBF z)
  let S : Set ℕ := {n | ∃ z, B z ≤ n ∧ n < B (z + 1) ∧ n ∈ Q z}
  have hconv : ∀ ε > 0, ∃ N, ∀ n ≥ N, n ∈ S → Near ε (g n) m := by
    intro ε hε
    obtain ⟨z₀, hz₀⟩ := exists_nat_one_div_lt hε
    refine ⟨B z₀, fun n hn ⟨z, h5, h6, h7⟩ ↦ (hA z n ((hBA z).trans h5) h7).imp_left fun h8 ↦
      h8.trans ?_⟩
    have : z₀ ≤ z := by
      by_contra h
      exact absurd (hBmono.monotone (show z + 1 ≤ z₀ by omega)) (by omega)
    refine lt_of_le_of_lt ?_ hz₀
    gcongr
  -- the frequency of `S` at time `F z (B z)`
  have hfreq : ∀ z : ℕ, r - 2 / (z + 1 : ℝ) < freq S (F z (B z)) := by
    intro z
    refine (hF2 z (B z)).trans_le ?_
    unfold freq
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    norm_cast
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range, mem_diff, mem_ofPred_eq, not_lt] at hi ⊢
    exact ⟨hi.1, z, hi.2.2, hi.1.trans_le (hBF z), hi.2.1⟩
  have hub : r ≤ upperFreq S := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h8 : r - ε ≤ upperFreq S := by
      refine le_limsup_of_frequently_le ?_ (isBoundedUnder_freq S)
      rw [frequently_atTop]
      intro N
      obtain ⟨z₀, hz₀⟩ := exists_nat_one_div_lt (half_pos hε)
      have hz : (1 : ℝ) / ((max z₀ N : ℕ) + 1) < ε / 2 := by
        refine lt_of_le_of_lt ?_ hz₀
        gcongr; exact le_max_left _ _
      refine ⟨F (max z₀ N) (B (max z₀ N)), ?_, ?_⟩
      · exact (le_max_right z₀ N).trans ((hBmono.id_le _).trans (hF1 _ _).le)
      · have := hfreq (max z₀ N)
        have h9 : 2 / (((max z₀ N : ℕ) : ℝ) + 1) = 2 * (1 / (((max z₀ N : ℕ) : ℝ) + 1)) := by ring
        linarith
    linarith
  -- `S` might be finite if `r = 0`; in that case any subsequence works
  by_cases hSinf : S.Infinite
  · have hS : S ∈ Sub g m := mem_sub_iff.2 ⟨hSinf, hconv⟩
    exact ⟨S, hS, le_antisymm (upperFreq_le_relFreq hS) hub⟩
  · obtain ⟨R, hR⟩ := hne
    have h0 : upperFreq S ≤ upperFreq R :=
      upperFreq_le_of_diff_finite ((not_infinite.1 hSinf).subset diff_subset)
    exact ⟨R, hR, le_antisymm (upperFreq_le_relFreq hR) (hub.trans h0)⟩

/-- When `m` is isolated from the other values of the sequence, for example when the sequence takes
finitely many values, `p_m` is the upper density of `{i | sᵢ = m}`: the formula of
Davis–Gravagne–Marks–Jackson for purely discrete time scales. -/
theorem relFreq_eq_of_isolated {g : ℕ → ℝ × Bool} {m : ℝ × Bool} (hm : ∃ᶠ n in atTop, g n = m)
    {ε : ℝ} (hε : 0 < ε) (hiso : ∀ n, Near ε (g n) m → g n = m) :
    relFreq g m = upperFreq {n | g n = m} := by
  refine relFreq_eq_of_isMaximalSub ⟨mem_sub_iff.2 ⟨Nat.frequently_atTop_iff_infinite.1 hm, ?_⟩, ?_⟩
  · exact fun δ hδ ↦ ⟨0, fun n _ hn ↦ by rw [show g n = m from hn]; exact ⟨by simpa using hδ, rfl⟩⟩
  · intro Q hQ
    obtain ⟨N, hN⟩ := (mem_sub_iff.1 hQ).2 ε hε
    refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
    by_contra h
    exact hn.2 (hiso n (hN n (not_lt.1 h) hn.1))

end ErgodicPSW
