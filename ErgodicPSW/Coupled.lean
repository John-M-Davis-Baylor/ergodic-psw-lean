/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Algorithm
import ErgodicPSW.Runs

/-!
# Vectors of coupled relative frequencies

The vector `P(m)` of Definition 2.4 is a limit of the vectors of partial frequencies at members of
`S_m`, along a subsequence on which the partial frequency of `m` tends to its relative frequency.

## Main statements

* `exists_coupled`: such a vector exists.
* `coupled_mem_limitVectors`: it is a limiting vector.
* `S_eq_iInter_convex`: **Theorem 3.1, Step 5.** If every limiting vector is a weighted average of
  some limiting vectors `v ∈ V`, then `S(T)` is the intersection of the regions for `v ∈ V`.
-/

open Set Filter Topology

namespace ErgodicPSW

open TimeScale PSW

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The numbers `n` for which the `n`-th term (counted from `1`) has the label `k`. -/
def memberTimes (c : ℕ → ι) (k : ι) : Set ℕ := {n | ∃ i, n = i + 1 ∧ c i = k}

/-- **Definition 2.4.** `v` is a vector of coupled relative frequencies with respect to the label
`k`: a limit of the partial frequencies at members with label `k`, whose `k`-th component is the
relative frequency. -/
def IsCoupled (g : ℕ → ℝ × Bool) (m : ι → ℝ × Bool) (c : ℕ → ι) (k : ι) (v : ι → ℝ) : Prop :=
  MapClusterPt v (atTop ⊓ 𝓟 (memberTimes c k)) (cfreq c) ∧ v k = relFreq g (m k)

omit [Fintype ι] [DecidableEq ι] in
theorem coupled_mem_limitVectors {g : ℕ → ℝ × Bool} {m : ι → ℝ × Bool} {c : ℕ → ι} {k : ι}
    {v : ι → ℝ} (h : IsCoupled g m c k v) : v ∈ limitVectors c :=
  h.1.mono (map_mono inf_le_left)

omit [Fintype ι] in
theorem cnt_mono (c : ℕ → ι) (k : ι) : Monotone fun n ↦ cnt c n k := monotone_nat_of_le_succ fun n ↦ by
  simp only [cnt_succ]; omega

omit [Fintype ι] in
/-- The partial frequency of `k` is largest at members with label `k`. -/
theorem exists_member_ge {c : ℕ → ι} {k : ι} (hk : ∃ᶠ n in atTop, c n = k) (N : ℕ) :
    ∀ᶠ n in atTop, ∃ i ≥ N, i ∈ memberTimes c k ∧ cfreq c n k ≤ cfreq c i k := by
  obtain ⟨a, ha, hak⟩ := (frequently_atTop.1 hk) N
  filter_upwards [eventually_gt_atTop a] with n hn
  -- the last member among the first `n` terms
  have hex : ∃ b, b < n ∧ c b = k := ⟨a, hn, hak⟩
  classical
  set b := Nat.findGreatest (fun b ↦ b < n ∧ c b = k) n
  have hb : b < n ∧ c b = k := Nat.findGreatest_spec (P := fun b ↦ b < n ∧ c b = k) hn.le ⟨hn, hak⟩
  have hab : a ≤ b := Nat.le_findGreatest hn.le ⟨hn, hak⟩
  refine ⟨b + 1, by omega, ⟨b, rfl, hb.2⟩, ?_⟩
  have h1 : ∀ j, b + 1 + j ≤ n → cnt c (b + 1 + j) k = cnt c (b + 1) k := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [← add_assoc, cnt_succ, ih (by omega), ite_eq_right, add_zero]
      intro h2
      have := Nat.le_findGreatest (P := fun b ↦ b < n ∧ c b = k) (n := n) (m := b + 1 + j)
        (by omega) ⟨by omega, h2⟩
      omega
  have h2 := h1 (n - (b + 1)) (by omega)
  rw [show b + 1 + (n - (b + 1)) = n by omega] at h2
  rw [cfreq_eq, cfreq_eq, h2]
  have h3 : ((b + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hb.1
  gcongr

/-- **Definition 2.4.** Vectors of coupled relative frequencies exist. -/
theorem exists_coupled {g : ℕ → ℝ × Bool} {m : ι → ℝ × Bool} {c : ℕ → ι} (h : Labelling g m c)
    (hm : Function.Injective m) {k : ι} (hk : ∃ᶠ n in atTop, c n = k) :
    ∃ v, IsCoupled g m c k v := by
  have hrel : relFreq g (m k) = upperFreq {i | c i = k} :=
    relFreq_eq_of_isMaximalSub (isMaximalSub_label h hm hk)
  set u := upperFreq {i | c i = k}
  have h1 : ∀ j : ℕ, ∃ n ≥ j, n ∈ memberTimes c k ∧ |cfreq c n k - u| < 1 / (j + 1 : ℝ) := by
    intro j
    have hε : (0 : ℝ) < 1 / (j + 1) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt
      (show upperFreq {i | c i = k} < u + 1 / (j + 1 : ℝ) by linarith) (isBoundedUnder_freq _))
    obtain ⟨n, h2, i, hi, hik, h3⟩ := ((frequently_lt_of_lt_limsup (isCoboundedUnder_freq _)
      (show u - 1 / (j + 1 : ℝ) < upperFreq {i | c i = k} by linarith)).and_eventually
        (exists_member_ge hk (max j N))).exists
    refine ⟨i, (le_max_left _ _).trans hi, hik, ?_⟩
    have h4 := hN i ((le_max_right _ _).trans hi)
    change u - 1 / (j + 1 : ℝ) < cfreq c n k at h2
    change cfreq c i k < _ at h4
    rw [abs_lt]; constructor <;> linarith
  choose φ hφ hφk hφu using h1
  obtain ⟨v, -, ψ, hψ, h2⟩ := isCompact_Icc.tendsto_subseq fun j ↦ cfreq_mem_cube c (φ j)
  have h3 : Tendsto φ atTop (atTop ⊓ 𝓟 (memberTimes c k)) :=
    tendsto_inf.2 ⟨tendsto_atTop_mono hφ tendsto_id, tendsto_principal.2 (Eventually.of_forall hφk)⟩
  refine ⟨v, h2.mapClusterPt.of_comp (h3.comp hψ.tendsto_atTop), ?_⟩
  rw [hrel]
  have h4 : Tendsto (fun j ↦ cfreq c (φ j) k) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ (hφu j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_nhds_unique (((continuous_apply k).tendsto v).comp h2) (h4.comp hψ.tendsto_atTop)

/-- **Theorem 3.1, Step 5.** If every limiting vector is a weighted average of the limiting vectors
in `V`, then `S(T)` is the intersection of the regions of (2.7) for the vectors in `V`. -/
theorem S_eq_iInter_convex {T : TimeScale} (D : Decomposition T) {m : ι → ℝ × Bool} {c : ℕ → ι}
    (h : Labelling D.g m c) (hm : ∀ k, 0 < (m k).1) (hpos : ∀ v ∈ limitVectors c, ∀ k, 0 < v k)
    {V : Set (ι → ℝ)} (hV : V ⊆ limitVectors c) (hconv : limitVectors c ⊆ convexHull ℝ V) :
    S T = ⋂ v ∈ V, region m v := by
  have : Nonempty ι := ⟨c 0⟩
  rw [S_eq_iInter_cluster D h (exists_length_bound hm c) hpos]
  refine Subset.antisymm (biInter_subset_biInter_left hV) fun l hl ↦ ?_
  simp only [mem_iInter] at hl ⊢
  intro v hv
  by_cases hreg : AsympRegressive m l
  · rw [mem_region_iff hreg]
    have hc : Convex ℝ {w : ι → ℝ | pair (fun k ↦ weight l (m k)) w < 0} := by
      refine convex_halfSpace_lt (IsLinearMap.mk (fun x y ↦ ?_) fun a x ↦ ?_) 0
      · simp [pair, add_mul, Finset.sum_add_distrib]
      · simp [pair, mul_assoc, Finset.mul_sum]
    exact convexHull_min (fun w hw ↦ (mem_region_iff hreg w).1 (hl w hw)) hc (hconv hv)
  · unfold AsympRegressive at hreg
    push Not at hreg
    obtain ⟨k, hk, hz⟩ := hreg
    exact mem_region_of_zero hk hz (hpos v hv k).ne'

end ErgodicPSW
