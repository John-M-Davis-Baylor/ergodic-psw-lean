/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Patterns

/-!
# Theorem 2.2 needs bounded graininess

The purely discrete time scale with graininesses `1, 1, 1, 2, 1, 3, 1, 4, …` is regular: the only
asymptotic graininess is `1`, once in every cycle of two terms. Inequality (2.7) reads
`|1 + λ| < 1` and holds at `λ = -1/2`. But the gaps `1, 2, 3, …` grow so fast that the averages in
(C1) tend to `0`, so `λ = -1/2` is not in the region of exponential stability.

## Main statement

* `unbounded_regular`
-/

open Set Filter Topology

namespace ErgodicPSW

open TimeScale PSW

/-- The graininesses `1, 1, 1, 2, 1, 3, …`. -/
def growing : GrainSeq where
  s n := if n % 2 = 0 then 1 else ((n / 2 : ℕ) : ℝ) + 1
  star _ := false
  pos n := by split_ifs <;> positivity
  tendsto := tendsto_sum_of_le one_pos fun n ↦ by
    split_ifs
    · exact le_rfl
    · have : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by positivity
      linarith
  maximal := by simp

theorem growing_sum (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), growing.s i = k + k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have e1 : (2 * k) % 2 = 0 := by omega
    have e2 : ¬ (2 * k + 1) % 2 = 0 := by omega
    have e3 : (2 * k + 1) / 2 = k := by omega
    simp only [growing]
    rw [if_pos e1, if_neg e2, e3]
    push_cast; ring

theorem growing_near {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : n % 2 = 0) :
    Near ε (growing.D.g n) (1, false) := by
  rw [GrainSeq.D_g]; exact ⟨by simpa [growing, hn] using hε, rfl⟩

theorem growing_tail {ε : ℝ} {m : ℝ × Bool} : ∃ N, ∀ n ≥ N, Near ε (growing.D.g n) m → n % 2 = 0 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (m.1 + ε)
  refine ⟨2 * K, fun n hn h ↦ ?_⟩
  by_contra h2
  have h1 := (abs_lt.1 h.1).2
  rw [GrainSeq.D_g] at h1
  simp only [growing, h2, if_false] at h1
  have h3 : (K : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (show K ≤ n / 2 by omega)
  linarith

theorem growing_asymptotic : asymptotic growing.D.g = {(1, false)} := by
  ext m
  rw [mem_singleton_iff]
  constructor
  · intro hm
    by_contra hne
    obtain ⟨ε, hε, hiso⟩ := exists_isolating (Set.finite_singleton ((1 : ℝ), false)) m
    obtain ⟨N, hN⟩ := growing_tail (ε := ε) (m := m)
    obtain ⟨n, h1, h2⟩ := ((mem_asymptotic_iff.1 hm ε hε).and_eventually
      (eventually_ge_atTop N)).exists
    have h3 := hN n h2 h1
    have h4 : growing.D.g n = (1, false) := by rw [GrainSeq.D_g]; simp [growing, h3]
    rw [h4] at h1
    exact hne (hiso _ rfl h1.1.le h1.2).symm
  · rintro rfl
    exact mem_asymptotic_iff.2 fun ε hε ↦ frequently_atTop.2 fun N ↦
      ⟨2 * N, by omega, growing_near hε (by omega)⟩

/-- **Theorem 2.2 fails without bounded graininess.** The time scale `growing` is regular with
cycle length `2`, `M_∞ = {1}` and weight `1`; `λ = -1/2` satisfies (2.7), but it is not in the
region of exponential stability. -/
theorem unbounded_regular :
    asymptotic growing.D.g = {(1, false)} ∧
    RegularData growing.D.g 2 (fun _ ↦ {n | n % 2 = 0}) (fun _ ↦ 1) ∧
    ‖1 + ((1 : ℝ) : ℂ) * (-(1 / 2) : ℂ)‖ ^ 1 < 1 ∧
    (-(1 / 2) : ℂ) ∉ S growing.T := by
  refine ⟨growing_asymptotic, ⟨two_pos, fun m hm ↦ ?_, fun m hm n ↦ ?_⟩, ?_, fun h ↦ ?_⟩
  · rw [growing_asymptotic, mem_singleton_iff] at hm
    subst hm
    refine ⟨mem_sub_iff.2 ⟨Nat.frequently_atTop_iff_infinite.1 (frequently_atTop.2 fun N ↦
      ⟨2 * N, by omega, show 2 * N % 2 = 0 by omega⟩), fun ε hε ↦
        ⟨0, fun n _ hn ↦ growing_near hε hn⟩⟩, fun Q hQ ↦ ?_⟩
    obtain ⟨N, hN⟩ := (mem_sub_iff.1 hQ).2 1 one_pos
    obtain ⟨N', hN'⟩ := growing_tail (ε := 1) (m := (1, false))
    refine (Set.finite_lt_nat (max N N')).subset fun n hn ↦ ?_
    by_contra hge
    have h1 := max_le_iff.1 (not_lt.1 (show ¬ n < max N N' from hge))
    exact hn.2 (hN' n h1.2 (hN n h1.1 hn.1))
  · let c : ℕ → Bool := fun n ↦ decide (n % 2 = 0)
    have h1 : ∀ i, c (i + 2) = c i := fun i ↦ by simp [c]
    have h2 := cycleCount_of_periodic h1 true n
    have h3 : cnt c 2 true = 1 := by decide
    simpa [c, h3] using h2
  · rw [show (1 : ℂ) + ((1 : ℝ) : ℂ) * (-(1 / 2) : ℂ) = 1 / 2 by push_cast; ring]
    norm_num
  · rw [growing.D.mem_S_iff] at h
    rcases h with h | ⟨α, hα, h⟩
    · -- `1 - s/2 = 0` only for `s = 2`
      obtain ⟨n, ⟨-, hn⟩, h3⟩ := (h.and_eventually (eventually_gt_atTop 3)).exists
      rw [GrainSeq.D_s] at hn
      have h4 : (growing.s n : ℂ) = 2 := by linear_combination -2 * hn
      have h5 : growing.s n = 2 := by exact_mod_cast h4
      simp only [growing] at h5
      split_ifs at h5 with h6
      · norm_num at h5
      · have h7 : ((n / 2 : ℕ) : ℝ) = 1 := by linarith
        have h8 : n / 2 = 1 := by exact_mod_cast h7
        omega
    · have hw : ∀ i, -1 ≤ weight (-(1 / 2) : ℂ) (growing.D.g i) := by
        intro i
        obtain ⟨j, hj⟩ : ∃ j : ℕ, growing.s i = j + 1 := by
          simp only [growing]; split_ifs
          · exact ⟨0, by simp⟩
          · exact ⟨_, rfl⟩
        have h1 : ‖(1 : ℂ) + ((growing.s i : ℝ) : ℂ) * (-(1 / 2) : ℂ)‖ = |1 - (j : ℝ)| / 2 := by
          rw [hj, show (1 : ℂ) + (((j : ℝ) + 1 : ℝ) : ℂ) * (-(1 / 2) : ℂ) =
            (((1 - (j : ℝ)) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
            abs_div, abs_two]
        have h0 : growing.star i = false := rfl
        rw [GrainSeq.D_g, h0, weight_false, h1]
        have hlog : -1 ≤ Real.log (1 / 2) := by
          rw [one_div, Real.log_inv]
          linarith [Real.log_two_lt_d9]
        rcases eq_or_ne j 1 with rfl | hj1
        · simp
        · refine hlog.trans (Real.log_le_log (by norm_num) ?_)
          have h2 : (1 : ℝ) ≤ |1 - (j : ℝ)| := by
            have : (1 : ℤ) ≤ |1 - (j : ℤ)| := Int.one_le_abs (by omega)
            exact_mod_cast this
          linarith
      obtain ⟨N, hN⟩ := eventually_atTop.1 h
      obtain ⟨K, hK⟩ := exists_nat_gt (4 / α)
      set k := max N (K + 1)
      have hk1 := hN (2 * k) (by have := le_max_left N (K + 1); omega)
      have hk2 : 4 / α < k := hK.trans (by
        exact_mod_cast (Nat.lt_succ_self K).trans_le (le_max_right N (K + 1)))
      have h2 : -(2 * k : ℝ) ≤ ∑ i ∈ Finset.range (2 * k), weight (-(1 / 2) : ℂ) (growing.D.g i) := by
        have := Finset.card_nsmul_le_sum (Finset.range (2 * k)) _ (-1 : ℝ) fun i _ ↦ hw i
        simpa using this
      rw [← growing.D.sum_s] at hk1
      simp only [GrainSeq.D_s] at hk1
      rw [growing_sum] at hk1
      rw [div_lt_iff₀ hα] at hk2
      have hk0 : (0 : ℝ) < k := by
        have : 0 < k := (Nat.succ_pos K).trans_le (le_max_right N (K + 1))
        exact_mod_cast this
      nlinarith [mul_pos hα hk0, mul_pos hk0 hk0]

end ErgodicPSW
