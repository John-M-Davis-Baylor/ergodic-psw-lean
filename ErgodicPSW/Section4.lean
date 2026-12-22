/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Components
import ErgodicPSW.Regular

/-!
# Theorem 4.3 for the region of exponential stability

`ErgodicPSW.Components` studies the sublevel sets of the Morse function. Here we identify them
with the regions of inequality (2.7) and draw the conclusions for `S(T)`.

## Main statements

* `region_eq_sublevel`: `region m v` is `{f < 1}` for `A = 2 ∑ v* m*`.
* `theorem_4_3_regular`: for regular `T`, every component of `S(T)` is simply connected and there
  are at most `n` of them, `n - 1` being the number of scattered asymptotic graininesses.
* `theorem_4_3_blocks`: for irregular `T` with `p` limiting vectors at the block ends, at most
  `1 + p (n - 1)` components, all simply connected.
* `theorem_4_3_sq`: at most `N²` components, if `p` is at most the number `N` of asymptotic
  graininesses.
* `card_components_region`, `regular_eq_region`: for regular `T` the number of components is one
  more than the number of saddles with critical value at least `1`.
-/

open Set Filter Topology

namespace ErgodicPSW

open TimeScale PSW

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The labels of the scattered graininesses. -/
abbrev Scattered (m : ι → ℝ × Bool) : Type _ := {k // (m k).2 = false}

/-- The coefficient `A = 2 ∑ c* m*` of Section 4. -/
def intervalRate (m : ι → ℝ × Bool) (v : ι → ℝ) : ℝ :=
  2 * ∑ k with (m k).2 = true, v k * (m k).1

/-- The region of (2.7) is a sublevel set of the Morse function. -/
theorem mem_region_iff_profile (m : ι → ℝ × Bool) (v : ι → ℝ) (l : ℂ) :
    l ∈ region m v ↔ profile (fun k : Scattered m ↦ (m k).1) (intervalRate m v)
      (fun k ↦ v k) l.re l.im < 1 := by
  set X := Real.exp ((∑ k with (m k).2 = true, v k * (m k).1) * l.re) *
    ∏ k with (m k).2 = false, ‖1 + ((m k).1 : ℂ) * l‖ ^ v k
  have hX : 0 ≤ X := mul_nonneg (Real.exp_pos _).le
    (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have h : profile (fun k : Scattered m ↦ (m k).1) (intervalRate m v) (fun k ↦ v k) l.re l.im =
      X ^ 2 := by
    unfold profile intervalRate
    rw [mul_pow, ← Real.exp_nat_mul, ← Finset.prod_pow]
    congr 1
    · congr 1; push_cast; ring
    · rw [Finset.prod_subtype (p := fun k ↦ (m k).2 = false) _ (by simp)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have h1 : (1 + (m k).1 * l.re) ^ 2 + ((m k).1 * l.im) ^ 2 =
          ‖1 + ((m k).1 : ℂ) * l‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      rw [h1, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        ← Real.rpow_mul (norm_nonneg _), mul_comm ((2 : ℕ) : ℝ)]
  rw [h, sq_lt_one_iff₀ hX]; rfl

theorem iInter_region_eq_sublevel {R : Type*} (m : ι → ℝ × Bool) (P : R → ι → ℝ) :
    ⋂ r, region m (P r) = sublevel (fun k : Scattered m ↦ (m k).1)
      (fun r ↦ intervalRate m (P r)) fun r k ↦ P r k := by
  ext l
  simp only [mem_iInter, mem_region_iff_profile]; rfl

/-- **Theorem 4.3 for intersections of regions (2.7).** -/
theorem components_iInter_region {R : Type*} [Fintype R] {m : ι → ℝ × Bool} {P : R → ι → ℝ}
    (hm : ∀ k, 0 < (m k).1) (hP : ∀ r k, 0 < P r k) [Nonempty ι] :
    Finite (ConnectedComponents (⋂ r, region m (P r) : Set ℂ)) ∧
    Nat.card (ConnectedComponents (⋂ r, region m (P r) : Set ℂ)) ≤
      1 + Fintype.card R * Fintype.card (Scattered m) ∧
    ∀ l ∈ ⋂ r, region m (P r),
      SimplyConnectedSpace (connectedComponentIn (⋂ r, region m (P r)) l) := by
  rw [iInter_region_eq_sublevel]
  have hm' : ∀ k : Scattered m, 0 < (m k).1 := fun k ↦ hm k
  have hd : ∀ r (k : Scattered m), 0 < P r k := fun r k ↦ hP r k
  have hA0 : ∀ r, 0 ≤ intervalRate m (P r) := fun r ↦ mul_nonneg two_pos.le
    (Finset.sum_nonneg fun k _ ↦ (mul_pos (hP r k) (hm k)).le)
  have hA : ∀ r, 0 < intervalRate m (P r) ∨ Nonempty (Scattered m) := by
    intro r
    by_cases h : Nonempty (Scattered m)
    · exact Or.inr h
    · refine Or.inl (mul_pos two_pos (Finset.sum_pos (fun k _ ↦ mul_pos (hP r k) (hm k)) ?_))
      obtain ⟨k⟩ := ‹Nonempty ι›
      refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, ?_⟩⟩
      by_contra hk
      exact h ⟨⟨k, by simpa using hk⟩⟩
  have hfin : (allSaddles (fun k : Scattered m ↦ (m k).1) (fun r ↦ intervalRate m (P r))
      fun r k ↦ P r k).Finite :=
    Set.finite_iUnion fun r ↦ (highSaddles_finite_card hm' (hd r) (hA0 r) (hA r)).1
  obtain ⟨h1, h2⟩ := card_components_iInter_le hm' hd hA0 hA
  exact ⟨h1, h2, fun l hl ↦ simplyConnected_component hd hfin hl⟩

/-- **Theorem 4.3, irregular case.** With `p` limiting vectors at the block ends, `S(T)` has at
most `1 + p (n - 1)` components, and each is simply connected. -/
theorem theorem_4_3_blocks {T : TimeScale} (D : Decomposition T) {m : ι → ℝ × Bool} {c : ℕ → ι}
    (h : Labelling D.g m c) (hm : ∀ k, 0 < (m k).1) {p : ℕ} (hp : 0 < p) {P : Fin p → ι → ℝ}
    (B : Blocks c p P) (hP : ∀ r k, 0 < P r k) :
    Nat.card (ConnectedComponents (S T)) ≤ 1 + p * Fintype.card (Scattered m) ∧
      ∀ l ∈ S T, SimplyConnectedSpace (connectedComponentIn (S T) l) := by
  haveI : Nonempty ι := ⟨c 0⟩
  rw [S_eq_iInter_blocks D h (exists_length_bound hm c) hp B hP]
  have := components_iInter_region hm hP
  rw [Fintype.card_fin] at this
  exact this.2

/-- **Theorem 4.3, regular case.** For regular `T` as in Theorem 2.2, `S(T)` has at most `n`
components, where `n - 1` is the number of scattered asymptotic graininesses, and each component
is simply connected. -/
theorem theorem_4_3_regular {T : TimeScale} (D : Decomposition T) {K : ℕ}
    {Sm : ℝ × Bool → Set ℕ} {d : ℝ × Bool → ℕ} (hreg : RegularData D.g K Sm d)
    (hbdd : ∃ C, ∀ n, D.s n ≤ C) [Fintype (asymptotic D.g)]
    (hpos : ∀ m ∈ asymptotic D.g, 0 < m.1) :
    Nat.card (ConnectedComponents (S T)) ≤ 1 + {m ∈ asymptotic D.g | m.2 = false}.ncard ∧
      ∀ l ∈ S T, SimplyConnectedSpace (connectedComponentIn (S T) l) := by
  classical
  have hbdd' : ∃ C, ∀ n, |(D.g n).1| ≤ C := by
    obtain ⟨C, hC⟩ := hbdd
    exact ⟨C, fun n ↦ (abs_of_pos (D.s_pos n)).le.trans (hC n)⟩
  obtain ⟨c, -, -⟩ := exists_labelling hbdd' hreg.maximal
  haveI : Nonempty (asymptotic D.g) := ⟨c 0⟩
  have hS : S T = ⋂ _ : Unit, region (Subtype.val : asymptotic D.g → ℝ × Bool)
      (fun k ↦ (d k : ℝ)) := by
    ext l
    rw [iInter_const, theorem_2_2 D hreg hbdd hpos l, region, mem_ofPred_eq]
    simp only [Real.rpow_natCast]
  rw [hS]
  have h := components_iInter_region (R := Unit) (m := (Subtype.val : asymptotic D.g → ℝ × Bool))
    (P := fun _ k ↦ (d k : ℝ)) (fun k ↦ hpos _ k.2) fun _ k ↦ by exact_mod_cast hreg.d_pos k.2
  refine ⟨h.2.1.trans (le_of_eq ?_), h.2.2⟩
  rw [Fintype.card_unit, one_mul, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  congr 1
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ asymptotic D.g)
    fun m : ℝ × Bool ↦ m.2 = false)

/-- **Theorem 4.3, the bound `N²`.** If `S(T)` is the intersection of the regions of at most `N`
limiting vectors, where `N` is the number of asymptotic graininesses, then `S(T)` has at most `N²`
components. The case without interval lengths needs the sharper count of the saddles. -/
theorem theorem_4_3_sq {T : TimeScale} (D : Decomposition T) {m : ι → ℝ × Bool} {c : ℕ → ι}
    (h : Labelling D.g m c) (hm : ∀ k, 0 < (m k).1) {p : ℕ} (hp : 0 < p) {P : Fin p → ι → ℝ}
    (B : Blocks c p P) (hP : ∀ r k, 0 < P r k) (hpN : p ≤ Fintype.card ι) :
    Nat.card (ConnectedComponents (S T)) ≤ Fintype.card ι ^ 2 := by
  have : Nonempty ι := ⟨c 0⟩
  have hN : 0 < Fintype.card ι := Fintype.card_pos
  have hs : Fintype.card (Scattered m) ≤ Fintype.card ι := Fintype.card_subtype_le _
  suffices h1 : Nat.card (ConnectedComponents (S T)) ≤ 1 + p * (Fintype.card ι - 1) by
    refine h1.trans ?_
    clear h1 hs
    generalize Fintype.card ι = N at *
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    nlinarith
  by_cases hstar : ∃ k, (m k).2 = true
  · obtain ⟨k, hk⟩ := hstar
    have h2 : Fintype.card (Scattered m) < Fintype.card ι :=
      Fintype.card_subtype_lt (x := k) (by simp [hk])
    refine (theorem_4_3_blocks D h hm hp B hP).1.trans ?_
    gcongr; omega
  · have h2 : ∀ k, (m k).2 = false := by simpa using hstar
    have : Nonempty (Scattered m) := ⟨⟨c 0, h2 _⟩⟩
    rw [S_eq_iInter_blocks D h (exists_length_bound hm c) hp B hP, iInter_region_eq_sublevel]
    refine (card_components_iInter_discrete (fun k : Scattered m ↦ hm k)
      (fun r (k : Scattered m) ↦ hP r k) fun r ↦ ?_).trans ?_
    · simp [intervalRate, h2]
    · rw [Fintype.card_fin]; gcongr

/-- **Theorem 4.3, exact count for one region (2.7).** The number of components is one more than
the number of saddles of the Morse function with critical value at least `1`. -/
theorem card_components_region {m : ι → ℝ × Bool} {v : ι → ℝ} (hm : ∀ k, 0 < (m k).1)
    (hv : ∀ k, 0 < v k) [hne : Nonempty (Scattered m)] :
    Nat.card (ConnectedComponents (region m v)) =
      (highSaddles (fun k : Scattered m ↦ (m k).1) (intervalRate m v) fun k ↦ v k).ncard + 1 := by
  have hA : 0 ≤ intervalRate m v :=
    mul_nonneg two_pos.le (Finset.sum_nonneg fun k _ ↦ (mul_pos (hv k) (hm k)).le)
  have h := iInter_region_eq_sublevel (R := Unit) m fun _ ↦ v
  rw [iInter_const] at h
  rw [← card_components_eq (fun k : Scattered m ↦ hm k) (fun k : Scattered m ↦ hv k) hA, h]

/-- For regular `T`, `S(T)` is one region (2.7). With `card_components_region` this gives the exact
number of components in **Theorem 4.3**. -/
theorem regular_eq_region {T : TimeScale} (D : Decomposition T) {K : ℕ}
    {Sm : ℝ × Bool → Set ℕ} {d : ℝ × Bool → ℕ} (hreg : RegularData D.g K Sm d)
    (hbdd : ∃ C, ∀ n, D.s n ≤ C) [Fintype (asymptotic D.g)]
    (hpos : ∀ m ∈ asymptotic D.g, 0 < m.1) :
    S T = region (Subtype.val : asymptotic D.g → ℝ × Bool) fun k ↦ (d k : ℝ) := by
  ext l
  rw [theorem_2_2 D hreg hbdd hpos l, region, mem_ofPred_eq]
  simp only [Real.rpow_natCast]

end ErgodicPSW
