/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import ErgodicPSW.Decomposition

/-!
# The time scale of a sequence of extended graininesses

Every sequence of positive extended graininesses with divergent sum, in which no two consecutive
terms carry an asterisk, comes from a time scale with least point `0`. All examples of the paper
are built this way.
-/

open Set Filter Topology

namespace ErgodicPSW

open TimeScale PSW

/-- A sequence of extended graininesses. -/
structure GrainSeq where
  /-- The extended graininesses. -/
  s : ℕ → ℝ
  /-- The asterisks. -/
  star : ℕ → Bool
  pos : ∀ n, 0 < s n
  tendsto : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, s i) atTop atTop
  maximal : ∀ n, star n = true → star (n + 1) = false

namespace GrainSeq

variable (G : GrainSeq)

/-- The left endpoints of the maximal intervals. -/
def pt (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, G.s i

@[simp] theorem pt_zero : G.pt 0 = 0 := by simp [pt]

theorem pt_succ (n : ℕ) : G.pt (n + 1) = G.pt n + G.s n := Finset.sum_range_succ _ _

theorem strictMono_pt : StrictMono G.pt :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [pt_succ]; linarith [G.pos n]

/-- The closure of the `n`-th maximal interval, without the right endpoint of a jump. -/
def block (n : ℕ) : Set ℝ := if G.star n = true then Icc (G.pt n) (G.pt (n + 1)) else {G.pt n}

theorem mem_block {n : ℕ} {x : ℝ} : x ∈ G.block n ↔
    x = G.pt n ∨ (G.star n = true ∧ G.pt n ≤ x ∧ x ≤ G.pt (n + 1)) := by
  have := (G.strictMono_pt n.lt_succ_self).le
  unfold block
  split_ifs with h
  · simp only [mem_Icc, h, true_and]
    exact ⟨Or.inr, by rintro (rfl | h); exacts [⟨le_rfl, this⟩, h]⟩
  · simp [h]

theorem pt_le_of_mem_block {n : ℕ} {x : ℝ} (h : x ∈ G.block n) : G.pt n ≤ x := by
  rcases G.mem_block.1 h with rfl | h
  exacts [le_rfl, h.2.1]

theorem le_pt_of_mem_block {n : ℕ} {x : ℝ} (h : x ∈ G.block n) : x ≤ G.pt (n + 1) := by
  rcases G.mem_block.1 h with rfl | h
  exacts [(G.strictMono_pt n.lt_succ_self).le, h.2.2]

theorem isClosed_block (n : ℕ) : IsClosed (G.block n) := by
  unfold block; split_ifs; exacts [isClosed_Icc, isClosed_singleton]

theorem locallyFinite : LocallyFinite G.block := by
  intro x
  obtain ⟨N, hN⟩ := eventually_atTop.1 (G.tendsto.eventually_ge_atTop (x + 1))
  refine ⟨Iio (x + 1), Iio_mem_nhds (by linarith), (Set.finite_lt_nat N).subset ?_⟩
  rintro k ⟨y, hy1, hy2⟩
  by_contra h
  have h1 : x + 1 ≤ G.pt k := hN k (not_lt.1 h)
  exact absurd hy2 (not_lt.2 (h1.trans (G.pt_le_of_mem_block hy1)))

/-- The time scale with extended graininesses `G`. -/
def T : TimeScale where
  carrier := ⋃ n, G.block n
  isClosed' := G.locallyFinite.isClosed_iUnion G.isClosed_block
  nonempty' := ⟨G.pt 0, mem_iUnion.2 ⟨0, G.mem_block.2 (Or.inl rfl)⟩⟩

theorem mem_T {x : ℝ} : x ∈ G.T ↔ ∃ n, x ∈ G.block n := by
  change x ∈ ⋃ n, G.block n ↔ _
  exact mem_iUnion

theorem pt_mem (n : ℕ) : G.pt n ∈ G.T := G.mem_T.2 ⟨n, G.mem_block.2 (Or.inl rfl)⟩

/-- `0` is the least point of the time scale. -/
theorem nonneg_of_mem {x : ℝ} (h : x ∈ G.T) : 0 ≤ x := by
  obtain ⟨n, hn⟩ := G.mem_T.1 h
  rw [← G.pt_zero]
  exact (G.strictMono_pt.monotone n.zero_le).trans (G.pt_le_of_mem_block hn)

theorem sigma_pt {n : ℕ} (h : G.star n = false) : G.T.σ (G.pt n) = G.pt (n + 1) := by
  have hlt := G.strictMono_pt n.lt_succ_self
  refine (G.T.sigma_le_of_lt (G.pt_mem _) hlt).antisymm ?_
  rw [G.T.sigma_eq_sInf ⟨_, G.pt_mem _, hlt⟩]
  refine le_csInf ⟨_, G.pt_mem _, hlt⟩ ?_
  rintro x ⟨hx, hnx⟩
  obtain ⟨k, hk⟩ := G.mem_T.1 hx
  rcases lt_trichotomy k n with hkn | rfl | hkn
  · have := G.strictMono_pt.monotone (show k + 1 ≤ n from hkn)
    linarith [G.le_pt_of_mem_block hk]
  · rcases G.mem_block.1 hk with rfl | hk
    · exact absurd hnx (lt_irrefl _)
    · simp [h] at hk
  · exact (G.strictMono_pt.monotone (show n + 1 ≤ k from hkn)).trans (G.pt_le_of_mem_block hk)

/-- The decomposition into maximal intervals. -/
def D : Decomposition G.T where
  t := G.pt
  star := G.star
  strictMono := G.strictMono_pt
  tendsto := G.tendsto
  mem := G.pt_mem
  interval n h x hx := G.mem_T.2 ⟨n, G.mem_block.2 (Or.inr ⟨h, hx.1, hx.2⟩)⟩
  jump _ := G.sigma_pt
  maximal := G.maximal

@[simp] theorem D_s (n : ℕ) : G.D.s n = G.s n := by
  change G.pt (n + 1) - G.pt n = _; rw [pt_succ]; ring

@[simp] theorem D_star (n : ℕ) : G.D.star n = G.star n := rfl

theorem D_g (n : ℕ) : G.D.g n = (G.s n, G.star n) := by simp [Decomposition.g]

end GrainSeq

/-- Partial sums of terms bounded below by a positive constant diverge. -/
theorem tendsto_sum_of_le {s : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (h : ∀ n, δ ≤ s n) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, s i) atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ) * δ) (fun n ↦ ?_)
    (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  simpa using Finset.card_nsmul_le_sum (Finset.range n) s δ fun i _ ↦ h i

end ErgodicPSW
