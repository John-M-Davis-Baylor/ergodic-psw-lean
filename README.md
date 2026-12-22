# An Ergodic Approach to the Region of Exponential Stability in Lean 4

Lean 4 (`v4.36.0`) formalization of **Billy J. Jackson and John M. Davis**, *An ergodic approach to Pötzsche–Siegmund–Wirth's region of exponential stability*, *Nonlinear Analysis: Hybrid Systems* **36** (2020), 100848 ([doi:10.1016/j.nahs.2019.100848](https://doi.org/10.1016/j.nahs.2019.100848)), built on [`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales) and Mathlib.

- **Summary of corrections:** [`notes/corrections.md`](notes/corrections.md)
- **Blueprint source:** [`blueprint/src/content.tex`](blueprint/src/content.tex)
- **Published paper:** https://doi.org/10.1016/j.nahs.2019.100848 (the article itself is not reproduced here)
- **Licenses:** Code Apache-2.0 (`LICENSE`); Blueprint exposition CC-BY-4.0 (`blueprint/LICENSE`).

The paper computes the region of exponential stability $S_{\mathbb C}(\mathbb T)$ of $x^\Delta=\lambda x$ from the asymptotic extended graininesses of $\mathbb T$ and their relative frequencies. Some printed statements fail. For those, Lean proves a corrected statement. The main change is in Theorem 3.1: for irregular time scales the region is the *intersection* of the regions belonging to the limiting frequency vectors, not their union, and Lean proves that the printed union is wrong for the paper's own time scale $\mathbb T_6$ (`theorem_3_1_union_false`).

## Traceability

Names are in the namespace `ErgodicPSW` unless a longer name is given.

| Paper | Lean declarations | Module |
| --- | --- | --- |
| Theorem 1.1 (Pötzsche–Siegmund–Wirth) | `PSW.isExpStable_scalar_iff` | `PSW.StabilitySet` |
| Definition 1.1 and its examples | `IsMaximalInterval`, `definition_1_1`, `example_1_1_real`, `example_1_1_int`, `example_1_1_quantum`, `example_1_1_quantum_zero` | `Decomposition`, `Examples` |
| Definition 1.2 | `definition_1_2` | `Decomposition` |
| Equation (2.1) | `Decomposition.integral_eq_sum`, `Decomposition.mem_S_iff` | `Decomposition` |
| Definition 2.1, $q^{\mathbb N}$ | `asymptotic`, `definition_2_1`, `quantum_asymptotic_nat` | `Frequency`, `Examples` |
| Example (2.2) | `example_2_2_region`; limit of the sets $E_n$: `example_2_2_limit` | `Examples`, `Remarks` |
| Definition 2.2, equations (2.3)–(2.6) | `relFreq`, `upperFreq`, `freq` | `Frequency` |
| The supremum is attained | `exists_upperFreq_eq_relFreq`, `exists_isMaximalSub` | `Frequency` |
| Definition 2.3 and the inclusions | `IsPeriodic`, `IsAlmostPeriodic`, `IsRegular`, `IsPeriodic.isAlmostPeriodic`, `IsAlmostPeriodic.isRegular`; $p$-periodic time scales: `periodic_iff` | `Regular`, `Remarks` |
| Example 2.1 | `pab_isPeriodic`, `T2_isPeriodic`, `T3_isRegular`, `T4_isRegular`; the regions are `pab_region`, `T2_region`, `T3_region`, `T4_region` | `Examples` |
| Examples 2.2 and 2.3 | `T5_relFreq_one`, `T5_relFreq_two`, `T6_relFreq_one`, `T6_relFreq_two`, `T5_irregular`, `T6_irregular`, `blocks5`, `blocks6`; the numbers in the text: `ones_values`, `ends5_values`, `ends6_values`, `T6_frequencies`, `T1_counts`, `T2_counts`, `T4_counts` | `Irregular`, `Remarks` |
| Definition 2.4 and remarks | `limitVectors`, `IsCoupled`, `exists_coupled`, `limitVectors_sum`, `le_relFreq`, `one_le_sum_relFreq` | `Criterion`, `Coupled`, `Algorithm` |
| Definition 2.5 (weights) | `region_smul` | `Criterion` |
| Lemma 2.1 | `lemma_2_1`, `liminf_eq_iInter` | `Algorithm` |
| Theorem 2.2 | `theorem_2_2`; bounded graininess is needed: `unbounded_regular`, `growing_unbounded` | `Regular`, `Unbounded`, `Remarks` |
| Equation (3.1) | `equation_3_1` | `Regular` |
| Equation (3.2) | false as printed: `equation_3_2_false`; replacement: `norm_cfreq_sub_le` | `Oscillation` |
| Theorem 3.1 | `S_eq_iInter_cluster`, `S_eq_iInter_blocks`, `S_eq_iInter_convex`, `theorem_3_1_step_2`; the union is wrong: `theorem_3_1_union_false`, `T6_growth` | `Criterion`, `Coupled`, `Algorithm`, `Irregular`, `Remarks` |
| Example 3.1 | `example_3_1_region`, `example_3_1_irregular`, `example_3_1_subset` | `Example31`, `Remarks` |
| Example 3.2 | `example_3_2_region`, `example_3_2_sequence`, `tendsto_example_3_2_line`, `example_3_2_eq`, `example_3_2_components`, `example_3_2_sequence_irregular` | `Example32`, `Example32Sequence`, `PoissonLimit`, `Example32Region` |
| Example 3.3 | `T5_region`, `T6_region`, `example_3_3_T5`, `example_3_3_T6`, `T6_region_ssubset_union` | `Irregular`, `Example33` |
| Section 4, partial derivatives, (4.1), discriminant | `hasDerivAt_profile_x`, `hasDerivAt_profile_y`, `equation_4_1`, `discriminant_eq`, `discriminant_neg` | `Components` |
| Theorem 4.3 | `card_components_eq`, `card_components_region`, `regular_eq_region`, `theorem_4_3_regular`, `theorem_4_3_blocks`, `theorem_4_3_sq` | `Components`, `Section4` |
| Example 4.1 | `example_4_1`, `example_4_1_saddles`, `example_4_1_region` | `Example41` |

Not formalized: Theorems 4.1 and 4.2 (quoted from Morse theory; the proof of Theorem 4.3 here does not use them) and the figures.

## Structure

* `PSW/` holds the Pötzsche–Siegmund–Wirth criterion.
* `ErgodicPSW/` holds the results of the paper. `ErgodicPSW.lean` imports every module.

## Build & Verification

```bash
lake exe cache get
lake build
lake env lean scripts/audit_axioms.lean
```

All declarations compile with **0 `sorry`s** and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Citation

```bibtex
@article{jackson2020ergodic,
  author  = {Jackson, Billy J. and Davis, John M.},
  title   = {An ergodic approach to {P}\"otzsche--{S}iegmund--{W}irth's region of exponential stability},
  journal = {Nonlinear Analysis: Hybrid Systems},
  year    = {2020},
  volume  = {36},
  pages   = {100848},
  doi     = {10.1016/j.nahs.2019.100848}
}
```
