# Corrections found by the formalization

This note lists, in our own words, what changes in Jackson and Davis, *An ergodic approach to Pötzsche–Siegmund–Wirth's region of exponential stability*, Nonlinear Analysis: Hybrid Systems 36 (2020), 100848, [doi:10.1016/j.nahs.2019.100848](https://doi.org/10.1016/j.nahs.2019.100848). Read it next to the published article.

Lean names are in the namespace `ErgodicPSW`. The Lean theorems prove the corrected statements. Where the last column says "numerical", the point was checked by computation and not proved in Lean.

## Statements

| Place | Correction | Reason | Lean |
| --- | --- | --- | --- |
| Theorem 3.1, Step 5, and its use in Examples 3.1–3.3 | $S_{\mathbb C}(\mathbb T)$ is the **intersection** of the regions for the limiting frequency vectors, not their union. | (C1) needs a negative upper limit, so the averages must be negative for *all* large $n$. The region is the lower limit of the sets $E_n$, and the counterpart of Lemma 2.1 for lower limits gives an intersection. For $\mathbb T_6$ and $\lambda=-3/2$ inequality (2.7) holds for $\vec P(m_1)$, but the equation is not exponentially stable. | `S_eq_iInter_cluster`, `S_eq_iInter_blocks`, `theorem_3_1_union_false`, `liminf_eq_iInter` |
| Theorem 3.1, choice of vectors | All limiting vectors of coupled frequencies count, not only the vectors $\vec P(m)$. If the frequencies move along segments between block ends, the limits at the block ends suffice, as they do in all examples. | With three or more graininesses, a limiting vector need not be a convex combination of the $\vec P(m)$. | `S_eq_iInter_cluster`, `S_eq_iInter_blocks` |
| Theorem 3.1, zero frequencies | Every asymptotic graininess $m$ of a jump keeps a positive frequency in every limiting vector. | Otherwise (2.7) does not decide the point $\lambda=-1/m$. For all other $\lambda$ the assumption is not needed. | `mem_S_iff_forall_cluster`, `S_eq_iInter_cluster` |
| Theorem 2.2 | Assume that the graininess is bounded. | The graininesses $1,1,1,2,1,3,1,4,\dots$ are regular with $M_\infty=\{1\}$, and $\lambda=-1/2$ satisfies (2.7), but the averages in (C1) tend to $0$. | `theorem_2_2`, `unbounded_regular` |
| Proof of Theorem 2.2 | $S_{\mathbb C}(\mathbb T)=\liminf E_n(\lambda)$, not $\limsup$. For regular $\mathbb T$ the frequencies converge and the two agree up to the boundary, so the statement survives. | As for Theorem 3.1. | `Decomposition.mem_S_iff`, `theorem_2_2` |
| Definition 2.3(2) | In an almost periodic time scale every $s_n$ belongs to $M_\infty$. | Equal counts of the exact members of $M_\infty$ say nothing about the other terms, which can approach several members of $M_\infty$ irregularly. Then the time scale need not be regular. | `IsAlmostPeriodic`, `IsAlmostPeriodic.isRegular` |
| Example (2.2) | The intervals are $[n+1,\,n+1+0.9^n]$, not $[n+1,\,0.9^n(n+2)]$. | The printed right endpoint falls below $n+1$, already for $n=3$. The listed graininesses belong to the corrected intervals. | `example_2_2_region` |
| Example 3.2, ranges | The ranges are used for $m\ge5$. | For $m\le4$ the last range of round $m-1$ ends after the first range of round $m$. | `Ranges32`, `ranges32` |
| Example 3.2, second value | To get the asymptotic value $3$, replace the constant $2$ by $1$. | $\sum_{i\le n}n^i/i!$ is asymptotic to $e^n/2$, so the quotient tends to $2$ and the printed term to $4$. | numerical; the Lean theorem assumes the value $3$ |
| Example 3.2, vectors | In the order $\frac14,1,3,5$ the limiting vectors are $(16,1,6,1)/24$, $(16,1,24,1)/42$, $(64,1,24,1)/90$ and $(64,1,24,4)/93$ after the runs of $1$, $3$, $\frac14$ and $5$. | Counting along the printed ranges. | `example_3_2_region`, `P32_eq` |
| Equation (3.2) | Replace it by: after $n$ terms each partial frequency differs from $d_k/K$ by at most $d_k/n$. | In (3.2) all components are taken at the members of one $S_m$, while (3.1) compares the frequency of $m$ at members of its own $S_m$. With $K=10$ and weights $1:1:8$ the printed bound can fail for $r=2$. The conclusion, that all $\vec P(m)$ equal $\vec p$ for regular $\mathbb T$, is correct. | `equation_3_2_false`, `norm_cfreq_sub_le` |
| Section 4, formula for $f_y$ | The factor is $m_i^2d_i$, not $m_id_i$. | Chain rule. The critical points and (4.1) do not change. | `hasDerivAt_profile_y`, `equation_4_1` |
| Theorem 4.3, first sentence | The number of components of $\{f<1\}$ is one more than the number of saddles with critical value *at least* $1$. | The region is already disconnected when a saddle value is above $1$. | `card_components_eq` |
| Theorem 4.3, irregular case | With $p$ regions the bound is $1+p(n-1)$. For $p\le n$ this implies the printed bound $n^2$. | A component of an intersection is bounded on the real axis by saddles of the $p$ functions. | `theorem_4_3_blocks`, `components_iInter_region` |
| Example 4.1 | At $m_3\approx77.9054$ there are three components, not two. | At that value the inequality fails at the saddle itself, which separates two components. At $m_3\approx12.8565$ the paper counts in this way. | `card_components_eq`; the two thresholds are numerical |

## Proofs repaired

| Place | Repair | Lean |
| --- | --- | --- |
| The supremum in Definition 2.2 is attained | The set of indices that lie in infinitely many near-optimal subsequences can be empty. We splice longer and longer pieces of near-optimal subsequences instead. | `exists_upperFreq_eq_relFreq` |
| Theorem 2.2 | The points with $1+m\lambda=0$ are treated separately. There the logarithms tend to $-\infty$ along a subsequence of positive frequency, unless $1+s_n\lambda=0$ infinitely often. | `mem_S_of_zero`, `theorem_2_2` |
| Theorem 3.1, Step 2 | The inclusion in the union of the regions of $m\mathbb Z$ and $\mathbb P_{m^*,m}$ uses that two intervals are never adjacent, so that intervals are at most as frequent as jumps. | `theorem_3_1_step_2` |
| Theorem 4.3 | Theorems 4.1 and 4.2 are not used, since $f^{-1}([a,b])$ need not be compact. The regions are symmetric and convex in the vertical direction, and retract onto the real axis. | `connectedComponentIn_sublevel`, `simplyConnected_component` |

## Smaller points

- Definition 2.2: a subsequence that attains the supremum need not contain all terms near $m$. "Maximal" should mean that $S_m$ contains every subsequence converging to $m$, up to finitely many terms. For finite $M_\infty$ the terms within a small distance of $m$ form such a subsequence, which also shows that the supremum is attained (`IsMaximalSub`, `isMaximalSub_near`, `relFreq_eq_of_isMaximalSub`).
- (2.8) is not equivalent to (C1): sums that stay below a negative constant satisfy (2.8), but their averages can tend to $0$. The proofs here work with the averages.
- Example 2.2: the count $\lfloor10^n/\pi\rfloor$ of the ones in $\mathbb T_5$ refers to $s_1,\dots,s_{10^n}$.
- Example 2.3(2): $\vec P_1(m_3)=(0,0,1)$ for $\mathbb T_4$, not $(1,0,0)$.
- Theorem 3.1, Step 2 and Figure 6: the union runs over all pairs $\mathbb P_{m_k^*,m_l}$ (`theorem_3_1_step_2`).
- Section 4, formula for $f_x$: the inner products have the index $j$ in the factors.
- Theorem 4.1, as quoted: no critical values in $[a,b]$, endpoints included.
- Section 1: with a fixed $t_0$ and $\log0=-\infty$, one single zero of $1+\mu(t)\lambda$ satisfies (C1) as printed. The Lean definition of $S_{\mathbb C}(\mathbb T)$ asks for regressivity from some point on, and infinitely many zeros are the case (C2) (`PSW.S`, `PSW.isExpStable_scalar_iff`).
- Section 1: the order of maximal intervals should compare $r\in I_j$ with $s\in I_k$.
- Example 2.2: the last line of the list for $\mathbb T_5$ should read $s_{714}=s_{715}=\cdots=s_{1000}=1$.
- Example 2.3(1): the limiting vectors are those of the paper. The Lean statements work with the limits and not with the vectors after $r$ points.
- Equation (3.1) holds for the values at the last member of $S_m$ in each cycle, and this is how it is stated (`equation_3_1`).
- Theorem 4.2, as quoted, should say that $f^{-1}([q-\varepsilon,q+\varepsilon])$ contains no *critical* points besides $p$. It is not used in Lean.
- The case of infinite $M_\infty$ and of uncountably many maximal intervals is not treated.
