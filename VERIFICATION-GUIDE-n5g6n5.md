# Effective expansion by 3-smooth numbers: checking Lemma 3 (Evertse–Ferretti), Lemma 4, the area bounds, Section 5 and Theorem 7

Repository `Javilop/erdos-1146-digit-changes`.
- **Reviewed commit:** `838096717f84f80472f8470f37ebc675e400031f` (22 Dec, run 51113220679).
- **Current head:** `1ceea0459cc1faa3ee547fc7b102896ce4cb59c7` (25 Dec, run 51704997084). The review's update of 25 December audited this head.
- Line numbers below refer to `paper.tex` at the head. Links such as [l.181–275](paper.tex#L181-L275) open the lines.
- EPAD row [n5g6n5](https://erdosproblemaday.com/submission/n5g6n5). We fetched the page on 25 December 2026.

**What the review left open.** The review of 23 December lists:

> "Not checked. Lemma 3 (the Evertse–Ferretti theorem was not opened), the averaging in Lemma 4, the multiplicity and area bounds beyond a reading, the transfers in Section 5 and Theorem 7."

Its update of 25 December accepts the corrected Lemma 6 and its arithmetic, and adds:

> "Lemma 3 now matches its forms, heights, exponents and thresholds to Evertse–Ferretti, Theorem 3.1 (arXiv:1008.2340); we did not re-check that application."

This guide checks each of those items against the head, in the order a reader meets them. The source for Evertse–Ferretti [ef] is the arXiv version, arXiv:1008.2340, Theorem 3.1 on pp. 13–14. Its equation numbers (3.1)–(3.10) are those of that version.

**Summary:**
- **Lemma 3.** Every hypothesis of [ef, Theorem 3.1] holds as used at [l.229–257](paper.tex#L229-L257):
  - the inhomogeneous height is exactly 1;
  - the large-height threshold C₁ = d^{d/ρ} = d^{2(p+1)d} is exactly the bound of [l.226](paper.tex#L226).
- **The rest of Lemma 3.** The interval bounds, the product inequality, the height bounds and the valuation tie that locates the bad scales are correct. The tie and the band count are also Lean theorems (`tied_minimum`, `fixed_gap`, `cover_gaps`).
- **Lemma 4 (averaging), §2 and Lemma 5 (area and multiplicity), §5 and Theorem 7.** No false step and no missing argument.
- **Earlier wording gaps.** All the gaps we noted on the first version are fixed at the head:
  - the band crossing 4096p in Lemma 6;
  - the height of the forms;
  - the uniformity of the forms across arrays;
  - the count of pairs in Theorem 7;
  - the last branch of Theorem 1(2).
- **Reading time:** about 40 minutes along the route in §10.

## 1. What changed since the reviewed commit

Commit `1ceea04` changes only the following (`git diff 8380967 1ceea04 -- paper.tex`):

1. **Lemma 6** ([l.437–466](paper.tex#L437-L466)). The whole of every marked band with b < 4096p is now charged, giving 16384pF where the first version had 8192pF. The review checked this on 25 December.
2. **Lemma 3**:
   - [l.229–230](paper.tex#L229-L230) states that the forms depend only on the dimension and the three root indices;
   - [l.240–241](paper.tex#L240-L241) adds the integrality of 3d(d+ρ)/ρ;
   - [l.244–257](paper.tex#L244-L257) lists the hypotheses of [ef, Theorem 3.1] one by one.
3. **Theorem 7** ([l.546–548](paper.tex#L546-L548)) states the count of pairs: at most 515H values of i and M₁(H) ≤ 324H values of j.
4. **Theorem 1(2)** ([l.620–622](paper.tex#L620-L622)) justifies the first branch: ℓ ≍ log log N and G_δ(log N) = o(1/ℓ).
5. **Lean.** It adds `Gap.lean` and `Edge.lean` and grows from 8 to 14 interfaces.

No theorem statement changed.

## 2. What Lean covers

`formal/Audit.lean` restates 14 results. CI prints their axioms (only `propext`, `Classical.choice` and `Quot.sound`), rejects altered statements and runs a fresh kernel replay.

| Lean interface | Paper | Content |
|---|---|---|
| `dyadic_mod_three`, `dyadic_gap`, `numerator_transfer`, `site_transfer` | Lemma 5, [l.369–381](paper.tex#L369-L381) | a counted site of the small array stays counted in the large one under the stated error |
| `tied_minimum` | Lemma 3, [l.264](paper.tex#L264) | a vanishing sum of nonzero rationals has two summands tied for least q-adic valuation |
| `fixed_gap` | Lemma 3, [l.264–270](paper.tex#L264-L270) | if val(x_i) = c − v_i, a vanishing Σ e_i x_i gives v_i − v_j = val(e_i) − val(e_j) for some j < i |
| `scale_ratio`, `band_spread` | Lemma 3, [l.267–273](paper.tex#L267-L273) | a fixed gap confines R to a ratio p(p+1)K and to boundedly many dyadic bands |
| `cover_gaps` | Lemma 3, [l.271–274](paper.tex#L271-L274) | finitely many possible gaps cover all marks with at most (#gaps)·(d+e+2) bands |
| `short_side`, `small_charge` | Lemma 6, [l.439–446](paper.tex#L439-L446) | sides below 1 or in a band b < 4096p have r < 8192p; their cost is ≤ 16384pF given Σr ≤ H+F ≤ 2F |
| `charge_sum`, `close_recurrence`, `absorb_bands` | Lemma 6, [l.461–465](paper.tex#L461-L465) | geometric summation over marks and absorption into D^{1+B(H)} with D = 2^{100}p⁸ |

The rest is written mathematics: the application of the Subspace Theorem (the heart of Lemma 3), the geometry of §2, the averaging of Lemma 4, the asymptotics, the Fourier argument and the prefix reduction. The paper says so at [l.631–643](paper.tex#L631-L643).

## 3. Lemma 3, line by line ([l.181–275](paper.tex#L181-L275))

**The idea.** A bad scale R yields a primitive integer vector z whose S-unit product of linear forms is tiny, with S = {∞, 2, 3}. The quantitative Subspace Theorem puts all such z in a bounded number of proper rational subspaces. It does not say where they are. Each subspace gives one rational linear relation among the ξ_i. A tie of 3-adic valuations in that relation then pins B_i − B_j, and hence R, to within a factor p(p+1)K. So each subspace marks only O_p(log K) dyadic bands.

| Lines | Claim | Why it holds |
|---|---|---|
| [186–188](paper.tex#L186-L188) | n ≤ p(p+1)K; B_{i+1} − B_i ≥ R/(pK); n = 1 is impossible | The intervals on the line are disjoint. Each has length λ ≥ r/p ≥ R/(pK), and all lie in a window W ≤ (p+1)R. For n = 1, r₁ ≤ R < W + 2R. |
| [189–193](paper.tex#L189-L193) | P = −min A − min B − min C = W + x₀ − min A ≤ W + R | −min C − min B = W + x₀ by the definition of W. Each triangle meets the line, so x₀ − A_i ≤ r_i ≤ R. |
| [194–203](paper.tex#L194-L203) | Local bounds 2^{A_i}, 2^{B_i}, 2^{C_i} | At 2 the root is a minimum of A. The ultrametric inequality gives \|ξ_i − ξ_{s₂}\|₂ ≤ 2^{A_i}, and the cap on u does no harm. At 3, \|ξ_i\|₃ = 3^{v_i} = 2^{B_i}. At ∞ the root s minimises C, so \|ξ_i − ξ_s\| ≤ \|a−ξ_i\| + \|a−ξ_s\| ≤ 2\|a−ξ_i\| = 2^{C_i−1} ≤ 2^{C_i}. |
| [204](paper.tex#L204) | Product of the bounds = 2^{P−Σr} < 2^{−R} | Omitting each place's root, the product is 2^{ΣA+ΣB+ΣC−min A−min B−min C}. Here ΣA+ΣB+ΣC = −Σr, and (bad) gives Σr > W + 2R ≥ P + R. |
| [205–208](paper.tex#L205-L208) | Clearing denominators and the gcd | λ = 2^{max A}3^{max v} is an S-unit, so the product over S of \|λ\|_v^d is 1. Dividing by an integer g multiplies the product by ∏_{v∈S}\|g\|_v^{−d} ≤ 1. |
| [209–215](paper.tex#L209-L215) | h = max\|z_i\| ≤ 2^{(p+1)R} | max A ≤ x₀; max B ≤ min B + W, since B_i < −C_i − x₀; max C ≤ −x₀ − min B. Summing gives max A + max B + max C ≤ W ≤ (p+1)R. |
| [216](paper.tex#L216) | d = 1 is impossible | By the product formula, the product over S of \|z₁\|_v is ≥ 1 for a nonzero integer z₁. |
| [218–224](paper.tex#L218-L224) | 2h ≥ 3^{v_n−v_2} ≥ 2^{R/(pK)} | Re-root at 1: z′_i = λ′(ξ_i − ξ₁), and ord₃ z′_i = c − v_i because v_i > v₁. So 3^{v_n−v_2} divides the nonzero integer z′_2, whose size is ≤ 2h. And B_n − B_2 ≥ (n−2)R/(pK). |
| [226–227](paper.tex#L226-L227) | R ≥ 2^{40}p⁸K⁴ ⇒ h > max(2, d^{2(p+1)d}) | log₂ h ≥ R/(pK) − 1 ≥ 2^{40}p⁷K³ − 1, far above 2(p+1)d·log₂ d when d ≤ p(p+1)K. Smaller R lie in 1 ≤ R < 2^{40}p⁸K⁴, which is O_p(log K) dyadic bands. |
| [229–230](paper.tex#L229-L230) | The forms depend only on (d, three roots) | At ∞ the forms are the coordinates; at 2 and 3 they are differences rooted at s₂ and s₃. None depends on a, H, x₀ or R. So one application of [ef] covers **all arrays at once**, including the smaller arrays met in Lemma 5. |
| [231–236](paper.tex#L231-L236) | The exponents c_{iv} = log_h(\|L_{iv}(z)\|_v/‖z‖_v) are ≤ 0 | At ∞, L_{i∞}(z) is a coordinate of z. At 2 and 3 the coefficients are 0 or ±1 and z is integral, so \|L(z)\|_v ≤ 1 = ‖z‖_v (z is primitive). No form vanishes on z, since distinct triangles have distinct ξ. |
| [236–237](paper.tex#L236-L237) | Σ c_{iv} < −d − 2ρ | For primitive integral z, ‖z‖_∞ = h and ‖z‖_2 = ‖z‖_3 = 1. So the sum is log_h(product) − d < −R/log₂h − d ≤ −1/(p+1) − d = −d − 2ρ, using h ≤ 2^{(p+1)R}. |
| [237–242](paper.tex#L237-L242) | Rounding to the mesh ρ/(3d) with sum exactly −d − ρ; at most (1 + 3d(d+ρ)/ρ)^{3d} patterns | Rounding up each of the 3d entries adds < ρ/(3d), so the sum stays < −d − ρ. Raising entries along the mesh, never above 0, reaches −d − ρ exactly. This works because −d − ρ is a mesh point: 3d(d+ρ)/ρ = 6(p+1)d² + 3d is an integer. Each final entry lies in [−d−ρ, 0] on the mesh, which gives the count. |

**The hypotheses of [ef, Theorem 3.1].** Here K = ℚ, S = {∞, 2, 3}, n = d ≥ 2, ε = ρ = 1/(2(p+1)), and the paper's lines are [l.244–257](paper.tex#L244-L257).

| [ef] | Requirement | In the paper |
|---|---|---|
| (3.1) | For each v ∈ S, the forms L_1^{(v)}, …, L_n^{(v)} are linearly independent | Each system is a unimodular change of coordinates (coefficients 0, ±1, determinant ±1). |
| (3.2) | Inhomogeneous height H*(L) ≤ H* and [K(L):K] ≤ D | With coefficients in {0, ±1}, adjoining a leading 1 gives H*(L) = H(1, coefficients) = 1. The coefficients are rational, so D = 1. |
| (3.3) | At most R distinct forms in total | At most 3d forms (d per place), so R = 3d. |
| (3.4)–(3.5) | Exponents with Σ_{v,i} d_{iv} = −n − ε, 0 < ε ≤ 1, and every d_{iv} ≤ 0 | The pattern: sum −d − ρ, entries ≤ 0, ρ ≤ 1/66. |
| (3.6)–(3.7) | The system ‖L_i^{(v)}(x)‖_v/‖x‖_v ≤ A_v·H(x)^{d_{iv}}, with A_v = ‖det(L_1^{(v)}, …, L_n^{(v)})‖_v^{1/n} | The determinants are ±1, so A_v = 1. x = z is rational, hence fixed by every Galois conjugation, and H(z) = h by primitivity. The rounded-up pattern satisfies the inequalities because h > 1 and every entry was only increased. |
| (3.9) | H(x) ≥ C₁ = max((H*)^{1/3RD}, n^{n/ε}) | With H* = 1 and D = 1, C₁ = d^{d/ρ} = d^{2(p+1)d}. That is exactly the bound h > d^{2(p+1)d} from [l.226](paper.tex#L226) (via (lower-height)). |
| (3.10) | The solutions with H(x) ≥ C₁ lie in at most 10⁹·2^{2n}·n^{14}·ε^{−3}·log(3ε^{−1}RD)·log(ε^{−1}log 3RD) proper linear subspaces | With n = d, ε = ρ, R = 3d, D = 1 this is exp(O_p(d)). Times the (1 + 6(p+1)d² + 3d)^{3d} = exp(O_p(d log d)) patterns, the total is exp(O_p(d log d)). |

The discretisation into patterns follows the route [ef] indicate for their Corollary 3.2 (Evertse–Schlickewei §21 plus Theorem 3.1). The paper could cite Corollary 3.2 instead; its own derivation is complete.

**The relation and the tie, [l.259–274](paper.tex#L259-L274).**

| Lines | Claim | Why it holds |
|---|---|---|
| [259–263](paper.tex#L259-L263) | In each subspace, fix a nontrivial rational relation Σ_{i≥2} e_i(ξ_i − ξ₁) = 0 | The solutions are rational. Even if a subspace of [ef] were defined over a larger field, the rational points in it span a proper rational subspace. So a nonzero rational linear form vanishes on every solution it contains, and in coordinates rooted at 1 it reads as displayed. |
| [264–270](paper.tex#L264-L270) | Two nonzero summands tie for least 3-adic order, so R/(pK) ≤ θ(ord₃e_i − ord₃e_j) = B_i − B_j ≤ (p+1)R | A sum with a unique summand of least valuation cannot vanish (Lean: `tied_minimum`). ord₃(ξ_i − ξ₁) = −v_i for i ≥ 2, because v_i > v₁. A tie therefore gives v_i − v_j = ord₃e_i − ord₃e_j (Lean: `fixed_gap`). Multiply by θ, since B = vθ. The bounds are the consecutive gap and the window W. |
| [271–273](paper.tex#L271-L273) | For a given relation and pair, R lies in a ratio-p(p+1)K range: O_p(log K) dyadic bands, even after enlarging to [b, 2Kb] | The middle value D_{ij} = B_i − B_j is fixed, so R ∈ [D_{ij}/(p+1), pK·D_{ij}]. (Lean: `scale_ratio`, `band_spread`, `cover_gaps`.) |
| [274](paper.tex#L274) | Total exp(O_p(K log K)) | At most n³ root choices, exp(O_p(d log d)) subspaces, n² pairs and O_p(log K) bands each, with d < n ≤ p(p+1)K. Add the O_p(log K) bands of small R. |

## 4. Lemma 4, the averaging ([l.283–337](paper.tex#L283-L337))

| Lines | Claim | Why it holds |
|---|---|---|
| [295–296](paper.tex#L295-L296) | The retained intervals lie in [0, L+T] | B ≥ 0 and the right end is B + λ < L + T. Here λ = r − (x₀ − A) ≤ r ≤ T, because r ≤ H always (A ≥ −H and A + r ≤ −2) and r ≤ R. |
| [296–302](paper.tex#L296-L302) | Removing the J big intervals leaves length U in ≤ 1 + J components. Greedy groups of span ≤ (p+1)T. At most U/(pT) + 1 + J groups | A new group starts only when the next interval would push the span above (p+1)T. That interval has length ≤ T, so its left end is more than pT past the group start. |
| [302–305](paper.tex#L302-L305) | Each group has Σr ≤ span + 2T, so the line total is ≤ (1+2/p)U + 2T(1+J) | A group satisfies the first three conditions of (bad) with scale T: T/K ≤ r ≤ T (when R > H, T = H and r ≥ R/K ≥ T/K), λ ≥ r/p, and span ≤ (p+1)T. T is not bad, so the fourth condition fails. Spans are disjoint and lie inside the components. |
| [307–311](paper.tex#L307-L311) | Integrating in x₀ ∈ [−H, 0] gives (aver) | A triangle has λ ≥ r/p exactly for x₀ − A ≤ (1−1/p)r, a width of (1−1/p)r inside [A, A+r] ⊂ [−H, −2]. ∫J ≤ Σ_{r>R} r. ∫U ≤ θF (uncovered area) + ½Σ_{r≤R} r² + HT (the strip above L). Finally (1+2/p)HT + 2HT ≤ 4HT. |
| [313–317](paper.tex#L313-L317) | Integrate against εR^{−1−ε}dR over the union of [r, Kr] for sides in Z − E. The left side is ≥ (1−1/p)(1−K^{−ε})(Z−E) | Every R there has T not bad: [r, Kr] ⊂ [b, 2Kb] for an unmarked b, or T = H, which is not bad by assumption. Moreover ∫_r^{Kr} εR^{−1−ε}dR = r^{−ε}(1 − K^{−ε}). |
| [318–325](paper.tex#L318-L325) | Right side: θF, ½Z, ∫εR^{−1−ε}T = H^{1−ε}/(1−ε), ∫₀^r εR^{−1−ε}T ≤ εr^{1−ε}/(1−ε) | ∫_1^∞ εR^{−1−ε} = 1. A side r enters Σ_{r≤R} for R ≥ r with weight r^{−ε}; for r < 1 the weight is ≤ 1 and r² ≤ r^{2−ε}. Split at H for the T-integral. For r > R use T ≤ R. |
| [326–334](paper.tex#L326-L334) | The coefficient of Z is ≥ 5/p | K^{−ε} = 2^{−1−32/p} ≤ (1 − 16/p)/2, by convexity of 2^{−x} on [0,1]. So the coefficient is ≥ 6.5/p − 8/p² − 2ε/(1−ε) ≥ 6.5/p − 13/p² ≥ 5/p for p ≥ 9. Also (1+2/p)θ ≤ 2 and 4/(1−ε) ≤ 5. |
| [335–336](paper.tex#L335-L336) | Z ≥ 2H^{−ε}(HL − θF), L ≥ 512pH ⇒ 100H^{2−ε} ≤ 4F + E | r ≤ H gives r^{2−ε} ≥ H^{−ε}r², and (area) gives ½Σr² ≥ HL − θF. Then 5120H^{2−ε} ≤ 2F + (10θ/p)F + 5H^{2−ε} + E ≤ 2.5F + 5H^{2−ε} + E. |

## 5. The area and multiplicity bounds

**§2, [l.141–164](paper.tex#L141-L164).**
- **r > 0** follows from the recording inequality (u ≥ h, v ≤ j).
- **A + r ≤ −2** follows from \|a − ξ\| ≥ 3^{−v}, and B < L.
- **Disjoint interiors.** A common interior point would put the grid point (max A, max B) below the diagonal in both triangles. There the nearest integer is unique, so the two ξ coincide.
- **Uncovered area ≤ θF.** An uncounted cell is covered, because 2^{x+y}\|a−ξ\| grows by a factor of at most 2^{1+θ} = 6 across a cell, and 6/24 = 1/4.
- **Σr ≤ H + F.**
  - Bases at B = 0 have total length ≤ H.
  - Any other base contains ≥ r integers x in [A, A+r). At each one, the nearest integer at row j = v is prime to 3.
  - So the pair (h, v−1) has distance ≥ (1 − 1/4)/3 > 1/24 and is counted. Uniqueness at row v makes these pairs distinct.
- **F ≥ M ≥ H** comes from h = 1.

**Lemma 5, multiplicity 18, [l.410–415](paper.tex#L410-L415).**
- For a fixed parent pair, the corners (−u, vθ) satisfy h − s ≤ u < h and j − M_p(s) < v ≤ j.
- That is a box of width s ≤ b and height M_p(s)θ < b/8 + θ ≤ b.
- So the triangles (b ≤ r < 2b) lie in a box of side 3b. They have disjoint interiors and area ≥ b²/2 each, so there are at most 18 of them.
- With (2b)^{2−ε} ≤ 4b^{2−ε} this gives the factor 72.

**Lemma 5, strips, [l.417–420](paper.tex#L417-L420).**
- If u > H − b, the triangle lies in x ∈ [−H, −H+3b]. If vθ > L − b, it lies in y ∈ [L−b, L+2b].
- The combined area is ≤ 3b(L + 2b) + 3bH ≤ 3b(514pH + 3H) ≤ 1600pHb.
- With r^{2−ε} ≤ b^{−ε}r² and Σr² ≤ 2·area, the contribution is ≤ 3200pH·b^{1−ε}.

**Lemma 6, the parts that use these bounds, [l.447–460](paper.tex#L447-L460).** The review checked the induction and the corrected small-band paragraph; we add only the two constants.
- **Strip sum.** Over dyadic b ≤ H/(4096p²) it is dominated by the top term. The coefficient 3200·4096^{ε−1}·p^{2ε−1}/(1 − 2^{ε−1}) is ≤ 1.6 ≤ 4, using ε ≤ 1/512.
- **Interiors.** s = ⌊b/(4096p)⌋ ≥ b/(8192p) and B(s) + 1 ≤ B(b). With the induction hypothesis for every odd multiplier, the band costs ≤ 72(8192p)²D^{B(b)}F ≤ 2^{33}p²D^{B(b)}F.

## 6. Section 5: Theorem 2's digit changes, Theorem 7 and Theorem 1

**Theorem 2, digit-change transfer, [l.493–502](paper.tex#L493-L502).**
- A fractional part in [1/4, 3/4) marks a digit change.
- From distance ≥ 1/24, at most four doublings reach that range. Brute force gives at most 3.
- At most five pairs in a row map to one change. Brute force gives at most 4.
- Also F₁(H, a) ≥ F_p(⌊H/p⌋, a) ([l.482](paper.tex#L482)).

**Theorem 7, lower bound, [l.529–552](paper.tex#L529-L552).**
- **Rounding.** Rounding γ to a multiple of 2^{−k−6} moves every phase sγ (s ≤ 2^k) by ≤ 1/128. The rounded value is nonzero mod 1 because ‖γ‖ ≥ 2^{−k}.
- **d > k − 512.** s = 2^{d−6} ∈ T_q gives a/64 with odd a, at distance ≥ 1/64 from the integers.
- **d ≤ k − 512.** Group by the largest power of two H ≤ min(d, (k−d)/512).
  - The two ranges of d give ≤ 515H values of i, and M₁(H) ≤ 324H values of j ([l.546–548](paper.tex#L546-L548)).
  - s = 2^i3^j < 2^{d+512H} ≤ 2^k.
  - With i = d − h, the pairs reproduce the array of F₁(H, a′), where a′ is the odd numerator of the rounded γ. That yields ≥ f(H) pairs at distance ≥ 1/24 − 1/128.
  - The normalised cost is ≫ (1 + Σ_H H²/f(H))^{−1}.

**Theorem 7, upper bound, [l.554–570](paper.tex#L554-L570).**
- ‖γ‖ ≥ 2^{−⌊k/2⌋} ≥ ω/2^k.
- **Injectivity.** For s = 2^i3^b with i < d, the map (d, j) ↦ (d−i, j+b) is injective into the array of F₁(k, a), and j + b < k + k/θ ≤ M₁(k).
- **One row.** u₁ = 1/2 and u_{h+1} ∈ {u_h/2, (1−u_h)/2}. After a counted site, the next uncounted sites have u < 1/24 ≤ 1/4 and then halve, so a block contributes ≤ Σ4^{−ℓ}/4 = 1/3.
- **Conclusion.** sin²(πx) ≤ π²‖x‖², averaged over μ, gives the bound.

**Theorem 1, [l.585–628](paper.tex#L585-L628).**
- **(1)** X + S_q ⊇ X ∪ (X + s). With Parseval, Σ_{γ≠0}\|1̂_X(γ)\|² = β(1−β).
- **(2)** Each step holds:
  - 0 ∈ 𝒜 gives B ⊆ C, so \|(C∖B) ∩ [1,N]\| ≤ E_N.
  - Each of the ℓ translations loses ≤ E_N, which gives 0 ≤ D(t) ≤ (ℓ+1)E_N + Δ.
  - A new residue comes from a new point of C in [1, 2q] or from Y ∖ X.
  - On [α, (1+α)/2], β(1−β) ≥ α(1−α)/2.
  - The first branch now carries its reason ([l.620–622](paper.tex#L620-L622)).

## 7. Independent checks run on 25 December 2026

Our own scripts (`constants.py`, `triangles.py`, `transfer.py`) are not part of this repository. We re-ran them on 25 December with identical output. No repository code was run.

- **`constants.py`.**
  - **Subspace count.** log(patterns × [ef] (3.10))/(d log d + 1) is at most 37.5, 40.1 and 50.7 for p = 32, 64, 1000, over d ∈ [2, 10³⁰].
  - **Numerical inequalities of Lemmas 3–6.** All hold for 272 values of p in [32, 10⁶], checked with exact rationals and 80-digit floats. They include:
    - the 5/p coefficient;
    - the b/8 and 1/24 margins of Lemma 5, the 3b-box and the 1600pHb strips;
    - (8192p²)² ≤ D and 72·8192² ≤ 2^{33};
    - the strip sum ≤ 4H^{2−ε};
    - the corrected final inequality 4 + 16384p + 2^{34}p² ≤ 96D.
  - **The band that crosses the cutoff, at p = 33.** b = 131072 < 4096p = 135168 < 2b.
- **`triangles.py`.**
  - **The §2 facts.** Tested on 325 arrays and 18,989 triangles, with 0 failures: r > 0, A + r ≤ −2, B < L, pairwise disjoint interiors (exact integer test), the area bound, Σr ≤ H + F and F ≥ M.
  - **Digit changes.** At most 3 doublings back and at most 4 pairs per change. The worst ratio of a row's Σu² to its counted sites is 0.125 ≤ 1/3. F₁(H,a) ≥ F_p(⌊H/p⌋,a) also holds on the cases tried.
  - **Controls.** Enlarging every triangle by 2 gives 55 overlaps. Dropping the θF slack breaks the area bound.
- **`transfer.py`.**
  - The Parseval identity on 200 random X ⊂ ℤ/64 with 12 shifts each.
  - Every inequality of Theorem 1(2) on 300 random (B, N, ℓ): 0 violations.

## 8. Questions a referee may ask about Lemma 3

- **Theorem 3.1 of [ef] is stated for points over the algebraic closure. Does it apply to rational z?** Yes. z ∈ ℚ^d is fixed by every conjugation, so the Galois-twisted inequalities reduce to the inequalities for z itself.
- **Are the subspaces rational?** It does not matter. The rational points of any proper subspace span a proper rational subspace, so each exceptional subspace yields a nontrivial rational relation ([l.259](paper.tex#L259)).
- **Is the count really uniform over all arrays and all multipliers a?** Yes. The forms depend only on d and the three root indices ([l.229–230](paper.tex#L229-L230)). The heights, exponents and threshold depend only on d and p. So the same finite list of subspaces serves every array, including the smaller arrays with their own odd multipliers in Lemma 5.
- **Does the theorem need the locations of the subspaces?** No. Only the number of subspaces is used. The valuation tie turns each subspace into O_p(log K) bands without knowing where it is. That is why the thresholds are effective.
- **Are the heights normalised correctly?** Over ℚ the normalised absolute values are the usual ones, and H(z) = ∏_v ‖z‖_v = max\|z_i\| for primitive integral z.
- **Which version of [ef]?** We checked arXiv:1008.2340. The published version's numbering may differ; the hypotheses are the same.

## 9. Status of the wording gaps noted on the first version

| Gap | Where | Status at the head |
|---|---|---|
| The band b < 4096p < 2b in Lemma 6 | [l.439–446](paper.tex#L439-L446) | fixed (16384pF); checked by the review on 25 Dec and in Lean (`short_side`, `small_charge`, `absorb_bands`) |
| "Modified heights at most two" → H*(L) = 1 and C₁ = d^{d/ρ} | [l.247–254](paper.tex#L247-L254) | fixed |
| The forms depend only on (d, roots) | [l.229–230](paper.tex#L229-L230) | fixed |
| The count of pairs in Theorem 7 | [l.546–548](paper.tex#L546-L548) | fixed |
| The first branch of Theorem 1(2) | [l.620–622](paper.tex#L620-L622) | fixed |

## 10. A 40-minute route for the reviewer

1. Open arXiv:1008.2340 at pp. 13–14, (3.1)–(3.10). Tick the hypotheses table in §3 against [l.244–257](paper.tex#L244-L257). Note that C₁ = d^{2(p+1)d} is exactly [l.226](paper.tex#L226).
2. Lemma 3, three lines carry the idea:
   - [l.204](paper.tex#L204): the product of the bounds;
   - [l.224](paper.tex#L224): divisibility of z′₂ by 3^{v_n−v_2};
   - [l.264–270](paper.tex#L264-L270): the tie, also in Lean.
3. Lemma 4: the grouping argument behind (aver), then the coefficient at [l.332–334](paper.tex#L332-L334).
4. Lemma 5: the 3b-box and the 18; the strips.
5. Theorem 7 and Theorem 1: follow §6 above.

## 11. Limits of this guide

- We checked that the hypotheses of [ef, Theorem 3.1] hold. We did not re-prove that theorem.
- We did not re-check Davis's notes beyond what the paper restates. The paper re-derives the interval bound it uses.
- We did not check the near-converse of Gómez ([l.578–583](paper.tex#L578-L583)). The paper does not use it.
- We did not build the Lean project or run `checks/triangles.py` from the repository. The review audited run 51704997084 at this head.
- The thresholds are effective but astronomically large: triple-exponential in p, since K ≥ 2^{p²} and K ≈ log log H/(log log log H)². The problem itself stays open: the gain for single prefixes tends to 0, as the paper says.

---

Prepared on 25 December 2026 with assistance from Anthropic's Claude.
