# Effective expansion by 3-smooth numbers

**Javi Lopez · 22 December 2026**

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Public verification](https://github.com/Javilop/erdos-1146-digit-changes/actions) · [Erdős #1146](https://www.erdosproblems.com/1146)

A partial result on addition by the numbers $2^i 3^j$, with zero adjoined. For each fixed $\delta>0$ define, for sufficiently large $t$,

$$G_\delta(t)=\exp\left(- (\log 2+\delta)\frac{\log t}{\log\log\log t}\right).$$

* Modulo $2^k$, a set of density $b$ gains at least $b(1-b)G_\delta(k)$ in density upon adding the residues of the 3-smooth numbers up to the modulus and zero.
* If $B$ has Schnirelmann density $a$ strictly between zero and one, the positive prefix density through $N$ of the sum with zero adjoined on both sides is at least $a+a(1-a)G_\delta(\log N)$.
* The first $m$ powers of three times an arbitrary positive odd multiplier have at least $m^2G_\delta(m)$ binary digit changes in total, already in the lowest $\lfloor m/512\rfloor$ positions.

Each bound holds for all sufficiently large arguments with effective thresholds. The prefix gain tends to zero and the result does not establish essentiality.

## The argument

[Cinna Davis](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/subspace/) proved a lower bound with exponent $2-\eta$ for every fixed positive $\eta$ and an ineffective constant, using a family of triangles. Our rate eventually beats every such fixed power loss. We bound the **number** of exceptional scales by a quantitative subspace theorem and an exact equality of valuation gaps. We need no upper bound for the largest exceptional scale. Each large interior triangle has a smaller counting array immediately beside it (Figure 1 of the paper). In each band a cell of the original array can lie in at most 18 of these smaller arrays. The resulting induction is uniform in the odd multiplier.

Theorem 7 compares the grid count with the Fourier quantity of [Víctor Gómez](https://github.com/machbel/erdos-1146), including a bound in the reverse direction.

## Reproduction

From the repository root on Linux or macOS with Python 3.9 or later, Tectonic or pdfLaTeX with TikZ, and Poppler installed, run

```sh
shasum -a 256 -c SHA256SUMS
python3 -B checks/triangles.py
bash checks/build.sh
```

[The exact finite checks](checks/triangles.py) compare seven full grids with their records, test eight translated grids including very large denominators and reject six mutations. They use integers throughout. The document script builds in a temporary directory, preserving the distributed PDF.

For the Lean checks, use elan with the pinned toolchain and run

```sh
cd formal
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' *.lean | sort -u)
lake build
bash ci/check.sh
```

* [Transfer.lean](formal/Transfer.lean) checks the integer separation at the dyadic threshold, transfer of every counted position under the stated error bound, and the range of scales and bands given a common valuation gap.
* [Close.lean](formal/Close.lean) checks the geometric sum and the last algebraic step of the induction.
* [Audit.lean](formal/Audit.lean) checks eight interfaces and prints their axioms. The [verification script](formal/verify.py) rejects modified statements. The final command replays the imported proofs in a fresh kernel.

The proof is partially formalized. The subspace theorem and its application, geometry, counting and integration, asymptotics, Fourier argument and prefix reduction are written mathematics. The finite tests do not establish an asymptotic bound.

## Credit and licensing

Javi Lopez used OpenAI Codex extensively for research, proof development, testing, formalization, programming and writing. Anthropic Claude also contributed to the wider exploratory work. The paper credits prior work and gives links to the sources.

The software is under [MIT](LICENSE). The paper, original exposition and test data are under [CC BY 4.0](LICENSE-DATA). See [CITATION.cff](CITATION.cff).
