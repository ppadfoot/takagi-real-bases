# Hausdorff dimension of Takagi graphs for real bases

**Timofei Iuzhakov** · Preprint v1.0.0 · 6 December 2026 · Contact: <yuzhakovtimofei@gmail.com>

[Read the paper (PDF)](iuzhakov-takagi-real-bases.pdf) · [LaTeX source](iuzhakov-takagi-real-bases.tex) · [What Lean verifies](formalization/README.md) · [How to cite](#how-to-cite-this-preprint)

Start with a row of triangular peaks. Make a narrower, shorter copy, then repeat. At each horizontal position, add the heights of all the waves, including the original. The graph of this infinite sum is a **Takagi graph**. You can slide each wave left or right before adding it. **Can these shifts change the dimension of the graph?**

A straight line has Hausdorff dimension 1, and a filled square has dimension 2. A curve can have a dimension between the two. The answer depends on the shape of the wave.

- **Theorem A — Triangular waves.** Once you fix how much narrower and shorter each copy is, the graph has the same dimension for *every* choice of shifts. For example, halve the width and multiply the height by $1/\sqrt{2}$ (about 0.71) at each step. The dimension is exactly $3/2$.
- **Theorem B — Other wave shapes.** Start with a repeating pattern of straight segments instead. For some patterns the same width and height factors allow *every* dimension from $1$ to $3/2$. Only the shifts need to change. The paper characterizes the patterns and factors for which this happens.

![From left to right, the sum of one, three and nine aligned waves on the interval from 0 to 1 develops finer peaks.](assets/adding-tent-waves.png)

*All shifts are zero, and all three panels use the same axes. Each finite graph shown has dimension 1. The graph of the infinite sum has dimension $3/2$.*

## What Theorem A computes

The starting wave rises from 0 at each integer to $1/2$ halfway to the next integer, then falls back to 0. Call its height $\phi(x)$. Three choices determine the sum.

| Choice | What it does |
| --- | --- |
| The base $b>1$ | Divides the width of each successive wave by $b$. It can be any real number greater than 1. |
| The height factor $0<\lambda<1$ | Multiplies the height of each successive wave by $\lambda$. |
| The phases $\theta_0,\theta_1,\ldots$ | Set the horizontal position of each wave separately, as a fraction of its period. All shifts can also be zero. |

At position $x$, the total height is

$$
T(x)=\sum_{n=0}^{\infty}\lambda^n\phi(b^n x+\theta_n).
$$

The classical Takagi curve takes $b=2$, $\lambda=1/2$ and all shifts zero. Its graph has dimension 1. The question posed by Yu, Selmi, Liang and Li concerns the unshifted sum with real bases, where the frequencies are the ordinary powers $1,b,b^2,\ldots$. Theorem A covers that question and allows a different shift at every scale. [Earlier results and the real-base question, pp. 2–3](iuzhakov-takagi-real-bases.pdf#page=2) · [Yu et al.](https://doi.org/10.1016/j.cam.2026.117799)

On **every interval of positive length**, the Hausdorff dimension of the graph is

$$
D=\max\lbrace 1,\,2+\log_b\lambda\rbrace.
$$

Here $\log_b$ is the logarithm to base $b$. The dimension stays at 1 through $\lambda=1/b$ and rises above 1 for larger height factors. The figure uses $b=2$ and $\lambda=1/\sqrt{2}$. For a noninteger example, take $b$ equal to the golden ratio and $\lambda=b^{-3/4}$. The formula gives $5/4$ for every choice of shifts.

Theorem A also describes how points are distributed on the graph. Pick a horizontal position uniformly in a bounded interval of positive length, and mark the point above it. What is the probability that a second, independently sampled point lies within distance $r$ of the first? For almost every first point, the logarithm of this probability divided by the logarithm of $r$ tends to $D$ as the radius shrinks. This is called *exact dimensionality*. [Theorem A, p. 1](iuzhakov-takagi-real-bases.pdf#page=1)

## How the shifts can change the dimension (Theorem B)

As in the figure, halve the width and multiply the height by $\lambda=1/\sqrt{2}$ at each step. Change only the starting wave. From one triangle wave $\phi(x)$ subtract its next, smaller copy, giving a new pattern $\psi(x)=\phi(x)-\lambda\phi(2x)$. With every shift zero, the next copy of this pattern adds back exactly the wave just subtracted. All the smaller copies cancel in the infinite sum, leaving the original triangle wave. Its graph has dimension 1.

**For this same pattern**, Theorem B gives every graph dimension from $1$ to $3/2$, including $5/4$. You can even fix the first hundred shifts and still obtain any of these dimensions by choosing the rest.

In general, fix a nonconstant, continuous, repeating wave made of finitely many straight segments per period. Take $1/b<\lambda<1$, and let $D$ be the value in Theorem A.

To test for *cancellation*, allow waves at successively *larger* scales as well as smaller ones. For a single choice of their shifts, add up the height differences between horizontal positions $0$ and $u$ on all the waves. Cancellation means that this total is zero for **every** $u$. There are exactly two possibilities.

| What the waves can do | Which graph dimensions occur? |
| --- | --- |
| No choice of shifts cancels the height differences across all scales. | Every choice gives dimension $D$. The graph measure on each bounded interval of positive length is exact dimensional with dimension $D$ as well. |
| Some choice cancels those differences. | Exactly the interval $[1,D]$. For each target dimension and any prescribed finite start, one sequence of shifts realizes that dimension on every interval of positive length. |

Whenever cancellation occurs, some repeating sequence of shifts produces it. For the triangle wave, its first Fourier harmonic (the component with the same period as the wave) survives every choice of shifts. This rules out cancellation and explains why the triangle always gives the first outcome. [Theorem B, pp. 1–2](iuzhakov-takagi-real-bases.pdf#page=1) · [Constructing the full interval of dimensions, §8](iuzhakov-takagi-real-bases.pdf#page=31)

<details>
<summary>Which width and height factors allow cancellation?</summary>

For a fixed wave shape, the parameter pairs that allow cancellation all come from a finite list. The first entry in each listed pair is rational. Take the same positive integer root of both numbers in any listed pair to obtain an exceptional pair, and every such pair occurs this way. The list is computable when all corner positions and changes of slope are algebraic numbers. [Classification, §§6–7](iuzhakov-takagi-real-bases.pdf#page=23)

</details>

## Paper and Lean proofs

The [preprint](iuzhakov-takagi-real-bases.pdf) gives the proofs of A and B. Sections 2–5 prove the dimension formula for the triangular wave. Sections 6–7 classify cancellations for other wave shapes, and §8 constructs shifts for each attainable dimension.

Lean 4 currently verifies part of each theorem.

- **Theorem A.** The dimension-1 range $0<\lambda\le 1/b$ is fully verified for every base. Above that range, the results for transcendental bases and the golden ratio rely on two external inputs about projections and measures. For other algebraic bases, Lean proves a graph dimension strictly above 1 and at most $D$.
- **Theorem B.** Lean verifies dimension 1 for a cancelling phase and explicit examples like the one above. The construction of the full interval, the existence of a periodic cancelling phase and the classification of parameters remain open in Lean.

[Precise Lean statements, Meng Wu’s projection theorem and ergodic decomposition](formalization/README.md) · [Run the verification](formalization/README.md#reproduce-the-verification) · [Companion paper on Weierstrass graphs](https://github.com/ppadfoot/weierstrass-real-bases)

## How to cite this preprint

Iuzhakov, Timofei (2026). *Hausdorff dimension of Takagi graphs for real bases* (preprint, version 1.0.0). GitHub.

[Download BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff) · [GitHub release v1.0.0](https://github.com/ppadfoot/takagi-real-bases/releases/tag/v1.0.0)

For LaTeX, paste this entry into your `.bib` file and use `\cite{iuzhakov2026takagi}` in the text.

```bibtex
@unpublished{iuzhakov2026takagi,
  author   = {Iuzhakov, Timofei},
  title    = {Hausdorff dimension of {Takagi} graphs for real bases},
  year     = {2026},
  month    = dec,
  date     = {2026-12-06},
  note     = {Preprint, version 1.0.0},
  url      = {https://github.com/ppadfoot/takagi-real-bases/releases/tag/v1.0.0},
  keywords = {Takagi function, Hausdorff dimension, non-integer bases,
              prescribed phases, exact-dimensional measures, polygonal profiles}
}
```
