# Lean proofs for *Hausdorff dimension of Takagi graphs for real bases*

This supplement to Timofei Iuzhakov’s [paper](../iuzhakov-takagi-real-bases.pdf) proves both clauses of Theorem A for 0 < λ ≤ 1/*b*, including the critical equality. For 1/*b* < λ < 1 it proves upper bounds for both the graph dimension and the almost-everywhere upper local dimension of its measure, as well as the all-base lower bound on the explicit frequency-one resonance series. The projection and prescribed-phase transfer arguments needed for the matching dimension lower bound remain outside the formalization.

Here *T*<sub>θ</sub> denotes the [tent series in Theorem A](../README.md#the-graph-dimension-theorem), and *D* = 2 + log(λ)/log(*b*). The theorem statements allow arbitrary real representatives of the phases. Adding integers to individual phases preserves the series.

| Result checked by Lean | Source and declaration |
| --- | --- |
| The graph of *T*<sub>θ</sub> has Hausdorff dimension exactly 1 for every *b* > 1, every 0 < λ ≤ 1/*b*, every prescribed phase and every set with nonempty interior. | [Bounds.lean](Takagi/Bounds.lean) · `graph_dim_eq_one` |
| Pushing normalized length on any bounded interval of positive length onto the graph gives a probability. In the same subcritical and critical range, the log of its ball mass divided by log(*r*) tends to 1 almost everywhere as *r* ↓ 0. | [Measure.lean](Takagi/Measure.lean) · `graphMeasure_probability`, `graphMeasure_exact_one` |
| For every supercritical base, amplitude and phase, the graph dimension is at most *D*. The proof counts squares covering a Hölder graph and takes a limit in the exponent. | [Cover.lean](Takagi/Cover.lean) · `dimH_holder_graph_le` · [Bounds.lean](Takagi/Bounds.lean) · `graph_dim_supercritical_upper` |
| The upper local dimension of the graph measure is at most *D* almost everywhere above the threshold. A covering bound and Borel–Cantelli control every sufficiently small radius. Exact dimensionality at *D* is therefore equivalent to the matching lower local bound. | [MeasureUpper.lean](Takagi/MeasureUpper.lean) · `ae_upper_local_dimension_graphMeasure`, `graphMeasure_exact_iff_lower` |
| For bounded Lipschitz profiles, the two-sided increment converges. Its translation and scaling identities give an exact formula for the unnormalized length in a square. The one-sided and two-sided graphs have equal Hausdorff dimension on every parameter set. | [Returns.lean](Takagi/Returns.lean) · `square_return_mass` · [Cancellation.lean](Takagi/Cancellation.lean) · `profile_graph_dim_eq_height` |
| The integral defining each positive Fourier coefficient of the tent gives ((−1)<sup>*k*</sup> − 1)/(2π²*k*²). Integer-valued powers of a resonant base occur exactly at multiples of the first such exponent. Summing all contributing scales gives a modulus of at least 1/(2π²) for *C*<sub>1</sub>(θ) uniformly in the phases. | [Fourier.lean](Takagi/Fourier.lean) · `tent_fourier` · [Resonance.lean](Takagi/Resonance.lean) · `integralPower_iff_dvd`, `phase_first_harmonic_lower` |
| At *b* = ϕ, the Fibonacci recurrence and irrationality of ϕ give a first-harmonic modulus of 1/π². The dimension upper bounds in the paper’s two tests are 5/4 at (ϕ, ϕ<sup>−3/4</sup>) and 3/2 at (*e*<sup>4</sup>, *e*<sup>−2</sup>). | [Examples.lean](Takagi/Examples.lean) · `golden_first_harmonic_norm`, `golden_ratio_upper`, `exp_four_upper` |
| If the two-sided increment vanishes identically, the one-sided series is Lipschitz, and its graph has dimension 1. Dilation coboundaries have a zero-phase cancelling witness. At *b* = 3/2 the one-sided series with profile *g*(2*x*) − λ*g*(3*x*) telescopes to *g*(2*x*). | [Cancellation.lean](Takagi/Cancellation.lean) · `cancelling_graph_dim`, `telescope_three_halves` · [Examples.lean](Takagi/Examples.lean) · `coboundary_height_zero` |

## How to read the remaining steps

In the supercritical case, `phase_first_harmonic_lower` estimates the explicit series of profile Fourier coefficients. Identifying that series with a Fourier test on the phase-orbit closure, proving the stationary projection estimate and transferring it to *each prescribed phase* are further steps in the paper. These steps and the resulting supercritical exact dimensionality and graph dimension equality still require Lean proofs. In particular the two worked tests above have machine-checked **upper bounds**.

For Theorem B the supplement verifies the dimension-one implication and concrete cancelling families. The full phase spectrum, its intermediate dimensions, the finite decision procedure and the general periodic-witness and exceptional-parameter classifications still require Lean proofs.

## Reproduce the verification

With Elan installed, run the following from the repository root.

```sh
cd formalization
lake exe cache get
./verify.sh
```

[lean-toolchain](lean-toolchain) selects Lean 4.19.0. [lake-manifest.json](lake-manifest.json) pins mathlib and its transitive dependencies. The script builds all proof modules, then runs [Audit.lean](Audit.lean). The audit inspects the transitive axiom dependencies of every public theorem directly in the `Takagi` namespace, rejects project axioms in that namespace and fails on any dependency outside `propext`, `Classical.choice` and `Quot.sound`. This includes rejecting `sorryAx`. Finally [Replay.lean](Replay.lean) reads the compiled project modules and resubmits their mathematical declarations to the kernel in a fresh environment containing only external imports. It checks private lemmas as well as the public interface; compiler-generated unsafe helpers are skipped. The verified build reports 47 public theorems in the axiom audit and 111 declarations in the kernel replay.

[Series.lean](Takagi/Series.lean) contains the underlying definitions. The profile-independent covering argument in [Cover.lean](Takagi/Cover.lean) adapts the author’s [Weierstrass formalization](https://github.com/ppadfoot/weierstrass-real-bases).
