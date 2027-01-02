# LeanHeisenbergDerivation

How tightly can one C19 wave pattern be localized in both position and a
momentum-like reading? This study takes a single snapshot on the infinite
cubic lattice. It does not require a cosmological background or a simulation.

[Geometry](LeanHeisenbergDerivation/Geometry.lean) · [Derivation plan](STAGES.md) · [Audit](Audit.lean)

| Stage | Result | Status |
| --- | --- | --- |
| 1 | χ spring variation, position response and unique unit-slope normalization in the specified class | Proved |
| 2 | Exact position–momentum commutator for all axis pairs, constant and single-site controls | Proved |
| 3 | Centered uncertainty inequality for normalized packets | Proved |
| 4 | Long-wavelength lower bound of one half | Proved |
| 5 | Conditional uniqueness from the native current | Proved |
| 6 | Four-component uncertainty after interference | Proved |
| 7 | Optimality and attainment in the limit on localized rest spinors | Proved |

The momentum readout is fixed by the native phase-current identity, invariance
under constant field offsets, and a unit-ramp calibration. Together these fix
the current gain at 12; the current identity alone is not sufficient.

## What the first two stages establish

The V3.7 χ spring contributes twice the positive C19 difference operator
$L$ to its energy gradient because bonds are counted in both directions.
With $X_a$ multiplication by coordinate $a$, Lean derives

$$
[X_a,L] f(x) = \sum_d w_d d_a f(x+d).
$$

For a linear ramp the response is 12 times the slope along its axis and
zero across axes. This fixes the divisor 12 for unit slope. Choose the
complex momentum convention $P_b=-i[X_b,L]/12$. Lean then gives the exact
identity

$$
[X_a,P_b] f(x)=\frac{i}{12}\sum_d w_d d_a d_b f(x+d).
$$

A constant input gives the familiar diagonal response pointwise. A spike
gives zero at its own site. The constant is a test field, not a normalized
packet on the infinite lattice. The right-hand side depends on neighboring
values at finite spacing.

**Scope.** The operator is built from one exact part of the action. Other
force terms remain in V3.7. No result here identifies this readout with
the unique physical quantum momentum or establishes a probability
interpretation. No Planck constant is fitted.

## What the packet theorems establish

Use any normalized, finitely supported complex field $f$ on $\mathbb Z^3$.
The spreads are the norms of the centered position and proposed momentum
operators. The calculation includes all neighbors of the packet, even sites
where $f$ vanishes and $P_a f$ does not.

For an axis $a$, define

$$
D_a=\sum_{x,d} w_d d_a^2 |f(x+d)-f(x)|^2,\qquad
E=\sum_{x,d}w_d |f(x+d)-f(x)|^2 .
$$

The exact lattice inequality and its uniform consequence are

$$
\Delta X_a\,\Delta P_a \ \ge\ \frac12\left|1-\frac{D_a}{24}\right|
\ \ge\ \frac12-\frac{E}{48}.
$$

* [Packet](LeanHeisenbergDerivation/Packet.lean) reverses each bond to prove
  symmetry, verifies real means, and bounds the centered commutator with
  Cauchy–Schwarz. `packetOf` makes the summation window from any finite support.
* [Limit](LeanHeisenbergDerivation/Limit.lean) rewrites the overlap as
  $1-D_a/24$. When $E\to 0$ the **bound** tends to exactly $1/2$. For any
  positive tolerance the product eventually exceeds or equals one half
  minus that tolerance simultaneously on all three coordinate axes.
* [Spring](LeanHeisenbergDerivation/Spring.lean) evaluates the existing χ
  spring on each bond at the original field pair and with the same packet
  added and subtracted in any one χ component. Summing the two changes gives
  $E$ exactly for every starting pair. The cancellation is local, so there
  is no subtraction of infinite total background energies. If the spreads
  scaled by $r$ and $1/r$ have limits, their limiting product is at least $1/2$.
* [Example](LeanHeisenbergDerivation/Example.lean) constructs normalized
  constant-amplitude packets on growing finite cubes with zero exterior.
  The fraction of sites touching the boundary tends to zero. Lean proves
  $E\to0$ for this family. It does not assert the example minimizes the product.

The 12 is the C19 second moment. The 24 includes the factor of two in
the squared-difference identity. The final one half comes from bounding
the two terms of the centered commutator. The lattice supplies the
normalized overlap, while the inequality uses complex inner-product
geometry. No fitted parameter or additional term enters the action.

The limit here is a sequence of long-wave packets. Refinement alone need
not make $E$ vanish. The proof does not identify all continuum wavefunctions
with lattice packets, or derive the value of Planck's constant.

## Does this agree with the free Dirac electron?

**Yes in the long-wavelength limit. Exact agreement at every lattice
wavelength fails.** The comparison uses the same complex phase convention
and natural units as the Dirac derivation.

[Symbol](LeanHeisenbergDerivation/Symbol.lean) applies the original operator
to a wave with phase $k \cdot x$. Opposite neighbors cancel the cosine
terms. The remaining real multiplier is

$$
p_a(k) = \frac{1}{12} \sum_d w_d d_a \sin(k \cdot d).
$$

[Current](LeanHeisenbergDerivation/Current.lean) proves a local identity for
an arbitrary transverse component, including interference. The real part of
the conjugate field times its momentum readout equals the oriented native
phase flux divided by 12, with the Dirac project's positive-charge convention.
For a plane wave of two-channel amplitude $q$, the flux is exactly
$12 p_a(k) \lVert q\rVert^2$.

[Dirac](LeanHeisenbergDerivation/Dirac.lean) takes the same positive-frequency
mode through the existing four-component spectral readout at mass 19. For
any nonzero spin amplitude, its Dirac density and current give
$E J_a/(c_{19}^2 \rho)=k_a$ with $c_{19}^2=12$. The Hamiltonian uses
$c_{19} k_a$. The speed conversion is already in the Dirac project.

* At $k_a=\pi/2$ along one axis the operator returns 1. This is a
  four-site wavelength counterexample on every axis.
* If $|k_b|\le r$ on all axes and $t>0$, the error in $p_a(tk)/t$
  relative to the target $k_a$ is at most $4 r^3 t^2/3$ in absolute value.
  The limit therefore matches the Dirac momentum even after removing the
  common small scale.
* For finite Fourier sums, `same_native_state` keeps the original evolution
  remainder and bounds the spatial error at every site and component by
  $4 r^3/3$ times the sum of the absolute component amplitudes within the
  frequency band. This is an absolute bound, including at interference nodes.

These statements concern the free transverse sector. The positive-frequency
comparison uses the continuum mass shell in the spectral readout. The exact
lattice generator retains its correction. Plane waves on the infinite grid
are outside the normalized finite-support packet class used in Stages 3–4.
The result identifies the continuum operator in the model. It leaves open a
measured momentum distribution for a localized electron, a general mixed
frequency charge interpretation and calibration in SI units.

## Stronger results

### What fixes the observable?

[Unique](LeanHeisenbergDerivation/Unique.lean) tests a proposed operator on
all complex fields. Require that its output ignore additive constant field
offsets and reproduce the transverse phase current at each site. Set the
units by assigning a reading of one at the origin to a unit imaginary ramp
with unit real offset. The theorem tests the same operator on two reference
phases to recover its real and imaginary parts. No assumption of linearity
of the proposed alternative is necessary. The reference fields are tests
of the operator.

### Which electron packets are covered?

[Spin](LeanHeisenbergDerivation/Spin.lean) sums all four spinor components
with one total squared norm and one pair of means. Components may vanish.
The theorem applies to every nonzero finite-support four-component snapshot
on the infinite lattice when the summation window includes the stencil halo.
It bounds the spread product by half the absolute value of one minus the
normalized directional difference divided by 24.

`dirac_uncertainty` first combines the spectral modes using the existing
free Dirac map at mass 19. A finite envelope then localizes this sum.
The calculation takes differences of the entire product, including at the
edge. Interference is retained in the spinor density. Native phase charge
is never substituted for that density pointwise.

### Why exactly one half?

[Binomial](LeanHeisenbergDerivation/Binomial.lean) uses the product of three
rows of binomial coefficients, normalized in squared norm. On row $n≥1$ the
second moment about $n/2$ is $n^2/(8n-4)$ along each coordinate. One forward
difference has squared norm $2/(n+1)$. [Axis](LeanHeisenbergDerivation/Axis.lean)
pairs reflected face and edge terms and bounds the momentum variance by
that difference. The squared product is therefore at most
$n^2/((4n-2)(n+1))≤1/4$. The earlier lower bound tends to one half.
[Optimal](LeanHeisenbergDerivation/Optimal.lean) proves convergence of the
product itself and rules out every larger asymptotic constant.

[Polarized](LeanHeisenbergDerivation/Polarized.lean) applies the same envelopes
to the actual free rest spinor, with arbitrary nonzero two-channel polarization.
Both the product and its bound tend to one half on this same sequence.
The envelope specifies initial data. Localization can mix frequency sectors.
There is no assumption that it remains a pure positive-energy state or
keeps its shape in time.

These are mathematical statements about the defined spreads. A physical
detector law, the Born rule and the value of Planck's constant remain
outside the claim.

## Accepted independent uncertainty comparison

[LeanPool cleanup #1825](https://github.com/LeanPool/lean-pool/pull/1825) accepted the
[native finite-window comparison](https://github.com/LeanPool/lean-pool/blob/174604ded865ba82bccac6dccf348b375d045255/LeanPool/C19Heisenberg/TauCetiComparison.lean).
The actual zero-extended position and momentum observables satisfy the
independent formal-adjoint condition in the finite Hilbert window; successive
operator applications and the expected commutator preserve the native
prepared-packet readout. The covariance-strengthened Robertson–Schrödinger
bound uses the imported Mathlib Cauchy–Schwarz inequality and the exact
state-dependent native commutator, not an assumed exact finite-spacing
canonical commutator. For each axis there exists a normalized packet whose
native lower bound exceeds one quarter and is bounded above by the product
of its position and momentum spreads (`nontrivial_witness`). The proof
does not assert a measurement law. LeanPool formal acceptance is not
scientific peer review or empirical validation.

## Reproduce

Install Lean through elan. The toolchain is Lean 4.37.0. Lake pins
[C19Core](https://github.com/gpartin/C19Core/tree/256162ba4119650411258c4776638458ad21a481)
and [LeanDiracDerivation](https://github.com/gpartin/LeanDiracDerivation/tree/3dea633b9ffa47e35a7635211b951ea493977ada)
with the same core revision. C19Workspace and LeanPool are unnecessary
to build the proofs.

```sh
lake exe cache get
python -X utf8 verify.py
```

The verifier builds the library and checks the compiled declarations in
every local proof module. Only the standard Lean axioms `propext`,
`Classical.choice` and `Quot.sound` are allowed. C19Workspace can also run
`python -X utf8 c19.py verify leanheisenbergderivation` at its registered pin.

## License

[MIT](LICENSE) © 2026 G. D. Partin.

## Research manuscript

Greg Partin (2026), **Sharp Long-Wavelength Uncertainty for C19 Lattice Spinors**.
[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) ·
[Paper citation and license](paper/README.md).
Published preprint: [DOI 10.5281/zenodo.25642133](https://doi.org/10.5281/zenodo.25642133).
The manuscript is licensed under CC BY-NC-ND 4.0; the existing code license is unchanged.

[Support independent mathematical research](https://emergentphysicslab.com/sponsor)
