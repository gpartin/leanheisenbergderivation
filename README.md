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
with lattice packets, establish sharpness by an attaining sequence, or
derive the value of Planck's constant.

## Reproduce

Install Lean through elan. The toolchain is Lean 4.36.0. Lake pins
[C19Core](https://github.com/gpartin/C19Core/tree/256162ba4119650411258c4776638458ad21a481)
and its transitive dependencies. C19Workspace and LeanPool are unnecessary
to build the proofs.

```sh
lake exe cache get
python -X utf8 verify.py
```

The verifier builds the library and checks the compiled declarations in
every local proof module. Only the standard Lean axioms `propext`,
`Classical.choice` and `Quot.sound` are allowed. C19Workspace can also run
`python -X utf8 c19.py verify leanheisenbergderivation` at its registered pin.
