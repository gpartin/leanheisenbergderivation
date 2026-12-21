# LeanHeisenbergDerivation

How tightly can one C19 wave pattern be localized in both position and a
momentum-like reading? This study takes a single snapshot on the infinite
cubic lattice. It does not require a cosmological background or a simulation.

[Proof source](LeanHeisenbergDerivation.lean) · [Derivation plan](STAGES.md) · [Audit](Audit.lean)

| Stage | Result | Status |
| --- | --- | --- |
| 1 | χ spring variation, position response and unique unit-slope normalization in the specified class | Proved |
| 2 | Exact position–momentum commutator for all axis pairs, constant and single-site controls | Proved |
| 3 | Centered uncertainty inequality for normalized packets | Open |
| 4 | Long-wavelength lower bound of one half | Open |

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
