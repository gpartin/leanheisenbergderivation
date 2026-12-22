# Derivation plan

## Question and scope

How tightly can a packet be concentrated in position and in a directional
readout built from the C19 spatial energy? Work at one instant. No vacuum,
rest state, cosmological density, timestep, or evolution of a prepared packet
is needed. Use an infinite lattice, finite support for packet sums and no
periodic position wrap. One lattice spacing and one unit of action are the
units of length and action. The operator is a proposed momentum readout.
Identifying a measured quantum momentum, a probability law, or a physical
value of Planck's constant would require separate evidence.

## Providers reviewed before proof work

C19Workspace at `6fc3c197935b39963fa6740c3b76369713df6025` pins
[C19Core](https://github.com/gpartin/C19Core/tree/256162ba4119650411258c4776638458ad21a481)
at `256162ba4119650411258c4776638458ad21a481`. Use the shared V3.7
(Paper 45 v40.5) research action, B = 1 and chi0 = 19. Import the action,
stationarity equations and infinite incident formulation from that pin.
Do not recast other historical actions as this one.

* Reuse `LeanDirac.substrateChiSpringBond`, `LeanEinstein.Stage1.incident_is_native`
  and `LeanEinstein.spring_empty_force_pair`. The last identity works for any
  three-component chi field. It identifies the spring contribution only.
  Keep the other potential terms separate. The finite-site
  `LeanEinstein.Stage1.equations_of_motion` is the reference for dynamics.
* Reuse `Stage1Native.scalarC19Laplacian`, `Stage1Native.SharedAction.infiniteGeometry`,
  `LeanDirac.c19_reverse_coord`, `c19_reverse_weight`,
  `c19_first_moment_zero` and `c19_second_moment_isotropic` from the same pin.
  Check the neighbor maps agree before using the stencil and incident APIs together.
* For Stages 1–4 the Dirac plane-wave result at `3dea633b9ffa47e35a7635211b951ea493977ada`
  has different hypotheses. Do not import a particle state or infer momentum
  measurement from its dispersion relation. Reuse the geometry directly.
  Mathlib is pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Stages and acceptance criteria

1. **Spatial response.** Isolate the two directed copies of the chi spring
   in the actual incident variation. For the positive scalar operator L
   (center minus neighbors), compute [X_j,L] and normalize it by its
   response to affine functions. Prove the factor 12, signs and all cross
   terms using the existing moments. Define P_j = -i [X_j,L]/12.
2. **Exact commutator.** Compute [X_a,P_b] on arbitrary fields. Retain the
   translated values, even on the diagonal. Check the constant-field response
   and a single-site packet. A single-site packet has zero position spread,
   so a universal positive lower bound at fixed spacing would be wrong.
3. **Packet inequality.** Prove symmetry by reversing bonds and reindexing
   the full sum. Apply Cauchy-Schwarz to centered operators for every normalized
   finitely supported complex packet. Express the lower bound by neighboring
   overlaps, without plane-wave or small-gradient hypotheses.
4. **Long wavelengths.** For each axis j write the normalized overlap as
   1 minus the sum of weighted squared neighbor differences along j divided
   by 24. Bound the loss by the full C19 difference energy. Prove that
   vanishing difference energy implies a limiting lower bound of 1/2 in
   lattice units. Give a nonempty example family. Do not claim equality for
   arbitrary packets or silently identify that limit with an SI calibration.

The mathematical comparison is the discrete uncertainty literature,
including [Fernández-Bertolin](https://arxiv.org/abs/1402.5016).
No external theorem about this particular C19 readout is assumed.

## Discovery and progress

The owner preflight covers 23 checkouts. The C19Core spatial remainder
bound applies to Fourier modes. This project instead needs a pointwise
operator identity and packet estimates. The public C19Core snapshot
`0bf8f898a7d44ce08b3eb03e52262fed489e6a40` was searched for prior work.
The compiled proofs use the workspace pin above. The finite-lattice
directional gap in LeanLorentzInvariance at
`94c3efda9308da76dadab1518737b65802139dff` is a reason to keep translations
explicit. The exterior tail, aligned mass shell and optical front tests
require histories or special preparations and do not supply the inequality.

Stages 1 and 2 passed. The source proves `spring_derivative`,
`response_affine`, `unit_slope_iff`, `commutator`, `constant_response`
and `spike_response`. Stage 3 starts by moving a lattice translation
across a finite-support inner product using its opposite direction.
The support of the translated packet must travel with the summation index.

## Stage 3–4 working plan and reuse audit

The HEIS-BOUND preflight for this work started at owner revision
`fcee16ad3e4e4235960da0917e9663638da2f634` with C19Workspace
`9d279bc01a37b62dc921368bac5083534bb66415`. Keep all pins above.
Use the existing `C19Heisenberg.commutator`, `second`, `response_formula`
and the C19 reverse-direction lemmas directly. Use Mathlib finite sums,
translation equivalences and `Real.sum_mul_le_sqrt_mul_sqrt`. Generalize
from pointwise fields to arbitrary normalized finite support on ℤ³.
Sum on a finite set containing that support and all its one-step translates.
Reindex via the infinite lattice, so no periodic seam or lost boundary term
is allowed. Center both operators, use symmetry to remove the means, then
bound the imaginary part. For Stage 4 expand the squared differences, use
the exact second moment, compare the directional energy with the sum over
all bonds, and exhibit normalized expanding cubes with a negligible boundary.

The local Lorentz packet results at
`94c3efda9308da76dadab1518737b65802139dff` assume a dispersion branch
and time history. The Dirac finite-field theorem at the pin above is a
Fourier reconstruction. Neither supplies a packet uncertainty inequality.
The Dirac Noether counterexamples at that pin rule out identifying the
squared norm with general mixed-frequency phase charge. The population
and carrier bounds in LeanDarkEnergyDerivation
`5784648612342c54cf701dff215f066fd07ae6b1` concern temporal or background
hypotheses and are not used here. The packet norm is mathematical.
No history, background selection or SI conversion enters this argument.

For the Stage 4 action check, reuse `LeanDirac.chi_bond_state_line_exact`,
`substrateChiSpringBond` and `infiniteC19Bond` at the C19Core pin above.
Isolate the exact even response to adding and subtracting a packet on
one χ component of any field pair. The centered *time* equations and
the zero-Ψ and rest-shell counterexamples concern different derivatives.
They cannot establish this spatial identity. Compare positive reciprocal
rescalings of position and momentum before passing to limits.

## HEIS-BOUND outcome

All four mathematical stages pass within the scope above. The original
source for Stages 1 and 2 is preserved in `Geometry.lean` and the library
root imports all modules. The C19Core revision and action are unchanged.

* **Stage 3** uses `packetOf` to construct a window for any finite support.
  `Packet.full_spreads` checks that the centered fields vanish outside it.
  `Packet.symmetric` reverses shifted summands on the whole lattice.
  `Packet.uncertainty` bounds the product from below using the magnitude
  of the overlap expectation. `Packet.heisenberg` evaluates that bound.
* **Stage 4** uses `Packet.exact_overlap`, `Packet.energy_bound` and
  `Packet.spring_eq` to connect the error to the native directed bonds.
  `bound_limit` proves that the bound tends to one half even if the chosen
  coordinate axis varies along the sequence. `continuum` gives an eventual
  lower bound simultaneously for the three axes. `limiting_spreads` covers
  convergent reciprocal rescalings. `cube_long_wave` and `cube_bound_limit`
  supply an explicit family and its limiting bound.

The existing `spike_response` control remains essential. At fixed lattice
spacing, the packet concentrated on one site has zero position spread.
The continuum statement requires smoothness in the precise sense of
vanishing normalized bond differences. It is a statement about a lower
bound, with no assertion that every product converges or attains it.

## Momentum identification · V3.7, free transverse vacuum

Working baseline f8339c10dcb33e900e5dec908e2bcab4749b5303.
Reuse C19Core 256162ba4119650411258c4776638458ad21a481
(cubic_character_neighbor, c19_reverse_coord, c19_reverse_weight)
with response_formula, unit_slope_iff and weight_sum. Derive the character
multiplier and check an axial finite-spacing obstruction.
Import LeanDiracDerivation 3dea633b9ffa47e35a7635211b951ea493977ada
(uniform_native_positive_axis_flux_eq_finite_c19,
finite_c19_current_remainder_bound, normalized_positive_frequency_density,
native_plane_wave_flux_is_dirac_current_plus_remainder,
finiteDiracField and finiteDiracSpatialDerivative). Public search also saw
04b9938dda. Use the workspace revision sharing the identical core.
Compare the same free mode and spin on the infinite lattice, in lattice
units, then test convergence after dividing by the long-wave scale.
Keep current identification on the positive-frequency branch because
canonical_noether_scope_is_positive_frequency_only excludes the unrestricted
claim. The aligned rest obstructions in LeanLorentzInvariance 94c3efda93
also caution against exact continuum kinematics at finite spacing.
No change to either native equation, time update, SI calibration or physical
particle identification.

### Comparison and scope

The C19 multiplier comes from applying the existing operator to a character.
The positive-frequency comparison uses the imported spectral current on the
same two-channel input. The full field bound retains all four components and
the evolution remainder. No changes to V3.7 or earlier proof statements.

Issue: Exact equality with the Dirac momentum at every wavelength fails.
Why it matters: Finite-spacing uncertainty uses the actual C19 operator.
Symptoms: At a four-site wavelength along any axis, its multiplier is 1 and
the spatial Dirac momentum in lattice units is π/2.
Expected symptoms: Universal equality would give π/2 on this same mode.
Root cause: The finite differences compare translated phases. Reversing the
bonds cancels cosines and leaves a sine, which agrees with its argument only
to leading order near zero.
Corrective action: Keep the finite-spacing correction and use the proved
scaled limit for the free Dirac identification. A measured momentum law for
localized electrons would require a further packet and measurement argument.

## Strengthening review v1.1.0

Baseline f79897250ee5803638298b65c9f8cc05cf4b6a5e and the same pinned
C19Core 256162ba4119650411258c4776638458ad21a481 and
LeanDiracDerivation 3dea633b9ffa47e35a7635211b951ea493977ada.
Import local_bond_identity, Packet.centered_identity and Packet.exact_overlap.
Use the native scalar transverse current for all inputs and constant
reference phases to resolve uniqueness. Generalize centered uncertainty
to one total four-component norm after coherent superposition using the
actual canonicalSpectralMomentumReadout. Keep the interference in
positive_packet_pointwise_native_density_is_not_dirac_density. The
periodic_integrated_positive_packet_charge_bridge only controls totals.
Prove optimality using binomial recurrence, summation by parts and C19
reflection. Infinite lattice, finite support, natural units. No dynamics
or detector assumption beyond the explicitly stated readout class.

### Acceptance and adversarial checks

5. Require the local flux on every field including reference phases. Determine
   the gain with a unit phase slope. Show why a phase-current identity alone
   leaves an imaginary diagonal ambiguity. No detector law follows.
6. For an arbitrary nonzero finitely supported four-component spinor include
   the complete stencil halo, apply one center and one normalization, and
   keep all interference before computing spreads. Use the actual spectral
   map for the mass-19 free branch. The envelope is an input at one instant.
7. Prove optimality on all three axes with a binomial recurrence, shift
   identities and reflection of the directed edges. Transfer to an arbitrary
   polarization of the free rest mode with a common envelope. This is
   optimality in the long-wave limit. A one-site spike retains zero position
   spread. No finite-spacing lower bound of one half is asserted.

Gate coverage is in Audit.lean. A passed snapshot theorem does not assert
that localization preserves a positive-frequency subspace, that the
envelope travels without deformation, or that Dirac density equals
pointwise native charge. The moment definition uses the spinor norm.
