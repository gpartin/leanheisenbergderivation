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
* The Dirac plane-wave result at `3dea633b9ffa47e35a7635211b951ea493977ada`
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
