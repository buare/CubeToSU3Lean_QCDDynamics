# CubeToSU3: Symmetries of the Unit Cube {0,1}³ and SU(3)

A Lean 4 formalization of how the eight vertices of the unit cube {0,1}³,
read as fermionic occupation states, give a concrete and fully verified
construction of the Lie algebra su(3), the group SU(3), its representations,
and a lattice gauge structure.

> **Positioning.** All mathematical and physical results in this repository are
> known. The contribution is (1) the organization — a single concrete object,
> the unit cube, from which the SU(3) structure is read off — and (2) machine
> verification of the core chain in Lean 4 with Mathlib.

中文摘要：本專案以 Lean 4 形式化驗證「單位立方體 {0,1}³ 的八個頂點座標」如何具體生成
李代數 su(3)、李群 SU(3)、其表示論與格點規範結構。所有數學與物理結果皆為已知，
貢獻在於組織方式與形式化驗證。

**Proof outline / 證明綱領**: a guided reading of the whole proof in four parts (opening, development, turn, conclusion; 起承轉合), with a module dependency graph, the main theorems of every module, and the axiom audit, checked against commit 037cfbe.
- [English](docs/PROOF_OUTLINE.en.md)
- [繁體中文](docs/PROOF_OUTLINE.zh-TW.md)

**Aligning group theory with real physics / 群論與真實物理的對接 / 對齊**: a companion to the proof outline. It derives the Schrödinger equation, the Yang–Mills equation and the flavour mass matrix from mechanics, then shows how group theory reduces each to a few coefficients, and marks which steps are derived, assumed, fitted or input. The physical correspondence is a stated assumption, not a theorem.
- [English](docs/PHYSICS_ALIGNMENT.en.md)
- [繁體中文](docs/PHYSICS_ALIGNMENT.zh-TW.md)
- Word versions / Word 版: [English](docs/PHYSICS_ALIGNMENT.en.docx) · [繁體中文](docs/PHYSICS_ALIGNMENT.zh-TW.docx)

---

## The bridge: vertices are fermion states

Read each coordinate of a vertex as the occupation number of one fermionic mode
(r, g, b). The eight vertices then form a basis of the exterior algebra Λ*ℂ³,
and the coordinate sum is the particle number N. Since U(3) preserves N, the
layers are SU(3) representations:

| Coordinate sum | Vertices | Count | Representation |
|---|---|---|---|
| 0 | (0,0,0) | 1 | **1** |
| 1 | (1,0,0), (0,1,0), (0,0,1) | 3 | **3** |
| 2 | (0,1,1), (1,0,1), (1,1,0) | 3 | **3̄** |
| 3 | (1,1,1) | 1 | **1** (ε_rgb) |

The complement map x ↦ (1,1,1) − x is the Hodge dual Λᵏ → Λ³⁻ᵏ, i.e. charge
conjugation **3** ↔ **3̄**.

## Verified main line

```
cyclic difference D = P − P²  →  su(3)  →  SU(3)  →  representations / Clebsch–Gordan  →  gauge fields / Wilson action
```

Selected results (see the modules for exact statements):

| Result | Statement |
|---|---|
| Root chain | `[E_ij, E_jk] = E_ik` for distinct i, j, k |
| Real form | the six off-diagonal paths and two traceless diagonals close to ℝ⁸ ≅ su(3) |
| Exponential map | `exp : su(3) → SU(3)` is surjective |
| Adjoint action | `Ad g [X, Y] = [Ad g X, Ad g Y]` |
| Lattice holonomy | plaquette holonomy transforms by conjugation; its trace is gauge invariant |
| Flat control | a pure-gauge connection has trivial holonomy on every face |
| Non-flat example | with P (120° rotation about (1,1,1)) and S = diag(1,−1,−1), the holonomy has trace −1 |
| Symmetry breaking | `broken_mode_split`: a degenerate eigenvalue 3 splits linearly to 3 and 3 + 2e |
| Scale weight | `candidate_has_weight_two`: rejects a proposed dimensionful ratio (recorded in `Rejected.lean`) |

**Build status:** <!-- TODO: fill in --> XX modules, XXXX build jobs,
zero `sorry`, zero `native_decide`.

## Status of extensions

The following were computed in the project but are **not all part of the green
main line yet**:

| Item | Content | Status |
|---|---|---|
| Naive dynamics | dv/dt = Dv (ω = √3); one-loop running; group factors in β₀ = 11 − 2n_f/3 | computed, to be formalized |
| Algebra embedding | su(2)_L ⊕ u(1) ⊂ su(3)_L; Q = T₃ + βT₈ + X | computed, to be formalized |
| Chiral content | 6n_Q + 2n_L = 12; 15 Weyl fields per generation, all six anomalies vanish | computed, to be formalized |
| Symmetry breaking | SU(2) × U(1) → U(1)_EM from a triplet VEV | not yet done |
| 331 mass scales | f ≈ 3.626 TeV; M ≈ 1.985 / 1.146 TeV | under review |
| Yukawa / CKM | continuous parameters | external input |

## Scope and limitations

- The cube supplies the discrete skeleton (weights, roots, Weyl group).
  Real parameters and the exponential map are introduced separately.
- Higher representations (e.g. **27**) require tensor products of cubes.
- The form of the running equations and the group factors come from the
  framework; loop structure comes from quantum field theory. Confinement is
  outside the framework.
- A finite combinatorial structure can only produce dimensionless ratios;
  every dimensionful number requires at least one external scale.

## Axiom footprint

Every mathematical result in this project depends on exactly three axioms:

```text
propext, Classical.choice, Quot.sound
```

These are Lean's standard axioms; they are what Mathlib itself rests on.  In
particular the project contains

- no `sorry` and no `admit`,
- no `native_decide`, hence no `Lean.ofReduceBool` — every finite computation
  is run by the kernel, not by compiled code,
- and **no custom axiom inside any mathematical proof**.

Eleven `axiom` declarations do exist, in `PhysicsInputs.lean` (eight) and
`AnomalyLedger.lean` (three).  They record the external physical dictionary,
and no mathematical theorem uses any of them.  This is not a claim to be taken
on trust: run `lake env lean CubeToSU3/Check.lean` (or `lake env lean CheckAll.lean`)
and read the `#print axioms` output.

## Toolchain

- Lean `v4.16.0`
- Mathlib `v4.16.0`
- Exact dependency revisions are pinned in `lake-manifest.json`.

## Building

Requirements: Lean `v4.16.0` (pinned in `lean-toolchain`; `elan` installs it
automatically) and Mathlib `v4.16.0` at the revision pinned in
`lake-manifest.json`. The Lake project is the nested folder
`CubeToSU3Lean_QCDDynamics/` inside the repository, so `cd` into it first.

```bash
git clone https://github.com/buare/CubeToSU3Lean_QCDDynamics.git
cd CubeToSU3Lean_QCDDynamics/CubeToSU3Lean_QCDDynamics   # the Lake project
lake exe cache get   # download prebuilt Mathlib
lake build
lake env lean CubeToSU3/Check.lean   # axiom audit of headline results
lake env lean CheckAll.lean          # axiom audit of the newer modules
```

Do not certify a build by filtering for selected success lines. Read the full
output and first confirm that the command exit code is zero and no `error:`
line occurred.

## Checking axioms

Every main theorem depends only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). To check:

```lean
#print axioms <!-- TODO: theorem name -->
```

<!-- TODO: paste the actual #print axioms output here -->

## Repository layout

<!-- TODO: adjust to the actual file list -->

| Module | Content |
|---|---|
| `Cube.lean` | the unit cube, layers, complement map |
| `Core.lean` | cyclic permutation P, difference D |
| `CrossProduct.lean` | D v = v × n, D² = −3I + J |
| `CompactSU3Real.lean` | real form su(3), bracket |
| `WeylReal.lean` | Weyl group action preserving the bracket |
| `SU3Group.lean`, `SU3Global.lean` | the group SU(3), surjectivity of exp |
| `QCDKinematics.lean` | su3Bracket, structure constants |
| `GaugeTheory.lean` | adjoint action, gauge covariance, lattice holonomy |
| `Anomalies.lean` | anomaly conditions |
| `PhysicsInputs.lean` | explicitly labelled external inputs |
| `Rejected.lean` | rejected candidates and why |
| `Check.lean` | top-level checks |

## Module map

Modules added or extended since the first release (the table in
*Repository layout* above lists the original core):

| Module | Content |
|---|---|
| `QianKunAxis.lean`, `RootMatch.lean` | projection along the 乾-坤 diagonal; the six non-axis vertices, carried by `D`, are the six roots of `A₂` |
| `Weights.lean`, `WeightFlow.lean` | weight diagram of `3 ⊗ 3 ⊗ 3`; the naive flow `dv/dt = D v` on weights and roots |
| `SU3SpectralStage1.lean` … `SU3SpectralStage5.lean` | build the unitary spectral theorem (Cayley transform) that `SU3Surjectivity` used to assume, so `expSU3_surjective` is unconditional |
| `GaugeGlobal.lean`, `GaugeLocal.lean` | covariance of the field strength under constant gauge transformations; the Maurer–Cartan form of a local one |
| `LatticeGauge.lean`, `LatticeNonFlat.lean`, `WilsonAction.lean` | lattice gauge theory on the cube, a connection flat in no frame, and its Wilson action (`32` summed over the 24 corner terms; `8` counted once per face; if `ReverseInv` holds, corner sum = 4 × face sum in general). `ReverseInv` is the reversed-edge-carries-the-inverse condition, which `Connection` does not enforce |
| `HermitianCommutant.lean` | a `3 × 3` complex matrix is Hermitian and commutes with the cyclic shift `P` iff it is `a·1 + b·P + b̄·P²` for a unique pair `(a, b) ∈ ℝ × ℂ` (one real and one complex coefficient); `H = i·D` is `a = 0`, `b = i`; the Fourier mode `(1, ω, ω²)` has energy `a + bω + b̄ω²` (a mathematical statement, not a physical claim) |
| `CubeGeneratesSu3.lean` | the real Lie closure of `Q D Q⁻¹`, `Q B Q⁻¹` (`B = i(D² + 2·1)`, `Q` the four sign flips of determinant one) is all of `su(3)`; with `expSU3_surjective`, every element of `SU(3)` is `exp` of such an element; `exp(θD) = P` with `P(x,y,z) = (y,z,x)` |
| `AnomalyLedger.lean`, `DimensionlessComparison.lean` | anomaly arithmetic for the declared fermion table; dimensionless versus physically calibrated parameters |
| `CG/NonlinearColour.lean`, `CG/ColourFactors.lean` | colour structure of the three- and four-gluon vertices; `C_F`, `C_A`, `T_F` and the sign of `b₀` (integer arithmetic, Lean core only) |
| `CG/LatticeLaplacian.lean` | spectrum of the graph Laplacian of the cube `Q₃`, eigenvalues `0, 2, 4, 6` with multiplicities `1, 3, 3, 1` |
| `RGBridge.lean` | from the eight `Core` matrices to the one-loop running law: `C_A / T_F = 6`, `C_A / C_F = 9/4`, `3 β₀ = 33 − 2 n_f`, and linearity of `1/y` in the flow variable |
| `DaguaCube.lean` | 玄空大卦 and the 先天 circle as finite-geometry theorems on `(Z/2)³ × (Z/2)³`, Lean core only |
| `CubeS4.lean` | `⟨P, X⟩ ≅ A₄` and `⟨P, X, T⟩ ≅ S₄` as explicit isomorphisms on the four body diagonals, Lean core only |
| `WeylS4.lean` | The 24-element image of `WeylReal` ≅ `⟨P, X, T⟩` of `CubeS4` ≅ S₄: explicit group isomorphisms, via the action on the four body diagonals |
| `FlavourA4.lean` | the cube's `A₄ = ⟨P, X⟩` on a triplet: `3 ⊗ 3 = 1 ⊕ 1′ ⊕ 1″ ⊕ 3_s ⊕ 3_a` with each singlet once and the triplet twice, the only fully invariant mass term is `a₁b₁ + a₂b₂ + a₃b₃`, the triplet is irreducible; every `XT`-invariant mass matrix has `(0,1,1)` as an eigenvector, and `U_ω†(0,1,1)/√2` has squared moduli `(2/3, 1/6, 1/6)` (the TM1 column). Mathematics only; which mass state is `ν₁` and that the cube is the flavour group are inputs |
| `FlyingStar.lean` | 玄空飛星 boards as group elements, Lean core only: the flights form the dihedral group `D₉` (all symmetries of the 9-gon); the 216 actual 下卦 charts give 144 distinct pairs, not a subgroup of `D₉ × D₉` but generating all 324 elements; the count of star pairs is `9σ + 9δ − σδ`; the only moves shared with the cube's symmetries are the identity and 合十 = 錯卦; 替卦 is not a group move. Arrangement only, no claim about 風水 |
| `MesonNonet.lean` | `D` carries the six off-axis trigrams to twice the weights of the outer six mesons (`π^±, K^±, K⁰, K̄⁰`), and 合十 to antiparticle; the three central states do not match one to one. Lean core only; a correspondence of weights, not a physical claim |
| `RingNine.lean` | the 3-site ring spectra of `P + P²` and `D = P − P²` sit unchanged inside the 9-site ring, exactly at the modes `m = 0, ±3`; the other six modes vanish when the nine sites are grouped mod 3; exact arithmetic in `ℤ[ζ₉]`, Lean core only |
| `RootCycle.lean` | the three levels found only in the 9-site ring are the roots of `E³ − 3E + 1`; `E ↦ E² − 2` cycles them, `ℤ[E]` has exactly three unital ring endomorphisms, and they form the 3-cycle; uses `RingNine`, no Mathlib |
| `CheckAll.lean` | `#print axioms` for every theorem of the newer modules; run with `lake env lean CheckAll.lean` |

`CubeToSU3.lean` imports every shipped module except `CubeToSU3.Check` (it
imports the root) and the diagnostic `CubeToSU3.ProbeExp`.

## Exact claim boundary

### Machine checked

1. The original integer `D` is carried unchanged into the Gaussian lattice.
2. The full real vector space of anti-Hermitian traceless complex 3×3 matrices
   is linearly equivalent to eight real coordinates.
3. The commutator closes in this carrier.
4. Exponentials of its elements are special unitary.
5. The declared finite signed-permutation action preserves the bracket.
6. The specified anomaly and CKM tables satisfy the encoded integer claims.
7. `exp : su(3) → SU(3)` is surjective, **unconditionally**; the unitary
   spectral theorem needed for it is built here, not assumed.
8. The six non-axis vertices of the cube, carried by `D`, are the six roots of
   `A₂`, in the structural sense that each is the adjoint eigenvalue of the
   matching generator.
9. Gauge covariance of the field strength under constant gauge transformations,
   and the anti-Hermiticity of the Maurer–Cartan form under local ones.
10. On the cube as a lattice: plaquette holonomy is conjugated by gauge
    transformations, pure-gauge connections are flat, and there exists an
    explicit connection built from the cube's own symmetries that is flat in
    no frame.
11. The Wilson action of that connection is `32` when each face is counted
    at its four corners (`8` counted once per face), a gauge-invariant real
    number that no choice of frame can lower.

### Conditional or not yet formalised

1. `ℚ³ = ker D ⊕ im D` with dimensions `1+2`: Core proves the integral
   kernel/image/intersection facts, not this rational direct-sum theorem.
2. Identification of the hand-built signed-permutation group with a formal
   `A₂` root-system in Mathlib's sense.  `RootMatch.lean` proves the six
   vertices are the six roots and that the axis stabiliser acts as the Weyl
   group does; it does not connect to Mathlib's root-system API.
3. Tracelessness of the Maurer–Cartan form of a local gauge transformation.
   It follows from `det g = 1` by Jacobi's formula, and Mathlib `v4.16.0` has
   no derivative of the determinant at all — `Matrix.det` appears nowhere in
   `Mathlib/Analysis/Calculus/`.  Carried as an explicit hypothesis, in the
   same way `UnitarySpectralTheorem3` was carried before it was discharged.
4. Local (base-dependent) gauge covariance of the field strength.  The
   homogeneous part is `GaugeGlobal`; what remains is the cancellation of the
   inhomogeneous residue against the Maurer–Cartan term.
5. A smooth-manifold `LieGroup` instance for `SU(3)`.
6. The flavour alignment theorem connecting `[P₁,H_u]=[P₁,H_d]=0` to a
   block CKM matrix.
7. Experimental provenance and uncertainty modelling for every CKM bound.
8. An action functional and a variational derivation of the Yang–Mills
   equations.  The equations are currently written down as residuals, not
   derived from a spacetime-integrated action.

### Physical dictionary, not a theorem

- eight cube vertices `=` eight gluons;
- this candidate `SU(3)` `=` the physical colour group;
- Lorentz chirality, weak direction, particle assignments and 331 parameter
  `β`;
- measured couplings, masses and scale setting.

## QCD scope

`QCDKinematics.lean` remains the unit-normalised kinematic layer.
`QCDDynamics.lean` adds explicit `g_s`, colour--spin quark fields, Dirac and
Yang--Mills residual equations, and initial/boundary data.

The gauge modules have since supplied part of what that layer was missing.
`GaugeGlobal` proves covariance of the field strength under constant gauge
transformations, and `GaugeLocal` constructs the Maurer–Cartan form that the
local transformation law needs.  Local covariance itself is not yet proved.

What is still absent: a principal bundle, a Minkowski metric, Clifford
relations on the gamma matrices (`DiracEquation` currently accepts *any* four
matrices), a variational proof deriving the equations from a
spacetime-integrated action, Grassmann fields, gauge fixing and ghosts,
quantisation, renormalisation, confinement and hadron spectroscopy.

A note on why the continuum side stops where it does.  `Spacetime` is
`Fin 4 → ℝ`, which is contractible, and over a contractible base every
principal bundle is trivial — no construction there can produce a non-zero
Chern class.  Mathlib has no principal bundles and no characteristic classes,
so that route is closed.  The lattice route is not, which is why
`LatticeGauge` and `LatticeNonFlat` exist: on a lattice, holonomy is a finite
product of group elements and non-triviality is a decidable statement.

## Dimensionless-versus-physical gap

The comparison in `DimensionlessComparison.lean` makes the boundary exact.

1. The finite algebra supplies a dimensionless direction
   `adDVec : R^8 -> R^8` and unit-normalised commutator structure.
2. Multiplying the isolated homogeneous ODE by one nonzero `kappa` only sets
   the clock: `kappa^-1 • calibratedRHS kappa c = naiveRHS c`.
3. In QCD, `g_s` is not merely that clock. It changes the relative coefficient
   of `dA` and `[A,A]`:

   `F_g - F_1 = (g_s - 1) [A_mu,A_nu]`.

4. The PDG 2025 input `alpha_s(M_Z^2)=0.1180 +/- 0.0009` corresponds to
   `g_s(M_Z) ~= 1.2177`, not the hidden unit value.  The non-abelian amplitude
   coefficient is therefore about 21.8% above the toy normalisation at that
   reference scale.  This number is an inserted experimental calibration, not
   a theorem of the cube.
5. A unique physical solution additionally needs quark masses, gamma/metric
   conventions, sources or coupled quark currents, and initial/boundary data.
   Quantum predictions further need renormalisation and a state/observable
   prescription.

The scientifically correct workflow is therefore:

```text
finite structure → candidate su(3) → declared physical dictionary
                 → insert measured inputs → derive other observables
                 → compare with experiment → accept, constrain, or reject
```

This permits genuine interaction with experimental data without pretending
that a successful comparison retrospectively proves the physical dictionary.

## Citation

If you use this work, please cite it via the "Cite this repository" button
(generated from `CITATION.cff`) or the Zenodo DOI:
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.22878861.svg)](https://doi.org/10.5281/zenodo.22878861)

## License

Apache License 2.0. See `LICENSE`.
