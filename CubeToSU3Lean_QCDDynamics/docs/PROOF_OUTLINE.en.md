# CubeToSU3Lean_QCDDynamics Proof Outline

### From a Schrödinger form of the point group on the cube to SU(3)

> [繁體中文版](PROOF_OUTLINE.zh-TW.md) · English version
>
> This outline is checked against commit e433a3c. Every theorem name and file name in it was looked up in the source. This English version is a faithful translation of the Chinese one; theorem names, file names and commit references are identical in both.
>
> The whole text follows the author's motivation: start from the cube and try to put it into the Schrödinger form Hψ = Eψ. The four parts of the classical Chinese pattern 起承轉合 (qǐ chéng zhuǎn hé: opening, development, turn, conclusion) are four stretches of that road, and each part begins by saying "why this step".

## Overview

This outline describes a road from the cube to SU(3). In one sentence:

> **From the cube's cyclic rotation, build the three-level Hamiltonian H = iD, and from H build H² − 2I. Conjugate these two Hamiltonians by four of the cube's symmetries, turn them into anti-Hermitian generators and take the real Lie closure: the result is all of su(3), whose exponentials fill SU(3).**

| Part | What this step does | Lean theorems |
|---|---|---|
| **Motivation** | Projected onto a plane along the 乾坤 (Qian–Kun) axis, the cube is a regular hexagon with two points at the centre, which looks very much like the eightfold way of particle classification. So the question is: can the cube be put into the Schrödinger form Hψ = Eψ? | This step poses the question; it is not a theorem |
| **Opening (起)** | Take P, the cube's 120° turn about the Qian–Kun axis, and build D = P − P². D is the cross product with the vertex 坤 (−1, −1, −1); it sends 乾 and 坤 to zero, and the other six vertices to twice the six roots of A₂. | `D_eq_P_sub_P_sq`, `CubeInD.D_eq_crossMat_kun`, `CubeInD.cube_in_D` |
| **Development (承)** | H = iD is a concrete three-level system: the Qian–Kun axis has energy 0, and the other two levels are −√3 and +√3. Widen the question to all 3×3 traceless Hermitian matrices (multiplied by −i, these form su(3)), so su(3) becomes the target to generate; then establish that the exponential map from all of su(3) onto SU(3) is surjective, as the tool. | `CubeInDSpectrum.H_spectrum`, `expSU3_surjective` |
| **Turn (轉)** | The key step of the proof. From H build a second traceless Hermitian matrix H₂ = H² − 2I, which satisfies −iH₂ = B = i(D² + 2I). Conjugate D and B by the identity and the three half-turns about the coordinate axes; the real Lie closure of these eight matrices is all of su(3). With exp surjectivity, every element of SU(3) is the exponential of an element of this closure. | `CubeGeneratesSu3.cubeLieClosure_eq_su3`, `cube_generates_SU3` |
| **Conclusion (合)** | Use the resulting SU(3) as the link group of a lattice: put P⁻¹, S = diag(1, −1, −1) and I in the three directions, and get a non-flat connection that no change of gauge removes and whose Wilson action can be computed directly. This is an application of the group structure built before. | `cubeConn_not_flat`, `cubeConn_not_pureGauge`, `cubeConn_wilsonAction` |

The H₂ step is an algebraic rewrite: `D_squared` gives D² = −3I + J, so H² − 2I = −D² − 2I = I − J, and −i(I − J) = i(J − I) = B. In Lean the corresponding statement is `Bc_eq_I_smul` (B = i(D² + 2·1)); there is no separate theorem named for H₂.

In the body, the turn is split into four parts. Turns one to three confirm that the cube was inside su(3) all along: the evolution e^(θD) returns the cube rotation P, the six vertices are the roots of A₂, and the image of the full point group acting on su(3) is S₄. Turn four is the main theorem: starting from the cube, it generates all of su(3). The generation proof uses only four symmetries, the identity and the three half-turns about the coordinate axes; S₄ describes the action of the full point group, which is a separate fact.

What Lean proves is the mathematics of every step on this road. "The cube looks like the eightfold way" and "trying to put it into Hψ = Eψ" are the author's motivation, not physical claims; the README itself says the contribution is "the organization" plus "machine verification", and does not claim to derive new physics.

- **Subject**: `main` of this repo, commit e433a3c (adds `CubeGeneratesSu3`: the cube's symmetries conjugate D and B = i(J − 1), and the real Lie closure of these conjugates is all of su(3), see "turn four"; `LatticeGauge` gains the predicate `ReverseInv`, and `WilsonAction` adds the once-per-face normalization. Earlier milestones in the proof are `CubeInD`, `CubeInDSpectrum` and `CubeQubits`, added in 94547cf, and `WeylS4`, added in 037cfbe).
- **Size**: 68 .lean files under `CubeToSU3/` (including the 11 files in the `CG/` subfolder and the audit file `Check.lean`). The root file `CubeToSU3.lean` imports every module except `Check`; the diagnostic files `ProbeExp*.lean` in the root folder are not among them.
- **Toolchain**: Lean v4.16.0, Mathlib v4.16.0.
- **Audit files**: `CheckAll.lean` has 488 `#print axioms` lines (037cfbe adds 29 for `WeylS4`; 94547cf adds 13 for `CubeInD`, 12 for `CubeInDSpectrum` and 9 for `CubeQubits`; e433a3c adds 5 for `CubeGeneratesSu3` and 6 for the `LatticeGauge` and `WilsonAction` normalization; later additions are 15 for `HermitianCommutant`, 61 for `FlavourA4`, 94 for `FlyingStar`, 15 for `MesonNonet`, 28 for `RingNine` and 30 for `RootCycle`), `CubeToSU3/Check.lean` has another 119, and `CheckCG.lean` has 8.
- **Build status**: the project reports that `lake build` passes and that the audit output contains no `sorryAx` (see [`VERIFICATION.md`](../VERIFICATION.md)). Before pushing e433a3c, the author ran `lake build` and `CheckAll.lean` locally, and the new theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The later comment- and docs-only commit c69b802 was also rebuilt locally with the full `lake build` and `CheckAll.lean`, with no `sorryAx` in the audit output. On 2026-12-25, with `FlyingStar`, `MesonNonet`, `RingNine` and `RootCycle` added, the author reran the full `lake build` and `CheckAll.lean` locally: all 488 reports are present, with no `sorryAx`; the complete output is in [`checkall-2026-12-25.log`](../verification/checkall-2026-12-25.log). This outline was written from the source code; it was not rebuilt while writing.

The first thing a reader should know: **the original main line to SU(3) (from `Core` through `SU3Global` to exp surjectivity) does not import `Cube.lean`, but the cube is hidden in the definition of D**. That line uses only D, "a cycle on three points", and that D is, entry by entry, the matrix of the cross product with the cube vertex 坤 (−1, −1, −1) (`CubeInD.D_eq_crossMat_kun`), that is, D v = v × (1, 1, 1). So the cube is not a premise that line imports; it is written into D itself, and the files `QianKunAxis`, `RootMatch` and `CubeInD` prove this explicitly. The new generation theorem `CubeGeneratesSu3` ("turn four") is different: it imports `Cube.lean` indirectly, through `CubeInDSpectrum` → `CubeInD` → `RootMatch` → `QianKunAxis` (see Appendix A).

## Motivation

The author paraphrases Terence Tao's view: AI-made proofs often rely on brute-force search and end up merely "going through", while a human proof has a motivation and a starting point, so the reader knows why each step is taken. (This is the author's paraphrase of the gist, not a direct quotation.) Lean can check that every step holds, but it does not say why the argument goes this way. So this section records the author's starting point, and each of the four parts below also begins by saying where its step sits on this road.

The author's starting point was this: projected onto a plane along the 乾坤 axis, the cube becomes a hexagon with two points at the centre, which looks very much like the eightfold way of particle classification. So the cube's eight points are a clue that it has something to do with quantum mechanics. The first thing quantum mechanics brings to mind is Hψ = Eψ, so the aim became to put the cube into that form, and to generalise from there. The whole derivation follows from that aim:

1. **Find an operator with the cube inside it.** D = P − Pᵀ is, entry by entry, the cross product with the vertex 坤 (−1, −1, −1), that is, D v = v × (1, 1, 1) (`D_eq_crossMat_kun`, `D_eq_P_sub_transpose`).
2. **Give it the form of a Hamiltonian.** D is a real antisymmetric matrix, so H = iD is Hermitian; one can write Hψ = Eψ, and the time evolution is e^(−iHt) = e^(Dt) (`H_isHermitian`).
3. **Solve for the energy levels.** The 乾坤 axis (1, 1, 1) is the zero-energy state (`H_mulVec_axis`). The other two states are the Fourier modes of the cyclic shift, (1, ω, ω²) and (1, ω², ω) with ω = (−1 + i√3)/2, with energies −√3 and +√3 (`H_spectrum`); √3 is exactly the length of (1, 1, 1). D sends the cube's other six points into the plane perpendicular to the axis, onto twice the six roots of A₂ (`cube_in_D`), and they turn together about the axis under e^(Dt).
4. **Go on to su(3) and SU(3).** D alone is only one direction of su(3); to grow all of su(3), the cube's symmetries have to conjugate D and the B built from it ("turn four"). That is what the four parts below do.

### Another road, and open directions

The road above goes along the body diagonal (the 乾坤 axis). The cube carries other Schrödinger forms as well:

- **Three qubits: the vertices themselves as basis states** (proved). A trigram is three yao, so the cube's eight points are the eight basis states of three qubits. The adjacency matrix "flip one yao" is exactly X₁ + X₂ + X₃, with energies 3, 1, −1, −3, multiplicities 1, 3, 3, 1, and the Walsh vectors as eigenvectors (`CubeQubits.cube_three_qubits`, `energy_multiplicities`).
- **A free particle on the cube** (spectrum proved). The Laplacian of the cube graph has eigenvalues 0, 2, 4, 6 with multiplicities 1, 3, 3, 1 (`laplacian_eigen`, `spectrum_multiplicities` in `CG/LatticeLaplacian`). These values are exactly 3 minus the energies of the three-qubit road, and the eigenvectors are layered by the number of yang yao in the same way; the repo does not state this correspondence as a theorem.
- **Cross products with the three face axes** (open). The three matrices of the cross product with (1, 0, 0), (0, 1, 0), (0, 0, 1) generate so(3), which is a spin-1 system. The repo has not formalized this one yet.

This also suggests that other forms may be derivable on the cube and give other quantum systems; that is an open direction.

All of this is the author's motivation and mathematical correspondence: having the form of a Hamiltonian does not mean describing any real physical system.

## Opening (起): a cycle on three points

**Why this step.** To put the cube into Hψ = Eψ, one first needs an operator, and it has to carry the cube. The shadow of the eightfold way is the hexagon seen looking down the 乾坤 axis, and the most natural symmetry of a hexagon is the 120° turn about the axis, that is, P, the matrix that shifts the coordinates once. So the operator is built from P, and then one proves that the resulting D really is the cross product with a cube vertex.

The question is this: starting from a single 3×3 integer matrix as a seed, can one carry it step by step into su(3), SU(3) and a lattice gauge field, with every step checked by Lean? The seed is D = P − P².

P is the permutation matrix that sends coordinates (x, y, z) to (y, z, x), that is, a cycle on three points; three turns bring it back (`P_cubed`: P³ = I). D is "turn forward once" minus "turn forward twice" (`D_eq_P_sub_P_sq`). This difference has two good properties, both computed over the integers in `Core`:

- **D is the cross product with the (1, 1, 1) axis**: `D_is_cross` (in `CrossProduct`) proves that D acting on a vector v is v × (1, 1, 1); the other order differs by a sign. This axis is the cube's 乾坤 (Qian–Kun) diagonal. `CubeInD.D_eq_crossMat_kun` proves more directly that the matrix D is the cross-product matrix of the vertex 坤 (−1, −1, −1), and `D_eq_P_sub_transpose` proves D = P − Pᵀ.
- **The square of D is clean**: `D_squared` proves D² = −3I + J (J is the all-ones matrix), so on the plane perpendicular to the axis D acts like a 90° rotation scaled by √3.

The same layer has integer commutators such as the root chain [E₀₁, E₁₂] = E₀₂ (`E01_E12` and two others). `Core` uses only the Lean core and runs entirely by `decide`; the whole proof starts from these few lines of integer equations. The cube itself (the eight vertices {0, 1}³, i.e. the eight trigrams) is in `Cube`; the original exp-surjectivity chain to SU(3) does not import it (the new `CubeGeneratesSu3` imports it indirectly), but, as noted above, D itself is the cross product with a cube vertex.

## Development (承): putting D in su(3) and establishing exp from su(3) onto SU(3)

**Why this step.** With H = iD in hand, the next question is: what space do such Hamiltonians live in, and where do the time evolutions e^(Dt) they generate live? The 3×3 traceless anti-Hermitian matrices (multiplied by i, these are the traceless Hermitian Hamiltonians) form su(3), and the time evolutions form SU(3). So this part puts D in su(3), widens the target to all of su(3), and proves that exponentiating su(3) reaches every element of SU(3); "turn four" uses exactly this exp surjectivity.

The work of this part is to carry the same integer D upward unchanged, proving at each change of number system that "what was carried over is still the original". There are no new ideas here, only one layer of foundation after another.

1. **Integers to Gaussian integers** (`CompactSU3`). `Dg_eq_image_of_core_D` proves that the D in the Gaussian-integer lattice is exactly the image of the D in `Core`.
2. **To the reals, giving su(3)** (`CompactSU3Real`). `coeffLinearMap_injective` and `coeffLinearMap_surjective` together say that eight real coordinates correspond one-to-one with "3×3 anti-Hermitian, traceless complex matrices". `bracketR_mem` proves the commutator stays inside, so this is a Lie algebra. `integer_adD_scalar_extension` guarantees that ad D at the integer layer and at the real layer are the same operation.
3. **Exponentiate, giving SU(3)** (`SU3Group` → `SU3Global`). `exp_mem_SU3` proves that exponentiating an element of su(3) lands in SU(3).
4. **Conversely, every element of SU(3) is reached** (`SU3Surjectivity` → `SU3SpectralStage1`…`5`). `SU3Surjectivity` first proves exp is surjective under the assumption that "unitary matrices can be diagonalized"; the five Stage files prove this three-dimensional unitary spectral theorem themselves via the Cayley transform (`unitarySpectralTheorem3`), so `expSU3_surjective` becomes an unconditional theorem.
5. **Carry the cube's symmetries onto su(3)** (`Weyl` → `WeylReal`). The cube's 48 signed permutations act by conjugation on the Gaussian-integer lattice of su(3); `cubeActR_bracket` proves this preserves the bracket, and `cube_48_kernel_2_image_24` proves the kernel is exactly ±I and the image has exactly 24 elements. Which group these 24 form is answered in the "turn".

Up to this point, su(3) and SU(3) are built from textbook definitions, and the cube is just a set of symmetries acting on them.

## Turn (轉): all of su(3) grown from the cube

**Why this step.** The su(3) and SU(3) built in the "development" follow textbook definitions, and the cube is still only a set of symmetries outside them. The motivation says the eight points are a clue, so one has to go back and verify that the clue really is inside: does the Schrödinger evolution, run for some time, return to the cube's rotation? Are the six points of the eightfold-way shadow really the roots? What group does the cube's point group form when it acts on su(3)? The first three turns answer these three questions; the fourth is the key step of the whole proof: do the cube's symmetries, acting on D and on the B built from it, reach all of su(3)?

There are four turns. Each builds a bridge between "the cube" and "su(3)", two things that started out separate: the first three establish correspondences of rotations, roots and group actions, and the fourth proves that the real Lie closure of the generators built from the cube is all of su(3).

### Turn one: exponentiating D returns the cube rotation P

e^(θD) is the evolution e^(−iHθ) of the Hamiltonian H = iD over time θ. D was made from P, and `LinkFromD` → `ExpStage1` → `ExpStage2` proves that it also returns to P: `exp_theta_DmatM` proves exp(θ·DmatM) = PmatM with θ = 2π/(3√3). The signs, stated once: with P(x, y, z) = (y, z, x) (the matrix of `Cube.P`), D = P − P²; `LinkFromD`'s `DmatM` is −D (`Dc_eq_neg_DmatM`) and `LatticeNonFlat`'s `PmatM` is P⁻¹ = P² (`PmatM_eq_PcycC_sq`), so that theorem says exp(−θD) = P⁻¹, and `CubeGeneratesSu3.exp_theta_Dc` states the same fact as exp(θD) = P. This matches the two properties of the "opening": D is a 90° rotation about the Qian–Kun axis scaled by √3, so taking θ times it and exponentiating is exactly a 120° turn about the same axis. So the cube's symmetry P is generated by an element of su(3), and the link variables in the cyclic direction of the lattice can be given directly by e^(−θD) = P⁻¹; the non-flat field of the "conclusion" uses the half-turn S in its second direction, which is not an exponential of D.

### Turn two: the cube's six vertices are the six roots of A₂

- **Projection** (`QianKunAxis`): looking down the Qian–Kun diagonal, 乾 (Qian) and 坤 (Kun) fall to the origin (`proj_qian`, `proj_kun`), the other six trigrams sit equidistant in a regular hexagon (`hex_equidistant`), and P is the 120° turn about this axis (`rotP_order_three`).
- **Matching the roots** (`RootMatch`): `adjoint_eigenvalue_is_root` proves that these six vertices are exactly the eigenvalues of the corresponding generators in the adjoint representation, that is, the root system A₂ of SU(3).
- **Matching the weights** (`Weights`): `tensor_cube_decomposition` proves that the weights of 3 ⊗ 3 ⊗ 3 split as 10 + 8 + 8 + 1, and `octet_roots_eq_cube_roots` proves that the roots of the octet are the cube's roots.

### Turn three: the cube's symmetries act on su(3) as S₄

Step 5 of the "development" left a 24-element group. A separate file, `CubeS4`, proved ⟨P, X, T⟩ ≅ S₄ on the four body diagonals (X = diag(1, −1, −1), T swaps the last two coordinates). `WeylS4`, new in 037cfbe, joins these two facts into one:

1. **Cube symmetry → S₄**: `cubeDiag` is the action of the 48-element cube group on the four body diagonals. `cubeDiag_surjective` proves it hits all 24 permutations, and `cubeDiag_eq_one_iff` proves only ±I is sent to the identity, so `cubeSym_quot_mulEquiv_S4` gives the 48-element group modulo ±I ≅ S₄.
2. **Same kernel as the action on su(3)**: `ker_cubeDiag_eq_ker_weylAction` proves that the diagonal action and the action on su(3) both kill exactly ±I.
3. **Picking out ⟨P, X, T⟩**: `cubePXT` is the 24 symmetries with an even number of sign flips. `centralNeg_not_mem` proves −I is not among them, `closure_PXT_eq_cubePXT` proves it is exactly the subgroup generated by P, X, T, and `mem_cubePXT_iff_mem_G24` and `act_vtxList` prove that its action on vertices and diagonals agrees word for word with the tables in `CubeS4`.
4. **The three 24-element groups are one**: `cubePXT_mulEquiv_weylImage` gives ⟨P, X, T⟩ ≅ the 24-element image on su(3), `cubePXT_mulEquiv_S4` gives ⟨P, X, T⟩ ≅ S₄, and together `weylImage_mulEquiv_S4` says the image on su(3) is S₄; `weylImage_card` checks again that the count is 24, and `weyl_cube_S4_summary` gathers all of the above into one statement.

These are all explicitly written group isomorphisms and rely on no assumptions beyond the standard axioms. After the three turns, the cube is no longer an analogy off to the side: its rotation is generated by su(3), its vertices are the roots of su(3), and its symmetry group, acting on su(3), is exactly S₄.

### Turn four: the cube's symmetries generate all of su(3) (main theorem)

D alone is one direction of su(3). B = i(D² + 2·1) = i(J − 1) is built from D and commutes with it, so the Lie closure of D and B is only two-dimensional (`Dc_mul_Bc_comm`). In terms of Hamiltonians, D = −iH and B = −i(H² − 2I), so both come from the same H. `CubeGeneratesSu3` shows that the cube's own symmetries supply the rest. Take the four diagonal sign flips of determinant +1, Q = diag(q₁, q₂, q₃) (the identity and the three half-turns about the coordinate axes), conjugate first, then take the Lie closure: `cubeLieClosure_eq_su3` proves that the real Lie closure of the eight matrices Q D Q⁻¹ and Q B Q⁻¹ is all of su(3). The proof is constructive.

1. (Q X Q⁻¹)ᵢⱼ = qᵢqⱼXᵢⱼ, and the four flips satisfy q₁q₂q₃ = 1, so weighting Q X Q⁻¹ by qᵢqⱼ and averaging over the four flips keeps only the (i, j) and (j, i) entries.
2. On D this gives the three real antisymmetric directions Aᵢⱼ = Eᵢⱼ − Eⱼᵢ (up to a sign that is absorbed); on B it gives the three imaginary symmetric directions Bᵢⱼ = i(Eᵢⱼ + Eⱼᵢ).
3. [Aᵢⱼ, Bᵢⱼ] = 2i(Eᵢᵢ − Eⱼⱼ) gives the two traceless diagonal directions.

That is 3 + 3 + 2 = 8. Combined with the unconditional `expSU3_surjective`, `cube_generates_SU3` closes the chain from the cube to all of SU(3): every element of SU(3) is exp X for some X in the Lie closure of the cube conjugates. (Numerically, conjugating D alone by all 48 signed permutations spans only three dimensions; this remark is not formalized.)

## Conclusion (合): gathered into an SU(3) gauge field on the cube

**Why this step.** A single Hψ = Eψ describes a three-level system in one place. To let the whole cube take part, assign a time evolution, that is, an element of SU(3), to every edge; these are exactly the link variables of a lattice gauge field. At this point the cube has gone from the shadow of the eightfold way to a lattice carrying an SU(3) gauge field. This part is an application of the group structure obtained before, not part of the generation proof itself.

The conclusion is: the cube can serve as a lattice carrying an SU(3) gauge field, and there is a field, built from the cube's own symmetries, that no change of gauge can remove. Up to this step everything is a mathematical theorem; physics appears only at the end, in the form of a ledger.

### Gathered into a gauge field

- **Continuous gauge fields** (`GaugeTheory`, `QCDKinematics` → `QCDDynamics` → `GaugeGlobal` → `GaugeLocal`): `Ad_bracketR` proves the adjoint action preserves the bracket, `fieldStrength_gauge_covariant` proves the field strength is covariant under constant gauge transformations, and `mc_antiHermitian` proves the Maurer–Cartan form of a local gauge transformation is anti-Hermitian.
- **The cube as a lattice** (`LatticeGauge` → `LatticeNonFlat` → `WilsonAction`): `plaquette_gaugeAct` proves the plaquette holonomy is conjugated under gauge transformations, `trace_plaquette_gaugeAct` proves its trace is invariant, and `pureGauge_isFlat` proves a pure-gauge connection is flat everywhere.
- **A nontrivial field**: `cubeConn_not_flat` and `cubeConn_not_pureGauge` build a connection on the cube from P⁻¹ and S = diag(1, −1, −1) and prove it is not flat in any gauge; `cubeConn_wilsonAction` computes its Wilson action to be 32. Normalization: `wilsonAction` sums over the 8 vertices × 3 planes, that is, one term for each face based at each of its four corners; the standard once-per-face version is `wilsonActionFaces`, and for this field it is 8 (`cubeConn_wilsonActionFaces`), with the two faces in the (0,1) plane giving 4 each and the other four giving 0. If `ReverseInv` holds (the reversed edge carries the inverse), then the four corners of a face contribute the same, so "each face counted four times", i.e. corner sum = 4 × face sum, holds. This is a sufficient condition, not a necessary one: `Connection` stores both orientations of an edge separately and the type does not enforce this, and without it the four corners of a face need not agree, though they may happen to. For example, if only the reversed edge from vertex 1 in direction 0 carries P and every other edge carries I, the corner sum is 12 and the face sum is 0. The general factor-four theorem `wilsonAction_eq_four_mul_faces` takes `ReverseInv` as its hypothesis. `constConn` does not satisfy it (`cubeConn_not_reverseInv`), so its 32 and 8 are each computed directly, and 32 = 4 × 8 holds there without it; the orientation-consistent `orientedConn` does, and gives the same 8 and 32 (`orientedConn_wilsonActionFaces`, `orientedConn_wilsonAction`). In both versions the curvature comes from P⁻¹ and S not commuting. As for the link variables: the cyclic direction carries e^(−θD) (`PmatM` = P⁻¹, see "turn one"), and the second direction carries the cube half-turn S = diag(1, −1, −1). S is not an exponential of D: e^(tD) fixes the Qian–Kun axis, while S moves it.
- **Extensions toward physics** (`RGBridge`, `CG/*`, `DimensionlessComparison`): from the eight matrices of `Core` they compute C_A/T_F = 6, C_A/C_F = 9/4, 3β₀ = 33 − 2n_f. The one-loop coefficients 11/3 and 4/3 are used as inputs; the files themselves say they are not cube theorems.

### Which physical axioms are used

Every mathematical theorem depends only on Lean's three standard axioms `propext`, `Classical.choice`, `Quot.sound`, with no `sorry`. The project declares 11 `axiom`s:

- **The 8 in `PhysicsInputs`**: `pi_holonomy`, `flavor_dictionary`, `born_rule`, `p_wave_phase_space`, `chirality`, `color_factor`, `weak_direction`, `discretization`. Only the ledger theorem `physical_ledger` uses them, and it only joins them with "and"; their types are all opaque `Prop`s, from which no mathematical content can be derived.
- **The 3 in `AnomalyLedger`**: `family_dictionary`, `chirality_dictionary`, `center_phase_dictionary`; no theorem uses them.

The 488 `#print axioms` lines of `CheckAll.lean` are the machine check of this claim; the line-by-line detail is in Appendix C.

### The boundary of the claims

The README's "Exact claim boundary" sorts the claims into three kinds:

1. **11 machine-verified items**: carrying D into su(3), unconditional surjectivity of exp, the six vertices being the roots of A₂, gauge covariance, the non-flat connection on the cube and its Wilson action of 32 (8 counted once per face), and so on, listed item by item in Appendix C.
2. **8 conditional or not-yet-formalized items**: listed in the next section.
3. **Physical dictionary only, not theorems**: the cube's eight vertices = eight gluons, this SU(3) = the physical colour group, chirality and particle assignments, measured couplings and masses (for each, the provable mathematical core and the part that only experiment can test are set side by side in two columns in Appendix C). Every dimensionful number needs an external scale; for example g_s(M_Z) ≈ 1.2177 is a calibration value substituted in.

So the proof concludes with "a machine-verified mathematical structure, plus a written-out physical dictionary"; it does not claim to derive new physics from the cube.

### Testable predictions: the future value of this framework

Beyond the machine-verified mathematics, the project has written down in advance, in `notes/preregistration/`, a few values of neutrino mixing, together with what result would count as a refutation. This is the predictive part of the framework, and where its future value lies: these measurements test the mixing relations the framework adopts. Note that TM1 itself, and P3's θ₂₃ = 45° and δ = ±90°, already appear in the literature on TM1 with μ–τ reflection symmetry, so agreement with experiment can support these mixing relations but cannot by these values alone single out the cube framework.

| Prediction | Value | Waiting for | Source |
|---|---|---|---|
| P1: solar angle | sin²θ₁₂ = 0.3184 (band 0.3171–0.3196) | JUNO | `PREREGISTRATION_TM1.md` |
| P2: θ₂₃ versus δ | a curve; for example sin²θ₂₃ = 0.50 gives δ = 90° or 270°; within the current range of θ₂₃, CP must be violated | DUNE, Hyper-K | `PREREGISTRATION_TM1.md` |
| P3: maximal θ₂₃ and maximal CP violation | sin²θ₂₃ = 1/2, δ = 90° or 270° (which one is not predicted) | DUNE, Hyper-K | `PREREGISTRATION_TM1_v2.md` |

**What Lean proves and what it does not.**

- Lean proves the group theory behind them: `CubeS4` proves that the cube's ⟨P, X⟩ ≅ A₄ (`act_onto_A4`) and ⟨P, X, T⟩ ≅ S₄ (`act_onto_S4`), and `GA_sub` proves that T is not in ⟨P, X⟩.
- `FlavourA4` adds the representation theory the TM1 step uses, in the repo's basis (P(x, y, z) = (y, z, x), X = diag(1, −1, −1), XT(x, y, z) = (x, −z, −y), checked against the vertex tables of `CubeS4` by `P_eq_cube`, `X_eq_cube`, `XT_eq_cube`): 3 ⊗ 3 = 1 ⊕ 1′ ⊕ 1″ ⊕ 3_s ⊕ 3_a with each singlet once and the triplet twice (`tensor_decomposition`, `singletForm_iff`, `tripletMap_iff`), so the only fully invariant mass term is a₁b₁ + a₂b₂ + a₃b₃ (`invariant_form_iff`); every XT-invariant mass matrix has (0, 1, 1) as an eigenvector (`XT_invariant_eigen`), (0, 1, 1) spans the whole −1 eigenspace of XT (`XT_odd_iff`), and a unit vector along it, seen through U_ω = V/√3, has squared moduli (2/3, 1/6, 1/6) (`tm1_first_column`); relation (R1) is `tm1_sin_sq_theta12`. Two steps stay inputs: that the mass state along (0, 1, 1) is ν₁ (the TM1 choice), and that the charged-lepton mixing is U_ω (the residual symmetry ⟨P⟩).
- None of the three values is a Lean theorem. The TM1 column itself and relation (R1) are now Lean theorems (`FlavourA4`), but inserting the measured θ₁₃ to get 0.3184, and the θ₂₃–δ curve (R2), were done in the preregistration files with sympy symbolic computation and numerical checks. P3 adds a new assumption (rule R: in the cube's basis the neutrino mass matrix is real) and is computed by `wuxing_cp_sign.py`. "These modes are the physical flavours" is, in Lean, only the opaque axiom `flavor_dictionary`, from which no number follows.
- The `CG/Flavor.lean` cited by the preregistration (`tri_bimaximal` and other theorems) is not in this repo, so those orthogonality and tribimaximal-mixing theorems cannot currently be found in the repo.

**How to read an experimental result.** The criteria were written in the preregistration files in advance.

- **Refutation**: if the published 3σ interval for sin²θ₁₂ does not overlap [0.3171, 0.3196] at all (F1), or the published two-dimensional 3σ allowed region in (sin²θ₂₃, δ) does not meet the TM1 curve band at all (F2), TM1 is refuted, and P3 falls with it. If sin²θ₂₃ = 0.5 is excluded at 3σ, or the 3σ region contains neither (0.5, 90°) nor (0.5, 270°) (F3a, F3b), P3 is refuted. What this excludes is the P3 obtained from the whole hypothesis set "TM1 plus rule R"; the failure can be attributed to rule R only if TM1 and the other modelling assumptions are kept.
- **Agreement**: counts only as supporting evidence, not as confirmation. The preregistration says plainly that a single result can only let a prediction "survive"; deviations at 1σ or 2σ do not count as refutation either.
- **Erratum to the v1 F2 special case**: v1's F2 special case says that excluding |sin δ| ≥ 0.89 at 3σ anywhere in sin²θ₂₃ ∈ [0.30, 0.70] counts as a refutation. But with the file's own TM1 formula, sin²θ₁₃ = 0.02195 and sin²θ₂₃ = 0.30 give |sin δ| ≈ 0.28; |sin δ| ≥ 0.89 holds only for sin²θ₂₃ between about 0.40 and 0.60. The registration file is frozen and left unchanged; the erratum is in a separate file, [`ERRATUM_TM1_F2.md`](../notes/preregistration/ERRATUM_TM1_F2.md) (in Chinese, like the registration files). Use the two-dimensional curve-band criterion F2 above.

**Honest disclosure (from the preregistration files).** TM1 and μ–τ reflection symmetry are already in the literature (for example Albright and Rodejohann 2009); what is new here is only that they come from objects on the cube. P1 was chosen after seeing the data, from two candidates, TM1 and TM2, and the preregistration itself says it counts only as half a prediction; P2 is the core. P3 is not blind to existing data, only to DUNE, Hyper-K and the global fits after JUNO. The first JUNO result recorded at registration was sin²θ₁₂ = 0.3092 ± 0.0087, 1.1σ from P1; the preregistration estimates that if the central value stays at 0.309 and the error shrinks to about ±0.0016, F1 holds at more than 5σ, and that this is the earliest verdict possible.

These predictions use hypotheses outside Lean, so they do not change the claim boundary above: Lean verifies the group structure, and the predictions are the part built on it that is handed to experiment. The proton lifetime is also waiting for Hyper-K, but the notes say it cannot be registered before a scalar is chosen, so it is not a preregistered prediction.

## Unfinished and open parts

The largest gap is at the continuum field-theory end: local gauge covariance, deriving the Yang–Mills equations from an action, and quantization are not yet there. At the mathematical-skeleton end, only a few "connect to Mathlib" jobs remain.

### Conditional or not-yet-formalized items listed in the README

1. ℚ³ = ker D ⊕ im D (dimensions 1 + 2): `Core` proves only the integer version of the kernel, image and intersection, not the rational direct sum.
2. The hand-built group of signed permutations is not connected to the A₂ root system in Mathlib's sense; `RootMatch` proves the six vertices are the six roots, but does not use Mathlib's root-system API.
3. Tracelessness of the Maurer–Cartan form of a local gauge transformation: it needs Jacobi's formula, and Mathlib v4.16.0 has no derivative of the determinant, so it is currently carried as a hypothesis.
4. Local (point-dependent) gauge covariance of the field strength: the homogeneous part is in `GaugeGlobal`; what remains is the cancellation of the inhomogeneous remainder against the Maurer–Cartan term.
5. A smooth-manifold `LieGroup` instance for SU(3).
6. The flavour-alignment theorem connecting [P₁, H_u] = [P₁, H_d] = 0 to a block CKM matrix.
7. Experimental sources and error modelling for each CKM bound.
8. The action functional and the variational derivation: the Yang–Mills equations are currently written down as a "residual", not derived from an action integrated over spacetime.

### What is still missing at the QCD end (the README's QCD scope)

Principal bundles, the Minkowski metric, the Clifford relations of the γ matrices (`DiracEquation` currently accepts any four matrices; `Clifford` gives only one Euclidean example), the variational derivation, Grassmann fields, gauge fixing and ghosts, quantization, renormalization, confinement, the hadron spectrum. The README explains why the continuum end stops here: spacetime is taken as `Fin 4 → ℝ`, which is contractible, so every principal bundle on it is trivial, and Mathlib has no principal bundles or characteristic classes; so the project goes to the lattice instead, where "nontrivial" is a decidable finite statement.

### Gaps seen when reading the source

- **The two S₄ results are now joined (037cfbe)**: previously `WeylReal` only proved that the image on su(3) has 24 elements, and `CubeS4` separately proved ⟨P, X, T⟩ ≅ S₄, with neither importing the other. The new `WeylS4` imports both and proves that these two 24-element groups and S₄ are the same group (see "Turn").
- **The I Ching branch and the SU(3) main line are two structures**: `D_not_group_hom` proves that D breaks the group structure of (ℤ₂)³, and the description in `PhysicsInputs` calls them "two complete and disjoint structures on the same eight points". `DaguaCube` is still fully independent.
- **The README still has unfilled placeholders**: Build status, Building, Checking axioms, Repository layout and Citation still contain `TODO` (for example "XX modules, XXXX build jobs"). The "Status of extensions" table also still says "computed, to be formalized", although the group factors of β₀ (`RGBridge`) and 6n_Q + 2n_L = 12 (`AnomalyLedger.family_split_unique`) are already formalized.
- **Miscellany in the repo**: several `.zip` archives, `CubeToSU3.lean.bak` and build logs are also under version control; they do not affect the proof.

### Open questions in the notes (`notes/OPEN_ITEMS.md`)

- **Waiting for data (the predictive content of this framework)**: the preregistered sin²θ₁₂ = 0.3184 (waiting for JUNO), sin²θ₂₃ = 1/2 and δ = 90° or 270° (waiting for DUNE, Hyper-K). This is where the project's future value lies, and the part that experiment can refute; see "Testable predictions". The proton lifetime is also waiting for Hyper-K, but it cannot be registered before a scalar is chosen.
- **Needing new assumptions, not just more computation**: connecting 五行 (the five phases) or 大卦 (the large hexagram scheme) to observables (in the dictionary, 大卦 is reduced to the parity of six lines), why "the weight row" is kept, what breaks "leptons as the fourth colour", and so on.
- **Original files not found**: `Flavor.lean`, `Generations.lean` and `T_not_mem`, mentioned in the preregistration, are not in the repo.

## Appendix A: module dependency graph

```mermaid
flowchart TB
  subgraph MAIN["Main line: integer matrix D → su(3) → SU(3) → lattice gauge"]
    direction TB
    Core --> CompactSU3 --> CompactSU3Real --> SU3Group --> SU3Global
    Core --> CrossProduct
    Core --> WeightFlow
    Core --> RGBridge
    CompactSU3 --> Weyl --> WeylReal
    CompactSU3Real --> WeylReal
    SU3Global --> SU3Surjectivity --> SU3SpectralStages["SU3SpectralStage1…5"]
    SU3Global --> GaugeTheory --> GaugeGlobal
    SU3Global --> QCDKinematics --> QCDDynamics --> GaugeGlobal
    QCDDynamics --> Clifford
    QCDDynamics --> DimensionlessComparison
    GaugeGlobal --> GaugeLocal --> LatticeGauge --> LatticeNonFlat
    LatticeNonFlat --> WilsonAction
    LatticeNonFlat --> LinkFromD --> ExpStage1 --> ExpStage2
  end
  subgraph CUBE["Branches: built on Cube"]
    direction TB
    Cube --> QianKunAxis --> RootMatch --> Weights
    RootMatch --> CubeInD --> CubeInDSpectrum
    QianKunAxis --> AnomalyLedger
    Cube --> Hexagon
    Cube --> CubeQubits
    Cube --> ClosedWalks
    Cube --> Flavour
    Cube --> CubeFlavourNoGo
    Cube --> Rejected
    Cube --> YouNian --> YouNianGray --> Hexagram --> Hexagram64 --> JingFang
    YouNianGray --> YouNianThreeSystems
  end
  subgraph S4["S₄ link"]
    WeylS4
  end
  subgraph IND["Independent modules (import no other project file)"]
    CG["CG/* (11 files)"]
    DaguaCube
    CubeS4
    FlyingStar
    MesonNonet
    RingNine
    RootCycle
    Anomalies
    PhysicsInputs
  end
  Core --> Cube
  CrossProduct --> YouNian
  CrossProduct --> CubeInD
  LinkFromD --> CubeInDSpectrum
  CubeInDSpectrum --> CubeGeneratesSu3
  ExpStage2 --> CubeGeneratesSu3
  SU3SpectralStages --> CubeGeneratesSu3
  ClosedWalks --> Rejected
  Anomalies --> Rejected
  WeylReal --> WeylS4
  CubeS4 --> WeylS4
```

Arrows mean import (drawn from the `import` lines of each file at e433a3c). "Main line" is the chain leading to SU(3) and lattice gauge theory; the "branches" are all built on `Cube` and the main line does not use them, except that `CubeGeneratesSu3`, described below, reaches them through `CubeInDSpectrum`; the "independent modules" each stand alone. `WeylS4` connects to both `WeylReal` and `CubeS4`; this is where "turn three" proves the two 24-element groups are the same S₄. `CubeGeneratesSu3` connects the branch module `CubeInDSpectrum` with `ExpStage2` and `SU3SpectralStage5` of the main line; this is where "turn four" generates all of su(3) from the cube's symmetries.

## Appendix B: main theorems by module

Every theorem name below was looked up in the source. Each table follows the layers of the main line; within a layer the "role" is shared, so it is written in the subheading.

### Layer one: integer core (Lean core only)

| Module | Representative theorems | Plain statement |
| --- | --- | --- |
| `Core` | `D_squared`, `E01_E12`, `integral_kernel_image_structure` | D² = −3I + J; root chain [E₀₁, E₁₂] = E₀₂; the kernel of D is (a, a, a), the image is the vectors with coordinate sum zero, and the two meet only in zero |
| `Cube` | `P_cubed`, `D_eq_P_sub_P_sq`, `cube_index_zero` | P³ = I; D = P − P²; the kernel of the cube hopping operator is zero, so its "chiral index" is zero |
| `CrossProduct` | `D_is_cross`, `D_squared_from_cross` | Dv = v × (1, 1, 1), and the formula for D² can be rederived from the cross product |
| `WeightFlow` | `D_eq_P_sub_P2`, `D_weight_is_root_zhen` and five others, `petrie_period_six` | Treating D as a flow dv/dt = Dv on weights, D sends each weight to a root (one statement each for 震, 坎, 艮, 巽, 離, 兌) |
| `RGBridge` | `killing_eq_six_trace`, `CA_over_CF`, `beta0Times3_formula`, `asymptotic_freedom_iff`, `shear_inverse_linear` | Killing form = 6 × trace form; C_A/C_F = 9/4; 3β₀ = 33 − 2n_f; asymptotic freedom ⟺ n_f ≤ 16; under one-loop running, 1/y is linear in the flow parameter |

### Layers two and three: su(3) and SU(3) (Mathlib)

| Module | Representative theorems | Plain statement |
| --- | --- | --- |
| `CompactSU3` | `compactMatrix_mem_su3`, `Dg_eq_image_of_core_D`, `no_phi_is_lie_hom` | Builds a lattice of su(3) over the Gaussian integers; the integer D carries over unchanged; and proves that some seemingly natural correspondences are not Lie homomorphisms |
| `CompactSU3Real` | `coeffLinearMap_injective`, `coeffLinearMap_surjective`, `bracketR_mem`, `integer_adD_scalar_extension` | Eight real coordinates ≅ su(3); closed under the bracket; ad D agrees at the integer and real layers |
| `Weyl`, `WeylReal` | `cubeActR_bracket`, `actionKernel_eq`, `cube_48_kernel_2_image_24` | The cube's 48-element symmetry group acts on su(3) preserving the bracket; the kernel is {I, −I} and the image has 24 elements |
| `WeylS4` | `cubeDiag_surjective`, `cubeSym_quot_mulEquiv_S4`, `closure_PXT_eq_cubePXT`, `weylImage_mulEquiv_S4`, `weyl_cube_S4_summary` | The action of the cube's symmetries on the four body diagonals covers all of S₄ with kernel ±I; the 24-element image on su(3), ⟨P, X, T⟩ and S₄ are the same group (new in 037cfbe) |
| `SU3Group`, `SU3Global` | `exp_mem_SU3`, `continuous_expSU3`, `finrank_su3R` | exp sends su(3) into SU(3) and is continuous; su(3) is 8-dimensional |
| `SU3Surjectivity` | `expSU3_surjective_of_unitarySpectralTheorem3` | As long as 3×3 unitary matrices can be diagonalized, exp is surjective (conditional version) |
| `SU3SpectralStage1`…`5` | `cayley_isHermitian`, `cayley_recover`, `unitarySpectralTheorem3`, `expSU3_surjective` | Proves the spectral theorem for unitary matrices in-house via the Cayley transform; exp : su(3) → SU(3) is unconditionally surjective |

### The bridge between the cube and the main line: roots, weights, representations

| Module | Representative theorems | Plain statement |
| --- | --- | --- |
| `QianKunAxis` | `proj_kun`, `proj_qian`, `hex_equidistant`, `rotP_order_three`, `D_is_cross_with_axis` | Projecting along the Qian–Kun axis: 乾 and 坤 fall to the origin, the other six trigrams form a regular hexagon; P is the 120° turn about this axis |
| `RootMatch` | `adjoint_eigenvalue_is_root`, `rootOf_injective_off_axis`, `stabiliser_fixes_axis` | The six non-axis vertices are the adjoint eigenvalues of six generators, i.e. the six roots of A₂; the stabiliser of the axis acts like the Weyl group |
| `CubeInD` | `D_eq_crossMat_kun`, `D_eq_P_sub_transpose`, `D_vtx_eq_zero_iff`, `D_vtx_eq_two_rootOf`, `cube_in_D` | The main line's D is the cross-product matrix of the vertex 坤 (D v = v × (1, 1, 1)); it sends only 乾 and 坤 to zero and the other six vertices to twice the roots of A₂ |
| `CubeInDSpectrum` | `H_isHermitian`, `D_mulVec_cube_root`, `H_spectrum` | H = iD is Hermitian; the 乾坤 axis (1, 1, 1) has energy 0, the Fourier modes (1, ω, ω²) and (1, ω², ω) have energies −√3 and +√3 (a mathematical correspondence, not a physical claim) |
| `CubeQubits` | `A_eq_three_qubit_X`, `A_walsh_eigen`, `energy_multiplicities` | Vertices as basis states: the cube's adjacency matrix (flip one yao) = the three-qubit X₁ + X₂ + X₃, energies 3, 1, −1, −3 with multiplicities 1, 3, 3, 1 (a mathematical correspondence, not a physical claim) |
| `CubeGeneratesSu3` | `cubeLieClosure_eq_su3`, `cube_generates_SU3`, `exp_theta_Dc` | The real Lie closure of Q D Q⁻¹ and Q B Q⁻¹ (B = i(D² + 2·1), Q the four sign flips of determinant +1) is all of su(3); with `expSU3_surjective`, every element of SU(3) is exp of such an element; exp(θD) = P with P(x, y, z) = (y, z, x) |
| `Weights` | `tensor_cube_decomposition`, `octet_roots_eq_cube_roots` | The weights of 3 ⊗ 3 ⊗ 3 split as 10 + 8 + 8 + 1; the roots of the octet are the cube's roots |

### Gauge fields and QCD equations

| Module | Representative theorems | Plain statement |
| --- | --- | --- |
| `GaugeTheory` | `Ad_mul`, `Ad_bracketR` | The adjoint action is a homomorphism and preserves the bracket |
| `QCDKinematics` | `fieldStrength_mem_su3`, `yangMillsDensity_nonneg` | The field strength lies in su(3); the Yang–Mills density is non-negative (unit coupling) |
| `QCDDynamics` | `fieldStrengthG_sub_naive`, `yangMillsDensityG_nonneg` | With coupling g_s, the field strength differs from the unit-coupling version only by (g_s − 1)[A_μ, A_ν] |
| `Clifford` | `euclideanGamma_isClifford`, `isDiracProblem_euclideanGamma` | Gives one set of γ matrices satisfying the Euclidean Clifford relations |
| `DimensionlessComparison` | `recover_naiveRHS`, `gS_MZ_central_sq_gt_one`, `calibrated_fieldStrength_gap` | Multiplying by a constant only changes the clock; but g_s changes the relative coefficient of dA and [A, A], and with the PDG α_s substituted the gap is an exact identity |
| `GaugeGlobal` | `fieldStrength_gauge_covariant`, `fieldStrengthG_gauge_covariant` | The field strength is covariant under constant gauge transformations |
| `GaugeLocal` | `mc_antiHermitian`, `mc_mem` | The Maurer–Cartan form of a local gauge transformation is anti-Hermitian; the step of lying in su(3) carries a "traceless" hypothesis |

### The cube as a lattice

| Module | Representative theorems | Plain statement |
| --- | --- | --- |
| `LatticeGauge` | `plaquette_gaugeAct`, `trace_plaquette_gaugeAct`, `pureGauge_isFlat`, `isFlat_gaugeAct`, `gaugeAct_reverseInv` | Plaquette holonomy is conjugated under gauge transformations and its trace is invariant; a pure-gauge connection is flat; flatness is gauge invariant; `ReverseInv` (the reversed edge carries the inverse) is a predicate, not enforced by the type, and is preserved by gauge transformations |
| `LatticeNonFlat` | `cubeConn_not_flat`, `cubeConn_not_pureGauge`, `Prot_Sflip_ne` | The constant connection built from P⁻¹ and S = diag(1, −1, −1) is not flat, and is not pure gauge in any gauge |
| `WilsonAction` | `wilsonAction_gaugeAct`, `wilsonAction_of_flat`, `cubeConn_wilsonAction`, `wilsonAction_eq_four_mul_faces`, `cubeConn_wilsonActionFaces` | The Wilson action is gauge invariant and zero when flat; the action of the connection above = 32 summed over corners, = 8 counted once per face; in general, if `ReverseInv` holds then corner sum = 4 × face sum |
| `LinkFromD`, `ExpStage1`, `ExpStage2` | `DmatM_antiHermitian`, `DmatM_cube_eq`, `exp_theta_DmatM` | `DmatM` (= −D) is anti-Hermitian and `DmatM`³ = −3·`DmatM`; exp(θ·DmatM) = PmatM = P⁻¹, i.e. exp(θD) = P, with θ = 2π/(3√3) |

### Tests, rejections and ledgers (mostly built on `Cube`; `Anomalies` imports no other project file)

| Module | Representative theorems | Plain statement |
| --- | --- | --- |
| `Hexagon` | `hex_candidate_differs` | A dimensionless candidate value is 216 on the cube and 48 on the hexagon, so it belongs to the cube only |
| `ClosedWalks` | `kurtosis_is_seven_thirds`, `dimension_unique` | Counting closed walks gives kurtosis 7/3; the dimension recovered from it is uniquely 3 |
| `Flavour` | `every_admissible_matrix_is_nonblock`, `ckm_dataset_decisively_nonblock` | Every CKM magnitude matrix above the experimental lower bounds is not block diagonal |
| `CubeFlavourNoGo` | `S4_commutant_scalar`, `invariant_forces_degeneracy` | A mass matrix invariant under the cube's own S₄ (three-dimensional irreducible representation) can only be scalar, so all three generations have equal mass (no-go) |
| `Rejected` | `candidate_has_weight_two`, `chirality_from_phases_rejected`, `ledger_size` | Records rejected candidates and why, e.g. a dimensionful ratio has weight 2 and is not scale invariant |
| `Anomalies` | `all_anomalies_vanish`, `two_plus_one_forced` | All anomalies of the specified fermion table cancel; the anomaly conditions force "two families on one side, one on the other" |
| `AnomalyLedger` | `xQ_spectrum_unique`, `family_split_unique`, `anomalies_all_vanish`, `colour_vector_like`, `xCubed_by_family` | The spectrum of X_Q is forced to (−1/3, −1/3, 2/3); 2 + 1 is the only anomaly-free split; all six anomalies of the 15 fields are zero |

### The I Ching branch (built on `Cube`)

| Module | Representative theorems | Plain statement |
| --- | --- | --- |
| `YouNian` | `dy_is_xor`, `auspicious_subgroup`, `dyCycle_is_hamiltonian`, `D_not_group_hom` | The 遊年 (You Nian) table is the XOR multiplication table of (ℤ₂)³; the auspicious directions form an index-2 subgroup; the 遊年 star order is a Hamiltonian cycle on the cube; D breaks this group structure |
| `YouNianGray`, `YouNianThreeSystems` | `dyTable_eq_grayRank`, `phi_order_four`, `dimu_is_tianfu_reversed` | The 遊年 order is a Gray code; the three 遊年 systems are reversals or mirror images of each other |
| `Hexagram`, `Hexagram64` | `auspicious_hexagram_subgroup`, `thirtysix_palaces`, `degree_six` | The 32 auspicious hexagrams form an index-2 subgroup; 56 non-self-inverse hexagrams plus 8 self-inverse ones give 36 palaces |
| `JingFang` | `kernel_eq_pureHex`, `all64_covers`, `step_gui_hun` | 京房 (Jing Fang) eight palaces: the kernel of δ is exactly the eight pure hexagrams; the eight-palace arrangement passes through all 64 hexagrams exactly; the step from 遊魂 to 歸魂 changes three lines at once |

### Independent modules (import no other project file)

| Module | Representative theorems | Plain statement |
| --- | --- | --- |
| `CG/Convention`, `Fundamental` | `eps_cyclic`, `anti_is_3bar_offdiag`, `completeness` | Conventions for the ε tensor; the antisymmetric combination transforms as 3̄; complete decomposition of 3 ⊗ 3 |
| `CG/Baryon`, `Meson` | `completeness3`, `sing_invariant_offdiag`, `meson_completeness`, `oct_invariant` | 3 ⊗ 3 ⊗ 3 = 10 ⊕ 8_S ⊕ 8_A ⊕ 1; 3 ⊗ 3̄ = 8 ⊕ 1, the singlet is invariant |
| `CG/Gluons` | `no_ninth_gluon`, `gluon_completeness`, `colour_unbroken` | The identity matrix is not traceless, so there are only 8 gluons; colour symmetry is exactly unbroken |
| `CG/BCJ`, `NonlinearColour` | `jacobi`, `colour_structures_two`, `f3_identity_decouples`, `quartic_is_glued` | The Jacobi identity; the four-gluon colour factor is two three-gluon vertices glued together; the colour-singlet direction decouples from every gluon vertex |
| `CG/ColourFactors` | `fundamental_casimir`, `adjoint_casimir`, `b0_positive_iff` | Values of C_F, C_A, T_F; β₀ > 0 ⟺ n_f ≤ 16 |
| `CG/SpringRing`, `HuckelRing` | `broken_mode_split`, `degenerate_iff_beta_zero` | A ring of three springs: the degenerate eigenvalue 3 splits linearly under perturbation into 3 and 3 + 2e; the Hückel-ring analogue |
| `CG/LatticeLaplacian` | `laplacian_eigen`, `spectrum_multiplicities` | Laplacian eigenvalues of the cube graph Q₃ are 0, 2, 4, 6 with multiplicities 1, 3, 3, 1 |
| `DaguaCube` | `pub_matches`, `he_shi`, `yuan_parity`, `shells`, `circ_opposite`, `compl_exactly_512`, `xor_layers`, `zong_not_xor` | The hexagram cycle number = N(upper trigram XOR lower trigram) matches the published 分運 table on all 64 hexagrams; 合十; upper/lower 元 = parity; the subspaces complementary to the diagonal subgroup number exactly 512; only XOR with 乾 swaps the whole layers 3 and 3̄; the 綜 (reversed) hexagram is not an XOR |
| `CubeS4` | `respects_cuo`, `act_hom`, `act_injective`, `act_onto_S4`, `act_onto_A4`, `iso_summary` | Group action on the four body diagonals: ⟨P, X⟩ corresponds one-to-one with the 12 even permutations (≅ A₄), ⟨P, X, T⟩ with all 24 permutations (≅ S₄), without using any classification theorem for groups |
| `FlavourA4` | `tensor_decomposition`, `singletForm_iff`, `tripletMap_iff`, `commutant_PX`, `XT_invariant_eigen`, `tm1_first_column`, `flavour_step_summary` | 3 ⊗ 3 of the cube's A₄ splits as 1 ⊕ 1′ ⊕ 1″ ⊕ 3 ⊕ 3; every XT-invariant mass matrix has (0, 1, 1) as an eigenvector, and U_ω†(0, 1, 1)/√2 has squared moduli (2/3, 1/6, 1/6), the TM1 column (mathematics, not a physical claim) |
| `FlyingStar` | `nonagon_iff`, `xia_144`, `xia_not_closed`, `xia_generates`, `occ_formula`, `shared_only_two`, `keep_heshi`, `tau_not_move`, `ti_generates` | The 飛星 flights are exactly D₉; the 216 下卦 charts give 144 distinct pairs, not a subgroup but generating all 324 elements of D₉ × D₉; pair count = 9σ + 9δ − σδ; the only moves shared with the cube are the identity and 合十 (錯卦); the 替卦 star replacement is not a group move (arrangement only, no claim about 風水) |
| `MesonNonet` | `six`, `table_forced`, `heshi_is_anti`, `any_labels`, `center_mismatch` | D carries the six off-axis trigrams to twice the weights of the outer six mesons, and 合十 to antiparticle; the three central states do not match (a correspondence of weights, not a physical claim) |
| `RingNine` | `sum_lift`, `dif_lift`, `complete`, `coincide_sum`, `coincide_dif`, `others_vanish` | The 3-site spectra of P + P² and D = P − P² sit unchanged inside the 9-site ring, exactly at m = 0, ±3; the other six modes vanish when grouped mod 3 (mathematics, not a physical claim) |
| `RootCycle` | `root_step`, `s_mul`, `s_fixed`, `roots_three`, `aut_exact`, `pow_add` | The three levels found only in the 9-site ring are the roots of E³ − 3E + 1; E ↦ E² − 2 cycles them; ℤ[E] has exactly three unital ring endomorphisms, forming the 3-cycle |
| `PhysicsInputs` | `physical_ledger` | Gathers the 8 physical axioms into one ledger (next section) |

## Appendix C: axiom audit and claim-boundary detail

Every mathematical theorem depends only on Lean's three standard axioms `propext`, `Classical.choice`, `Quot.sound`; of the project's own 11 `axiom` declarations, only the single ledger theorem `physical_ledger` uses any, and it uses only 8 of them.

- **What is absent**: the source contains no live `sorry`, `admit` or `native_decide` (checked with grep; every occurrence is in a comment). The `ProbeExp*.lean` files in the root folder are debugging files, and the root file deliberately does not import them.
- **Parts using fewer axioms**: the files that use only the Lean core (`Core`, `RGBridge`, `CG/*`, `DaguaCube`, `CubeS4` and others) run entirely in the kernel via `decide` and `omega`. The description in `CheckAll.lean` says the CG layer uses at most `propext` and `Quot.sound`, and the description in `DaguaCube.lean` says it uses only `propext`.
- **Conditional theorems**: `mc_mem` carries "the Maurer–Cartan form is traceless" as a field of a structure (`G.traceless`); it is not an axiom, but it is not yet proved either.

### The 11 physical axioms

| Axiom | File | Content | Used by |
| --- | --- | --- | --- |
| `pi_holonomy` | `PhysicsInputs` | The holonomy of the chosen face is π (geometric quantization) | `physical_ledger` |
| `flavor_dictionary` | `PhysicsInputs` | The chosen modes correspond to physical flavours | `physical_ledger` |
| `born_rule` | `PhysicsInputs` | Probability = squared modulus of the amplitude | `physical_ledger` |
| `p_wave_phase_space` | `PhysicsInputs` | The relevant partial widths carry a p³ factor | `physical_ledger` |
| `chirality` | `PhysicsInputs` | Lorentz chirality exists, and the flavour triplet is placed in the left-handed fields (`cube_index_zero` proves it cannot be derived) | `physical_ledger` |
| `color_factor` | `PhysicsInputs` | The SU(3)_c colour factor is a separate input; the cube supplies only one A₂ | `physical_ledger` |
| `weak_direction` | `PhysicsInputs` | One of three equivalent A₁ subsystems is chosen as the weak direction (S₃ broken to ℤ₂) | `physical_ledger` |
| `discretization` | `PhysicsInputs` | From continuous rotations about the axis, 120° is chosen, i.e. the cube's eight corners are chosen | `physical_ledger` |
| `family_dictionary` | `AnomalyLedger` | The cube's three coordinate directions are read as three fermion families | none |
| `chirality_dictionary` | `AnomalyLedger` | The sign of Γ□ = P₂ − P₁ chooses 3_L or 3̄_L | none |
| `center_phase_dictionary` | `AnomalyLedger` | The relative phase of the two coinciding centres is kept as U(1)_X | none |

`physical_ledger` is only a ledger that joins the 8 axioms with "and", so that `#print axioms` lists them all at once; the axioms' types are all opaque `Prop`s, and no mathematical content can be derived from them. The 3 in `AnomalyLedger` are used by no theorem. 037cfbe also corrected the note at the top of `CheckAll.lean`: only `physical_ledger` depends on the 8 in `PhysicsInputs`, and the 3 in `AnomalyLedger` (11 declarations in total) should not appear in any line.

### The README's claim boundary

The README's "Exact claim boundary" sorts the claims into three kinds.

**Machine-verified (11 items)**

1. The original integer D carries over unchanged into the Gaussian-integer lattice.
2. The real vector space of 3×3 anti-Hermitian traceless complex matrices is linearly equivalent to eight real coordinates.
3. The commutator is closed in this space.
4. Its elements exponentiate to special unitary matrices.
5. The declared action of finite signed permutations preserves the bracket.
6. The specified anomaly table and CKM table satisfy the encoded integer claims.
7. exp : su(3) → SU(3) is unconditionally surjective; the unitary spectral theorem it needs is proved here, not assumed. The real Lie closure of the conjugates of D and i(J − 1) by the cube's four sign flips is all of su(3), so every element of SU(3) is the exponential of an element generated from the cube.
8. The cube's six non-axis vertices are the six roots of A₂, in the sense that each is an adjoint eigenvalue of the corresponding generator.
9. The field strength is covariant under constant gauge transformations; the Maurer–Cartan form of a local gauge transformation is anti-Hermitian.
10. With the cube as a lattice: holonomy is conjugated under gauge transformations, pure-gauge connections are flat, and there is a connection built from the cube's own symmetries that is not flat in any gauge.
11. The Wilson action of this connection is 32 when each face is counted at its four corners, that is 8 counted once per face; a gauge-invariant real number that no change of frame can lower.

**Conditional or not yet formalized (8 items)**: see "Unfinished and open parts" in the main text.

**Physical dictionary only, not theorems: the provable part and the part only experiment can test**

Each of the four physical-dictionary entries listed in the README splits into two halves: the left column is mathematics Lean has already proved; the right column is the correspondence "this mathematical object is that thing in reality", which only experiment can test.

| Provable mathematical core (proved in Lean) | Physical correspondence testable only by experiment |
| --- | --- |
| D sends the six non-axis vertices to the six roots of A₂, and these are exactly the adjoint eigenvalues of the corresponding generators (`RootMatch.adjoint_eigenvalue_is_root`); the two axis vertices 乾 and 坤 are sent to the zero vector, and the generator assigned to them is the zero matrix (`rootOf_axis`, `genOf`). `Weights` writes the weights of the octet as the six roots plus the zero weight twice (`tensor_cube_decomposition`, `octet_roots_eq_cube_roots`). No theorem assigns 乾 and 坤 each to a Cartan generator; only a comment in `LatticeGauge` says the Qian–Kun axis "picks out a Cartan direction". | **Eight vertices = eight gluons**: vertices are geometric points, gluons are particles in experiments, and equating the two is an interpretation. |
| `SU3` is defined in Lean directly as Mathlib's `specialUnitaryGroup (Fin 3) ℂ` (`SU3Group`); the su(3) built from D is an 8-dimensional real Lie algebra (`finrank_su3R`), and exponentiation covers all of SU(3) (`expSU3_surjective`). | **This SU(3) = nature's colour group**: this rests on experiment, e.g. hadrons are all colour singlets, and the number of colours 3 in the R ratio. `color_factor` in `PhysicsInputs` also states explicitly that the cube supplies only one A₂, and the colour group SU(3)_c is a separate input. |
| A conditional statement: given the candidate fermion content of a 331-type model, the five gauge anomalies and the gravitational anomaly all vanish (`Anomalies.all_anomalies_vanish`); the spectrum of X_Q is forced to (−1/3, −1/3, 2/3) (`xQ_spectrum_unique`); 6n_Q + 2n_L = 12 has only two solutions (`family_split_unique`). The converse direction is proved too: the index of the hopping operator on the cube is 0, and no phase can produce chirality (`Cube.cube_index_zero`). | **Lorentz chirality, the weak direction, particle assignments, the 331 model's β**: modelling choices. Chirality is put in by the `chirality` axiom; the weak direction by `weak_direction`, whose description says the three A₁ subsystems are geometrically equivalent and which one is chosen is not determined by the cube; particle assignments by `flavor_dictionary` and the three dictionary axioms of `AnomalyLedger`. `Anomalies` notes itself that anomaly cancellation only constrains chiral theories, so these theorems take the chiral input as a premise. |
| Relations between formulas: C_A/T_F = 6 (`RGBridge.CA_over_TF_eq`), 3β₀ = 33 − 2n_f (`beta0Times3_formula`), asymptotic freedom exactly when n_f ≤ 16 (`asymptotic_freedom_iff`); arithmetic after inputs are substituted, e.g. g_s(M_Z)² > 1 (`DimensionlessComparison.gS_MZ_central_sq_gt_one`). | **Measured couplings, masses, scale setting**: numbers such as α_s(M_Z) = 0.118 are experimental central values substituted in; dimensionful numbers need at least one external scale. |

The right column cannot, in principle, be proved in Lean: these are not mathematical statements but claims that mathematical objects correspond to the experimental world, and Lean can only prove relations between mathematical objects. The project handles them by declaring these correspondences as axioms of opaque type (the 8 in `PhysicsInputs` go only into the `physical_ledger` ledger, and the 3 in `AnomalyLedger` are used by no theorem), and by stating the line in the README's claim boundary; the left column is all machine-verified and depends only on Lean's three standard axioms.

The README also stresses that a finite combinatorial structure can only give dimensionless ratios, and every dimensionful number needs at least one external scale. In `DimensionlessComparison`, g_s(M_Z) ≈ 1.2177 is a substituted PDG calibration value, not a cube theorem.

Sources: the project [README](../README.md), [`CheckAll.lean`](../CheckAll.lean) and the module sources under [`CubeToSU3/`](../CubeToSU3/) (commit e433a3c).
