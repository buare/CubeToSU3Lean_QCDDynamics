# Aligning group theory with real physics

English · [繁體中文](PHYSICS_ALIGNMENT.zh-TW.md)

**Physical derivation and group theory: how the two lines meet.** The Schrödinger equation, the Yang–Mills equation and the flavour mass matrix are each derived from mechanics; we then look at how group theory reduces each of them to a few coefficients.

> This document is the repository version of the handout "Physics and group theory: two lines" (23 December 2026). Read it after the [proof outline](PROOF_OUTLINE.en.md). The outline says what Lean proves; this document says what those group-theoretic structures correspond to in real physics, and where the correspondence is only an assumption or a fit. It is a translation of the Chinese version, which has the same content.

## Preface: why split into two lines

Many students learning group theory see representations, characters and tensor-product decompositions without knowing what any of it has to do with "why a ball falls"; learning mechanics and quantum mechanics, they treat the equations as given from on high, without knowing what group theory is doing inside them. Both sides end up missed.

This handout takes the two apart and then joins them.

- **The physics line** answers "why things move the way they do". It starts from experimental facts and mechanical principles: Newton's laws, least action, the energy–frequency relation, the Lorentz force. It produces equations, and the equations contain dimensionful quantities: masses, charges, coupling strengths.
- **The group-theory line** answers "which expressions are allowed". It starts from symmetry: after a change of angle, of labels or of phase, physics looks the same. It contains no forces and no units; it only says which terms may appear and what ratios hold between them.
- **The junction**: every equation the physics line derives can in the end be written as "a few invariant structures, each times a coefficient".

```math
\mathcal{L} = c_1 I_1 + c_2 I_2 + \cdots + c_n I_n
```

Group theory decides which $`I_1,\dots,I_n`$ occur and how many there are; the physics line explains what each $`c_k`$ means (a mass, a hopping strength, a coupling constant); experiment fixes the values of the $`c_k`$. Once the coefficients are fixed, the constraints the model still places on observables are the predictions that can be tested.

People sometimes say group theory is a kind of Western mathematical and physical mysticism, and there is something to that: the group-theory line by itself does not touch forces or units, it only talks about "invariant under transformation". But for exactly that reason it does not produce numbers on its own. It is like a rule book that tells you which moves on the board are legal; the physics line is like the player who decides which moves are actually made, and how far. With only the rule book you never see a game; with only the game you never understand why some moves are never played. The two lines need each other, and this handout shows where they join.

The handout uses the labels of the author's earlier note DYNAMICS_STEP2 (not in this repository):

- [Derived] computed from the group and the equations alone.
- [Assumption] an extra condition, proposed in the literature or in the notes, not derived from the cube.
- [Fitted] a coefficient fixed from experimental values.
- [Input] an experimental value substituted directly.

The Lean theorem names below all come from files in this repository; the numbers and the "checked by script" checks come from the output of dynamics_step2.py, a script that is not in this repository. Statements tagged with a Lean theorem name are mathematics verified in Lean; other steps tagged [Derived] are hand calculations or script checks, not Lean theorems. The physical correspondence (that these cube objects are physical colour and flavour) is an explicitly stated assumption in the repository, not a theorem.

### Map of the two lines

| | Physics line | Group-theory line | Junction: coefficients |
|:--|:--|:--|:--|
| Energy levels | classical energy plus the de Broglie and Planck relations gives the Schrödinger equation, then discretised to a three-site ring | $`Z_3`$ cyclic symmetry, $`[H,P]=0`$ | $`H = a\,\mathbb{1} + bP + \overline{b} P^2`$, 3 real coefficients; the cube's $`H=i\cdot D`$ leaves 1 |
| Colour | the Lorentz force leads to minimal coupling and local phase invariance, then to Maxwell and Yang–Mills; quantum corrections give running | SU(3) gauge symmetry, gluons in the adjoint **8** | pure glue with $`\theta_{\mathrm{YM}} = 0`$ leaves 1 coupling $`g`$; the group factors in $`\beta_0`$ are pure numbers |
| Flavour | the mass term becomes a mass matrix; diagonalising it gives the mixing matrix and neutrino oscillation; the coefficients obey running ODEs | $`A_4`$, $`S_4`$ and the residual symmetries $`\langle P\rangle`$, $`\langle XT\rangle`$ | given $`\theta_{13}`$, the mixing angles keep 1 continuous freedom ($`\theta_{23}`$ and $`\delta`$ along a curve); masses need a chosen mass term |

## Chapter 1　Tools common to both lines

### 1A　Common tool of the physics line: the action and Euler–Lagrange

Almost every equation on the physics line starts the same way. Write the Lagrangian $`L = T - V`$ (kinetic minus potential energy), then require the action

```math
S = \int L(q, \dot q, t)\, dt
```

to be stationary on the true path, $`\delta S = 0`$. Varying the path slightly and integrating by parts gives the Euler–Lagrange equation:

```math
\frac{d}{dt}\frac{\partial L}{\partial \dot q} - \frac{\partial L}{\partial q} = 0
```

The simplest example is a spring. $`L = \tfrac12 m\dot x^2 - \tfrac12 k x^2`$ gives $`m\ddot x = -kx`$, which is Newton's second law plus Hooke's law. Here $`m`$ and $`k`$ are two dimensionful coefficients; the equation itself does not say how large they are, they must be measured.

For fields it is the same, with $`q(t)`$ replaced by a field $`\phi(x,t)`$ and $`L`$ by a Lagrangian density $`\mathcal{L}`$:

```math
\partial_\mu \frac{\partial \mathcal{L}}{\partial(\partial_\mu \phi)} - \frac{\partial \mathcal{L}}{\partial \phi} = 0
```

Another common form is the Hamiltonian $`H = p\dot q - L`$, where $`p = \partial L/\partial\dot q`$ is the canonical momentum. For the spring $`H = p^2/2m + kx^2/2`$, the total energy. Quantum mechanics starts from $`H`$.

### 1B　Common tool of the group-theory line: groups, representations, invariants

The group-theory line needs only four ideas.

1. **Group**: a set of transformations in which doing any two in succession is again one of the set, and each can be undone. For example the cycle of the three-site ring $`\lbrace 1, P, P^2 \rbrace`$: $`P`$ sends site 1 to site 2, site 2 to site 3 and site 3 back to site 1, $`P^3 = 1`$.
2. **Representation**: writing each group element as a matrix so that matrix multiplication follows the group multiplication. Writing $`P`$ as the 3×3 cyclic permutation matrix is a representation.
3. **Irreducible representation**: a representation that cannot be split into smaller parts that are each closed. These are the "elements" of group theory, like the chemical elements. The irreducible representations of $`Z_3`$ are three one-dimensional ones, on which $`P`$ acts as multiplication by $`1`$, $`\omega`$, $`\omega^2`$ respectively, where $`\omega = e^{2\pi i/3}`$.
4. **Invariant**: an expression unchanged under every transformation of the group. Lagrangians and Hamiltonians must be invariants, because physics should not change just because you changed the labels.

The key to counting coefficients is a corollary of Schur's lemma:

> A matrix that commutes with every element of the group can only be a number on each irreducible representation; if the same irreducible representation occurs $`n`$ times, there are $`n\times n`$ coefficients.

So "how many free coefficients does a Hamiltonian commuting with the group have" can be counted directly, without knowing any mechanics. This is what the group-theory line can do, and all it can do: count coefficients, fix shapes, fix ratios.

### 1C　The first junction: Noether's theorem

The earliest junction of the two lines is Noether's theorem: if the Lagrangian is invariant under a continuous transformation, there is a conserved quantity.

| Symmetry (group-theory line) | Conserved quantity (physics line) |
|:--|:--|
| time translation | energy |
| space translation | momentum |
| rotation SO(3) | angular momentum |
| global phase of the wave function U(1) | charge (probability) |

The group-theory line only says "there is a conserved quantity here"; its value, for example how much energy this ball has, must come from the physics line and from experiment.

### 1D　Worked example: the Gell-Mann–Okubo mass formula

Before the three equations, here is one example that goes through all three steps, because every later chapter follows the same pattern.

**Physics line.** If the u, d and s quarks had equal masses, the strong interaction would treat them alike, and the symmetry group would be flavour SU(3). In fact $`m_u \approx m_d \ll m_s`$. The quark mass term is $`\overline{q}\, \mathrm{diag}(m, m, m_s)\, q`$; split the diagonal matrix:

```math
\mathrm{diag}(m,m,m_s) = \frac{2m+m_s}{3}\,\mathbb{1} + \frac{m-m_s}{\sqrt3}\,\lambda_8,\qquad \lambda_8 = \frac{1}{\sqrt3}\,\mathrm{diag}(1,1,-2)
```

Physics tells us: the symmetry-breaking term points along $`\lambda_8`$, with size proportional to $`m - m_s`$.

**Group-theory line.** The Hamiltonian is $`H = H_0 + H_8`$, where $`H_0`$ is an SU(3) invariant and $`H_8`$ transforms like $`\lambda_8`$. Group theory (the Wigner–Eckart theorem) says that within one multiplet the expectation value of $`H_8`$ can only be

```math
M = a + bY + c\left[I(I+1) - \tfrac14 Y^2\right]
```

$`I`$ is isospin and $`Y`$ hypercharge. The group gives this shape; it cannot give the three coefficients $`a`$, $`b`$, $`c`$.

**Junction.** The baryon octet has four masses (N, Λ, Σ, Ξ) and three coefficients, leaving one relation [Derived]:

```math
2(M_N + M_\Xi) = 3M_\Lambda + M_\Sigma
```

The left side is $`2\times(939+1318) = 4514`$ MeV, the right side $`3\times1116 + 1193 = 4541`$ MeV, a difference of 0.6%. In the decuplet $`I = 1 + Y/2`$, so the bracket becomes $`2 + \tfrac32 Y`$, linear in $`Y`$, and the mass becomes $`M = a' + b'Y`$: Δ, Σ\*, Ξ\* and Ω must be equally spaced. The first three (1232, 1385, 1533 MeV) fix a spacing of about 150 MeV and predict $`\Omega^-`$ at about 1680 MeV; it was later measured at 1672 MeV.

The division of labour is clear: the physics line says "the s quark is heavier, and the breaking is along $`\lambda_8`$"; the group-theory line says "breaking along $`\lambda_8`$ can only take these three terms within a multiplet"; experiment fixes three coefficients, and what is left becomes a prediction.

## Chapter 2　The Schrödinger equation (energy levels)

### 2A　Physics line: from classical energy to the Schrödinger equation

**Step 1, classical energy.** A particle of mass $`m`$ in a potential $`V`$ has total energy

```math
E = \frac{p^2}{2m} + V(x)
```

**Step 2, two experimental facts.** The photoelectric effect gives the Planck–Einstein relation $`E = \hbar\omega`$; electron diffraction gives the de Broglie relation $`p = \hbar k`$. A particle with definite energy and momentum corresponds to a plane wave

```math
\psi(x,t) = e^{i(kx-\omega t)}
```

**Step 3, translate the energy relation into the language of waves.** Differentiate the plane wave:

```math
i\hbar\,\partial_t\psi = \hbar\omega\,\psi = E\,\psi,\qquad -i\hbar\,\partial_x\psi = \hbar k\,\psi = p\,\psi
```

So "energy" corresponds to the operator $`i\hbar\partial_t`$ and "momentum" to $`-i\hbar\partial_x`$. Replacing the classical energy relation by operators, unchanged, and letting it act on $`\psi`$ gives the Schrödinger equation:

```math
i\hbar\,\frac{\partial\psi}{\partial t} = -\frac{\hbar^2}{2m}\nabla^2\psi + V\psi \equiv \hat H\psi
```

This step is not a proof but a bold generalisation: plane waves satisfy it by construction; that a general $`\psi`$ satisfies it has to be tested by experiment (the hydrogen spectrum).

**Step 4, check that it contains Newtonian mechanics.** Write $`\psi`$ as amplitude and phase (the Madelung decomposition):

```math
\psi = \sqrt{\rho}\; e^{iS/\hbar}
```

Substituting into the Schrödinger equation and separating real and imaginary parts gives two equations:

```math
\partial_t \rho + \nabla\cdot\left(\rho\,\frac{\nabla S}{m}\right) = 0
```

```math
\partial_t S + \frac{|\nabla S|^2}{2m} + V + Q = 0,\qquad Q = -\frac{\hbar^2}{2m}\,\frac{\nabla^2\sqrt\rho}{\sqrt\rho}
```

The first is conservation of probability; the second is the Hamilton–Jacobi equation of classical mechanics with an extra "quantum potential" $`Q`$. Letting $`\hbar \to 0`$, $`Q`$ vanishes, and with velocity $`v = \nabla S/m`$ we recover $`m\dot v = -\nabla V`$. So the Schrödinger equation does not oppose Newton; Newton is its limit when $`\hbar`$ is small.

**Step 5, discretisation: the three-site ring.** Replace space by a row of sites with spacing $`a`$, $`\psi_n = \psi(na)`$. Approximate the second derivative by a difference:

```math
-\frac{\hbar^2}{2m}\,\psi''(na) \approx -t\,\left(\psi_{n+1} - 2\psi_n + \psi_{n-1}\right),\qquad t = \frac{\hbar^2}{2ma^2}
```

$`t`$ is called the hopping strength and measures how easily the electron hops from one site to the next. Arranging three sites in a ring (site 4 is site 1), the Schrödinger equation becomes three coupled first-order ODEs:

```math
i\hbar\,\dot\psi_n = \varepsilon_0\,\psi_n - t\left(e^{i\varphi}\psi_{n+1} + e^{-i\varphi}\psi_{n-1}\right),\qquad n = 1,2,3
```

$`\varepsilon_0`$ is the on-site energy (the $`2t`$ left by the difference plus the potential). Where does the phase $`\varphi`$ come from? If a magnetic flux $`\Phi`$ threads the ring, the wave function of a charged particle picks up a phase at every hop, $`3\varphi = q\Phi/\hbar`$ for the three hops round the ring (the Peierls phase). This is what a magnetic field looks like on a lattice; Chapter 3 shows that it is the same thing as "local phase invariance".

At this point the physics line has given a concrete equation with three physically meaningful quantities: $`\varepsilon_0`$, $`t`$, $`\varphi`$.

### 2B　Group-theory line: $`Z_3`$ cyclic symmetry

Three sites in a ring look the same after a 120° rotation. That symmetry is $`Z_3`$ = $`\lbrace 1, P, P^2 \rbrace`$:

```math
P = \begin{pmatrix} 0 & 1 & 0\\ 0 & 0 & 1\\ 1 & 0 & 0\end{pmatrix},\qquad (P\psi)_n = \psi_{n+1},\qquad P^3 = \mathbb 1
```

"The Hamiltonian has this symmetry" means $`[H, P] = 0`$. The group-theory line then does only two things.

**First, count the coefficients.** Under $`Z_3`$ the three-dimensional space splits into three one-dimensional irreducible representations, each occurring once. By Schur's lemma a matrix commuting with $`P`$ can only be a combination of $`\mathbb 1`$, $`P`$, $`P^2`$; requiring $`H`$ to be Hermitian as well (Lean: `HermitianCommutant.hermitian_commute_Pc_iff`, with uniqueness of the coefficients in `hermitian_commute_Pc_iff_existsUnique`):

```math
H = a\,\mathbb 1 + b\,P + \overline{b}\,P^2,\qquad a\in\mathbb R,\quad b\in\mathbb C
```

That is 3 real coefficients: $`a`$, $`\mathrm{Re}\,b`$, $`\mathrm{Im}\,b`$.

**Second, fix the eigenvectors.** Whatever $`a`$ and $`b`$ are, the eigenvectors of $`H`$ are always the three Fourier modes:

```math
v_0 = \tfrac{1}{\sqrt3}(1,1,1),\qquad v_1 = \tfrac{1}{\sqrt3}(1,\omega,\omega^2),\qquad v_2 = \tfrac{1}{\sqrt3}(1,\omega^2,\omega)
```

because they are exactly the eigenvectors of $`P`$, with eigenvalues $`1`$, $`\omega`$, $`\omega^2`$. Substituting gives the energy formula:

```math
E_k = a + b\,\omega^k + \overline{b}\,\omega^{-k} = a + 2|b|\cos\left(\arg b + \frac{2\pi k}{3}\right),\qquad k = 0,1,2
```

What happens with one more symmetry? If reflection or time-reversal symmetry is also required, $`b`$ must be real; then $`E_1 = E_2`$ and two levels are degenerate. The Hückel levels of the cyclopropenyl ring in chemistry are this case.

Note what the group-theory line says and does not say: it says which three vectors are the eigenvectors and what shape the energy formula has; it does not say what $`a`$ and $`b`$ are. Three coefficients for three levels: **the levels themselves predict nothing**.

### 2C　Junction: the physical meaning of the coefficients, and the cube's $`H = i\cdot D`$

Write the equation of 2A as a matrix and compare with 2B:

```math
H_{\text{phys}} = \varepsilon_0\,\mathbb 1 - t\,e^{i\varphi}\,P - t\,e^{-i\varphi}\,P^2
```

so

```math
a = \varepsilon_0,\qquad b = -t\,e^{i\varphi}
```

Group theory says "the shape is $`a + bP + \overline{b}P^2`$"; physics says "$`a`$ is the on-site energy, $`|b|`$ is the hopping strength $`\hbar^2/2ma^2`$, $`\arg b`$ is the flux phase". The two lines meet here: group theory leaves blanks, physics fills in the meaning, experiment fills in the numbers.

**The cube.** The repository's `CubeInD.lean` proves that D is the cross product with 乾 (Qian) $`=(1,1,1)`$: $`Dv = v \times \text{Qian}`$ (`D_mulVec_eq_cross_qian`). `H_spectrum` in `CubeInDSpectrum.lean` proves that $`H = i\cdot D`$ is Hermitian with eigenvalues $`0`$, $`\pm\sqrt3`$ and eigenvectors $`(1,1,1)`$, $`(1,\omega,\omega^2)`$, $`(1,\omega^2,\omega)`$ [Derived].

Writing D as a combination of $`P`$, $`D = P - P^2`$, so

```math
i\cdot D = i\,P - i\,P^2 = -\left(e^{-i\pi/2}\,P + e^{i\pi/2}\,P^{\dagger}\right)
```

that is, $`a = 0`$, $`b = i`$ (Lean: `H_eq_hermCirc`): a three-site ring with hopping strength $`t = 1`$ and phase $`\varphi = -\pi/2`$ per link. Substituting into the energy formula:

```math
E_0 = 2\cos\frac{\pi}{2} = 0,\qquad E_1 = 2\cos\frac{7\pi}{6} = -\sqrt3,\qquad E_2 = 2\cos\frac{11\pi}{6} = \sqrt3
```

the same as Lean proves. The zero-energy eigenvector $`(1,1,1)`$ is the Qian–Kun (乾–坤) axis, which D sends to zero. $`b`$ is purely imaginary, meaning time reversal is broken, so there is no degeneracy and the levels split to $`\pm\sqrt3`$.

Taking $`b`$ purely imaginary and $`a = 0`$ is the construction that picks out the cube's $`D`$, not a requirement of $`Z_3`$; $`Z_3`$ itself still allows a general complex $`b`$. This construction reduces the 3 coefficients to a single overall scale $`\varepsilon`$ ($`H = \varepsilon\, i\cdot D`$), with the result [Derived]:

```math
E_0 + E_1 + E_2 = 0,\qquad \frac{E_2 - E_0}{E_0 - E_1} = 1\quad\text{(equal spacing)}
```

The two carry different weight. Equal spacing comes from $`\arg b = \pi/2`$ and is a constraint that can be tested. The zero sum only reflects $`a = 0`$: $`D`$ is traceless and the energy origin sits at the mean of the three levels; experiments measure only energy differences, so it is not a prediction.

$`\varepsilon`$ itself needs one experimental input. Time evolution is $`\psi(t) = e^{\varepsilon D t/\hbar}\,\psi(0)`$, a rotation about the Qian–Kun axis with angular velocity $`\sqrt3\,\varepsilon/\hbar`$.

**Adding a breaking term.** Following GMO, add a term along $`\lambda_8`$, $`H = i\cdot D + \kappa\lambda_8`$:

| $`\kappa`$ | three levels | spacing ratio |
|:--|:--|:--|
| 0 | −1.732, 0, 1.732 | 1.000 |
| 0.5 | −1.810, 0.015, 1.795 | 0.976 |
| 1 | −2.047, 0.096, 1.950 | 0.865 |
| 2 | −2.843, 0.453, 2.390 | 0.588 |

Two coefficients ($`\varepsilon`$, $`\kappa`$) for two measurable energy differences leave no testable relation. $`\sum E = 0`$ still holds, but only because $`\lambda_8`$ and $`D`$ are both traceless, which is a choice of energy origin. The equal-spacing constraint is broken. This is exactly the GMO procedure: after adding a breaking term, check whether the independent coefficients can absorb every measurable quantity; what they cannot absorb is a testable relation.

**Current limits of this line.** $`0`$, $`\pm\sqrt3`$ are symmetric and equally spaced, unlike real quark or lepton masses (masses are positive and differ by several orders of magnitude). Reading the same circulant matrix as $`\sqrt{M}`$ is the Koide-type reading from the literature [Assumption K], but the cube's phase $`\pi/2`$ gives $`m_1/m_3 = 0.010`$, while the measured $`m_e/m_\tau = 0.00029`$: they do not match. A fitted phase $`\delta = 0.2223`$ [Fitted] is needed to match, and that $`\delta`$ is not given by the group.

**From the three-site ring to su(3): the second seed $`B`$.** Expanding $`b = x + iy`$, the general $`Z_3`$ Hamiltonian becomes

```math
H = a\,\mathbb 1 + x\,(P + P^\dagger) + y\; i(P - P^\dagger) = (a - x)\,\mathbb 1 + x\,J + y\,(i D)
```

where $`J`$ is the all-ones matrix, $`P + P^\dagger = J - \mathbb 1`$ and $`P - P^\dagger = D`$. Apart from the identity there are only two traceless directions: $`y`$ multiplies $`iD`$, the cube Hamiltonian above; $`x`$ multiplies $`J - \mathbb 1`$. Multiplying each of these Hermitian directions by $`i`$ to make them anti-Hermitian gives $`i\cdot iD = -D`$ and $`i(J - \mathbb 1) = B`$. The repository's `CubeGeneratesSu3.lean` uses exactly $`D`$ and $`B = i(D^2 + 2\cdot\mathbb 1) = i(J - \mathbb 1)`$ as its two seeds (`Bc_eq_I_smul`). $`D`$ and $`B`$ commute (`Dc_mul_Bc_comm`), so on their own they span only two dimensions; conjugating them by the cube's four diagonal sign matrices $`\mathrm{diag}(1,1,1)`$, $`\mathrm{diag}(1,-1,-1)`$, $`\mathrm{diag}(-1,1,-1)`$, $`\mathrm{diag}(-1,-1,1)`$, taking real linear combinations and adding two commutators gives all of su(3) (`cubeLieClosure_eq_su3`) [Derived]. So the su(3) used in Chapter 3 grows out of two matrices already met in this chapter: $`D`$ comes from the antisymmetric part of $`P`$, $`B`$ from its symmetric part.

## Chapter 3　The Yang–Mills equation (colour)

### 3A　Physics line: from the Lorentz force to Yang–Mills

**Step 1, the Lorentz force is an experimental fact.** A charged particle in an electromagnetic field feels $`m\ddot{\mathbf x} = q(\mathbf E + \mathbf v\times\mathbf B)`$. In terms of potentials, $`\mathbf E = -\nabla\phi - \partial_t\mathbf A`$, $`\mathbf B = \nabla\times\mathbf A`$.

**Step 2, find the Lagrangian that produces it.** Try

```math
L = \tfrac12 m\,\mathbf v^2 - q\phi + q\,\mathbf v\cdot\mathbf A
```

In the Euler–Lagrange equation the left side is $`\dfrac{d}{dt}(m\mathbf v + q\mathbf A)`$ and the right side $`-q\nabla\phi + q\nabla(\mathbf v\cdot\mathbf A)`$; rearranged, this is exactly the Lorentz force. The canonical momentum becomes $`\mathbf p = m\mathbf v + q\mathbf A`$, and the Hamiltonian is

```math
H = \frac{(\mathbf p - q\mathbf A)^2}{2m} + q\phi
```

This "replace $`\mathbf p`$ by $`\mathbf p - q\mathbf A`$" is called minimal coupling. It is not an assumption; the Lorentz force forces it.

**Step 3, after quantisation a phase freedom appears.** Substitute $`\mathbf p \to -i\hbar\nabla`$ into the Schrödinger equation of Chapter 2:

```math
i\hbar\,\partial_t\psi = \frac{1}{2m}\left(-i\hbar\nabla - q\mathbf A\right)^2\psi + q\phi\,\psi
```

This equation has a special property: doing simultaneously

```math
\psi \to e^{iq\chi(x,t)/\hbar}\,\psi,\qquad \mathbf A \to \mathbf A + \nabla\chi,\qquad \phi \to \phi - \partial_t\chi
```

leaves the equation completely unchanged, and $`\mathbf E`$, $`\mathbf B`$ too. The phase at each point can be rotated independently (a local phase), as long as the potentials compensate. The Peierls phase of the three-site ring in Chapter 2 is this same thing on a lattice.

**Step 4, the electromagnetic field's own equation.** Combine $`\phi`$ and $`\mathbf A`$ into the four-vector $`A_\mu`$, with field strength $`F_{\mu\nu} = \partial_\mu A_\nu - \partial_\nu A_\mu`$ (its components are $`\mathbf E`$ and $`\mathbf B`$). The simplest field Lagrangian invariant under local phase transformations is

```math
\mathcal L = -\tfrac14 F_{\mu\nu}F^{\mu\nu} - j_\mu A^\mu
```

Euler–Lagrange in $`A_\nu`$ gives $`\partial_\mu F^{\mu\nu} = j^\nu`$, Gauss's law and the Ampère–Maxwell law among Maxwell's equations; the other two hold automatically from the definition of $`F`$.

**Step 5, quarks come in three "colours".** Three experimental facts require quarks to carry an extra three-valued internal degree of freedom: $`\Delta^{++}`$ consists of three u quarks with the same spin, which without colour would violate the Pauli exclusion principle; the measured ratio $`R`$ of hadron production in electron–positron collisions needs a factor of 3; the $`\pi^0 \to \gamma\gamma`$ decay rate also needs a factor of 3. So the quark wave function has three components, $`\psi = (\psi_r, \psi_g, \psi_b)`$.

**Step 6, generalise the local phase to a local 3×3 rotation.** The electromagnetic phase $`e^{i\alpha(x)}`$ is a number. Now each point may carry its own 3×3 unitary matrix $`U(x)`$. Following Step 3, keeping the equations unchanged requires introducing eight fields $`A^a_\mu`$ ($`a = 1,\dots,8`$) and the covariant derivative

```math
D_\mu = \partial_\mu - i g\, A^a_\mu T^a
```

$`T^a`$ are the 3×3 generators. The difference is that matrices do not commute, so the field strength gains a nonlinear term:

```math
F^a_{\mu\nu} = \partial_\mu A^a_\nu - \partial_\nu A^a_\mu + g\,f^{abc}A^b_\mu A^c_\nu
```

The Lagrangian is

```math
\mathcal L_{\text{QCD}} = -\tfrac14 F^a_{\mu\nu}F^{a\,\mu\nu} + \sum_q \overline{\psi}_q\left(i\gamma^\mu D_\mu - m_q\right)\psi_q
```

Here $`\gamma^\mu`$ are the Dirac matrices, $`\overline{\psi} = \psi^\dagger\gamma^0`$, $`f^{abc}`$ are the structure constants of SU(3) (defined in 3B), and $`q`$ runs over the six quarks.

Euler–Lagrange in $`A^a_\nu`$ and $`\overline{\psi}`$ gives the Yang–Mills equation and the Dirac equation:

```math
\left(D_\mu F^{\mu\nu}\right)^a = \partial_\mu F^{a\,\mu\nu} + g\,f^{abc}A^b_\mu F^{c\,\mu\nu} = -g\,\overline{\psi}\gamma^\nu T^a\psi
```

```math
\left(i\gamma^\mu D_\mu - m_q\right)\psi_q = 0
```

The minus sign on the right holds in the convention $`D = \partial - igA`$ with metric $`(+,-,-,-)`$ [Derived, checked by script with sympy]; with $`D = \partial + igA`$ the sign flips and the physics is unchanged. The $`f^{abc}`$ term is absent from Maxwell's equations: gluons themselves carry colour and interact with themselves, so the equation is a nonlinear PDE.

**Step 7, quantum corrections make the coupling run with energy.** In the vacuum, virtual particle pairs are constantly created and annihilated. Quark pairs screen colour charge like a dielectric, while gluons do the opposite and make colour charge look stronger far away. As a result the coupling strength $`\alpha_s = g^2/4\pi`$ changes with the energy scale $`\mu`$ at which it is measured, obeying an ODE:

```math
\frac{d\alpha_s}{d\ln\mu^2} = -\frac{\beta_0}{4\pi}\,\alpha_s^2 - \frac{\beta_1}{16\pi^2}\,\alpha_s^3,\qquad \beta_0 = 11 - \tfrac23\, n_f
```

Keeping one loop only, it can be solved directly:

```math
\alpha_s(\mu) = \frac{\alpha_s(\mu_0)}{1 + \dfrac{\beta_0\,\alpha_s(\mu_0)}{4\pi}\,\ln\dfrac{\mu^2}{\mu_0^2}}
```

As long as the number of quark flavours $`n_f \le 16`$, $`\beta_0 > 0`$ and the coupling gets weaker at higher energy: this is asymptotic freedom.

### 3B　Group-theory line: SU(3) gauge symmetry

**Group and representations.** The symmetry group is SU(3): 3×3 unitary matrices of determinant 1. Quarks are in the fundamental **3**, gluons in the adjoint **8** ($`8 = 3^2 - 1`$, one per generator). The structure constants $`f^{abc}`$ are defined by $`[T^a, T^b] = i f^{abc}T^c`$ and are pure group data.

**List all invariant terms.** Requiring local SU(3) invariance, Lorentz invariance and mass dimension at most 4 (renormalisability), only four kinds of term can be written:

| Invariant term | Meaning | Coefficient |
|:--|:--|:--|
| $`F^a_{\mu\nu}F^{a\,\mu\nu}`$ | gluon kinetic term | $`1/g^2`$ (in the rescaled form, see below) |
| $`\overline{\psi}_q\, i\gamma^\mu D_\mu\psi_q`$ | quark kinetic term and coupling | normalisation, no new coefficient |
| $`\overline{\psi}_q\psi_q`$ | quark mass | six $`m_q`$ |
| $`F^a_{\mu\nu}\tilde F^{a\,\mu\nu}`$ | θ term ($`\tilde F^{a\,\mu\nu} = \tfrac12\epsilon^{\mu\nu\rho\sigma}F^a_{\rho\sigma}`$ is the dual field strength) | $`\overline{\theta}`$ (experimentally below $`10^{-10}`$) |

**Converting between the two forms.** 3A puts $`g`$ in $`D_\mu`$ and $`F^a_{\mu\nu}`$, with $`-\tfrac14`$ in front of the kinetic term. Rescaling the field to $`A'^a_\mu = g A^a_\mu`$, the covariant derivative becomes $`D_\mu = \partial_\mu - i A'^a_\mu T^a`$, the field strength $`F'^a_{\mu\nu} = g F^a_{\mu\nu}`$ no longer contains $`g`$, and the kinetic term becomes $`-\tfrac{1}{4g^2}F'^a_{\mu\nu}F'^{a\,\mu\nu}`$. The coefficient $`1/g^2`$ in the table refers to this form; the two forms describe the same theory.

Group theory also says what cannot be written: a gluon mass term $`A^a_\mu A^{a\,\mu}`$ is not gauge invariant, so gluons are massless. This is a "prohibition" from the group-theory line that the physics line cannot derive.

**Counting coefficients.** Full QCD has 8 coefficients: $`g`$, six quark masses, $`\overline{\theta}`$. Pure glue has two, $`g`$ and $`\theta_{\mathrm{YM}}`$; with $`\theta_{\mathrm{YM}} = 0`$ only the coupling $`g`$ is left.

**Pure numbers from the group.** The relative strengths of the three-gluon and four-gluon vertices are fixed by $`f^{abc}`$; the colour factors are $`C_F = 4/3`$ (Casimir of the fundamental), $`C_A = 3`$ (adjoint) and $`T_F = 1/2`$.

### 3C　Junction: coefficients, the cube's Wilson action, the value of $`\alpha_s`$

**$`\beta_0`$ is a joint product of the two lines.** The one-loop calculation (physics line) gives

```math
\beta_0 = \frac{11}{3}\,C_A - \frac43\,T_F\, n_f
```

$`11/3`$ and $`4/3`$ come from loop integrals; $`C_A`$ and $`T_F`$ come from the group. Only substituting $`C_A = 3`$, $`T_F = 1/2`$ gives $`11 - \tfrac23 n_f`$. The repository's `CG/ColourFactors` proves $`C_F`$, $`C_A`$, $`T_F`$ and $`3\beta_0 = 33 - 2n_f`$ [Derived; the colour factors are in Lean, 11/3 and 4/3 are inputs]. With a different group the loop integrals are the same, $`C_A`$ differs, and so does the running. This is a cleanly divided example.

**The cube gives a finite lattice example of the Wilson gauge action.** Replace spacetime by a lattice, put an SU(3) matrix $`U`$ on each edge, and multiply the four edges of each plaquette (face) to get $`U_P`$. The lattice action is

```math
S = \frac{2}{g_0^2}\sum_{\text{faces}}\left(3 - \mathrm{Re}\,\mathrm{tr}\,U_P\right) = \beta\sum_{\text{faces}}\left(1 - \tfrac13\,\mathrm{Re}\,\mathrm{tr}\,U_P\right),\qquad \beta = \frac{6}{g_0^2}
```

$`g_0`$ is the bare lattice coupling. On a single cube the repository proves three things [Derived]: the cube's conjugates generate su(3) (`cubeLieClosure_eq_su3`); each face term $`3 - \mathrm{Re}\,\mathrm{tr}\,U_P`$ and the whole action are gauge invariant (`plaqEnergy_gaugeAct`, `wilsonAction_gaugeAct`); and when reversed edges carry the inverse (`ReverseInv`), the sum of the 24 corner terms is 4 times the sum over the 6 faces counted once (`wilsonAction_eq_four_mul_faces`). This is a finite example on one cube, showing what the first row of the table in 3B, "$`F^2`$ is an invariant term", looks like on a lattice. Lattice QCD proper uses the same standard Wilson action on a four-dimensional lattice; that step is not in Lean.

Small-spacing expansion [Derived]: let $`U_P = e^{\epsilon X}`$ with $`X`$ anti-Hermitian and traceless; then

```math
3 - \mathrm{Re}\,\mathrm{tr}\,U_P = -\frac{\epsilon^2}{2}\,\mathrm{tr}\,X^2 + O(\epsilon^4)
```

The script checks this with random $`X`$: at $`\epsilon = 0.01`$ the ratio of the two sides is 0.99988. On a four-dimensional lattice, for a smooth gauge field, the plaquette at lowest order is $`U_P = \exp(\pm i a^2 g_0 F_{\mu\nu})`$, where $`a`$ is the lattice spacing, $`F_{\mu\nu} = F^a_{\mu\nu}T^a`$ is the Hermitian field strength of 3A and the sign depends on the loop orientation; that is, $`\epsilon X = \pm i a^2 g_0 F_{\mu\nu}`$. Substituting back, the continuum limit of the action (Euclidean spacetime) is $`\tfrac14\int F^a_{\mu\nu}F^a_{\mu\nu}`$, the pure-gauge Yang–Mills term of Step 6 in 3A. The expression the physics line reached from the Lorentz force and the expression the group-theory line built from the cube meet here, with the single free coefficient $`\beta = 6/g_0^2`$. The $`\alpha_s`$ substituted into the running equation below is the value in a specified renormalisation scheme (usually $`\overline{\mathrm{MS}}`$), and converting between it and $`g_0`$ requires a matching.

**A first concrete number.** Given $`\alpha_s(M_Z) = 0.1180`$ at the Z boson mass [Input], solve the running ODE (switching $`n_f`$ at $`m_b = 4.18`$ GeV; the two-loop coefficient $`\beta_1 = 102 - \tfrac{38}{3}n_f`$ is an external input):

| | $`\alpha_s(m_b)`$ | $`\alpha_s(m_\tau)`$ | $`\alpha_s(m_c)`$ |
|:--|:--|:--|:--|
| one loop | 0.212 | 0.279 | 0.319 |
| two loops | 0.224 | 0.313 | 0.374 |

The $`\alpha_s(m_\tau)`$ extracted from τ decays lies roughly between 0.31 and 0.33 (for a formal comparison, consult the latest PDG); the two-loop value falls inside.

**Dimensional transmutation.** With $`\theta_{\mathrm{YM}} = 0`$, pure glue has a single coefficient $`g`$, and since $`g`$ runs, it is equivalent to an energy scale $`\Lambda`$ (a one-loop estimate $`\Lambda^{(5)} \approx 88`$ MeV, for illustration only). The conclusion: under this premise, in a world of pure glue every dimensionless ratio, for example glueball mass ratios, is locked by the group and the equations, and every dimensionful number needs only one scale. Actually computing the proton mass needs large-scale lattice calculations, which this environment cannot do.

## Chapter 4　Flavour: mass matrices, diagonalisation and running

### 4A　Physics line: where masses come from, where mixing comes from

**Step 1, what mass looks like in a field equation.** Take the relativistic energy relation $`E^2 = p^2c^2 + m^2c^4`$ and, as in Chapter 2, replace it by operators (natural units $`\hbar = c = 1`$); this gives the Klein–Gordon equation:

```math
\left(\partial_t^2 - \nabla^2 + m^2\right)\phi = 0
```

It comes from the Lagrangian $`\mathcal L = \tfrac12(\partial_\mu\phi)(\partial^\mu\phi) - \tfrac12 m^2\phi^2`$. Mass is the coefficient of the "field squared" term in the Lagrangian. Spin-1/2 particles such as the electron obey the Dirac equation $`(i\gamma^\mu\partial_\mu - m)\psi = 0`$, with mass term

```math
-m\,\overline{\psi}\psi = -m\left(\overline{\psi}_L\psi_R + \overline{\psi}_R\psi_L\right)
```

which connects the left-handed and right-handed components.

**Step 2, three generations turn mass into a matrix.** The electron, muon and tau are three generations with the same properties. The most general mass term is

```math
-\overline{\psi}_{L\,i}\,M_{ij}\,\psi_{R\,j},\qquad i,j = 1,2,3
```

$`M`$ is a complex 3×3 matrix. In the Standard Model it comes from the Yukawa couplings $`y_{ij}`$ to the Higgs field; once the Higgs takes its vacuum expectation value $`v`$, $`M = y\,v/\sqrt2`$.

**Step 3, particles of definite mass are the "eigenstates" of $`M`$.** Take the singular value decomposition

```math
M = U_L\,\mathrm{diag}(m_1,m_2,m_3)\,U_R^\dagger
```

The columns of $`U_L`$ are the combinations with definite mass, and the $`m_k`$ are the measured masses.

**Step 4, the mixing matrix.** The weak interaction pairs $`\nu_e`$ with the electron and $`\nu_\mu`$ with the muon. The charged-lepton mass matrix is diagonalised by $`U_l`$ and the neutrino one by $`U_\nu`$; the two bases do not agree, and the difference is

```math
U_{\text{PMNS}} = U_l^\dagger\,U_\nu
```

The standard parametrisation uses three angles $`\theta_{12}`$, $`\theta_{13}`$, $`\theta_{23}`$ and a phase $`\delta`$. The magnitudes of the first column (the mass eigenstate $`\nu_1`$) are

```math
|U_{e1}|^2 = c_{12}^2\,c_{13}^2,\qquad |U_{\mu1}|^2 = \left|s_{12}c_{23} + c_{12}s_{23}s_{13}e^{i\delta}\right|^2
```

where $`c_{ij} = \cos\theta_{ij}`$ and $`s_{ij} = \sin\theta_{ij}`$.

**Step 5, neutrino oscillation is the Schrödinger equation of Chapter 2.** For a neutrino of energy $`E`$, the phase of mass eigenstate $`k`$ rotates at rate $`m_k^2/2E`$. In the flavour basis the time evolution is

```math
i\,\frac{d\nu_\alpha}{dt} = \sum_\beta\left(\frac{U\,\mathrm{diag}(m_1^2,m_2^2,m_3^2)\,U^\dagger}{2E}\right)_{\alpha\beta}\nu_\beta
```

With only two generations the oscillation probability is

```math
P(\nu_\alpha\to\nu_\beta) = \sin^2 2\theta\;\sin^2\frac{\Delta m^2 L}{4E}
```

So experiments measure mixing angles and mass-squared differences $`\Delta m^2`$, not the masses themselves.

**Step 6, the coefficients run with energy.** Neutrino masses come from an effective coefficient matrix $`\kappa`$ (the coefficient of the Weinberg operator), given at a high scale by some theory and then run down to low energy. The one-loop RG equation (Antusch et al. 2003) is

```math
16\pi^2\,\frac{d\kappa}{d\ln\mu} = C\left[(Y_e^\dagger Y_e)^T\kappa + \kappa\,(Y_e^\dagger Y_e)\right] + \alpha_\kappa\,\kappa,\qquad C = -\tfrac32
```

$`Y_e`$ is the charged-lepton Yukawa matrix; $`\alpha_\kappa`$ contains the gauge couplings and the top Yukawa and treats all three generations alike.

### 4B　Group-theory line: $`A_4`$, $`S_4`$ and residual symmetries

**Groups.** The cube's $`P`$ (cycling the three axes) and $`X = \mathrm{diag}(1,-1,-1)`$ generate a group of 12 elements; `CubeS4.lean` proves $`\langle P, X\rangle \cong A_4`$, and adding $`T`$, $`\langle P,X,T\rangle \cong S_4`$ (acting on the four body diagonals) [Derived, Lean: `CubeS4.iso_summary`].

**Representations.** $`A_4`$ has four irreducible representations: $`\mathbf 1`$, $`\mathbf 1'`$, $`\mathbf 1''`$, $`\mathbf 3`$. The three lepton generations go into the triplet **3**.

**Tensor-product decomposition.** Multiplying two triplets $`\mathbf a = (a_1,a_2,a_3)`$, $`\mathbf b = (b_1,b_2,b_3)`$ [Derived, checked with numpy; Lean: `FlavourA4.tensor_decomposition`]:

```math
\mathbf 3\otimes\mathbf 3 = \mathbf 1\oplus\mathbf 1'\oplus\mathbf 1''\oplus\mathbf 3_s\oplus\mathbf 3_a
```

```math
\mathbf 1:\ a_1b_1 + a_2b_2 + a_3b_3
```

```math
\mathbf 1',\ \mathbf 1'':\ a_1b_1 + \omega^{2}a_2b_2 + \omega\, a_3b_3,\qquad a_1b_1 + \omega\, a_2b_2 + \omega^2 a_3b_3
```

(The two are complex conjugates of each other; which one is called $`\mathbf 1'`$ is a convention.)

```math
\mathbf 3_s:\ (a_2b_3 + a_3b_2,\ a_3b_1 + a_1b_3,\ a_1b_2 + a_2b_1),\qquad \mathbf 3_a:\ \mathbf a\times\mathbf b
```

A mass term must be a singlet, so this table is the "list of allowed mass terms".

**Residual symmetries.** Introduce a flavon field $`\varphi`$; when it takes a direction, the symmetry is broken to the subgroup preserving that direction:

- Charged leptons: $`\langle\varphi\rangle \propto (1,1,1)`$, the direction of 乾 (Qian); $`A_4`$ is broken to $`Z_3`$ = $`\langle P\rangle`$.
- Neutrinos: the mass term is additionally assumed to preserve $`Z_2`$ = $`\langle XT\rangle`$ [Assumption].

$`\langle XT\rangle`$ is not in $`A_4`$. Every matrix of $`A_4`$ = $`\langle P, X\rangle`$ has determinant $`+1`$; $`T`$ swaps the last two coordinates and has determinant $`-1`$, so $`\det(XT) = -1`$. $`XT`$ belongs to the larger cube group $`S_4 = \langle P, X, T\rangle`$. So the neutrino step is not "the subgroup left after $`A_4`$ breaks" but an extra symmetry requirement imposed on the neutrino mass term.

**Two things the group-theory line can say.** First, an $`M_lM_l^\dagger`$ preserving $`\langle P\rangle`$ commutes with $`P`$, so its eigenvectors are the three Fourier modes of Chapter 2. Second, a symmetric mass matrix preserving $`\langle XT\rangle`$ must have the eigenvector $`(0,1,1)/\sqrt2`$, because that is the only direction with $`XT`$ eigenvalue $`-1`$ (Lean: `FlavourA4.XT_invariant_eigen`, `XT_odd_iff`).

**Why pure numbers appear here.** Diagonalisation sees only the shape of a matrix, not its size: replacing $`M`$ by $`\lambda M`$ leaves the eigenvectors unchanged. So mixing angles are dimensionless pure numbers and can be computed from the group without any energy scale. This is the biggest difference between the flavour line and the colour and energy-level lines.

### 4C　Junction: mixing angles, masses, running

**The charged-lepton mixing is the eigenbasis of $`H = i\cdot D`$.** The mass terms $`y_e(L\varphi)_{\mathbf 1}e^c + y_\mu(L\varphi)_{\mathbf 1''}\mu^c + y_\tau(L\varphi)_{\mathbf 1'}\tau^c`$ ($`L`$ is the triplet of the three lepton generations; $`e^c`$, $`\mu^c`$, $`\tau^c`$ are the right-handed charged leptons, each in one of the singlets) with $`\langle\varphi\rangle = v_\varphi(1,1,1)`$ give [Derived]

```math
M_l = \sqrt3\,v_\varphi\;U_\omega\;\mathrm{diag}(y_e,y_\mu,y_\tau),\qquad U_\omega = \frac{1}{\sqrt3}\begin{pmatrix}1&1&1\\1&\omega&\omega^2\\1&\omega^2&\omega\end{pmatrix}
```

The three columns of $`U_\omega`$ are exactly the three eigenvectors of $`H = i\cdot D`$ from Chapter 2. Three Yukawa coefficients for three masses, so the masses themselves are not predicted [Fitted]; but the left-handed mixing is fixed by the group to be $`U_\omega`$.

Moreover, the $`\mathbf 3_a`$ contraction with $`\langle\varphi\rangle\propto(1,1,1)`$ is D itself:

```math
(\mathbf a\otimes\varphi)_{\mathbf 3_a} = \mathbf a\times\text{Qian} = D\,\mathbf a
```

(Lean's `D_mulVec_eq_cross_qian`.) So in the language of flavour, D is "the antisymmetric contraction of a triplet with a flavon pointing at Qian". The energy-level line and the flavour line use the same object here.

**TM1: only $`\theta_{13}`$ as input.** Combining the two residual symmetries, and assigning the one-dimensional odd eigenspace of $`XT`$ (eigenvalue $`-1`$) to $`\nu_1`$ [Assumption, the TM1 choice], the first column of $`U_{\text{PMNS}}`$ is [Derived]

```math
U_\omega^\dagger\,\frac{(0,1,1)^T}{\sqrt2} = \frac{(2,-1,-1)^T}{\sqrt6}\quad\Longrightarrow\quad \left(|U_{e1}|^2,\ |U_{\mu1}|^2,\ |U_{\tau1}|^2\right) = \left(\tfrac23,\ \tfrac16,\ \tfrac16\right)
```

The script checks this with 200 random $`XT`$-invariant matrices; Lean's `FlavourA4.tm1_first_column` proves the squared moduli $`(2/3, 1/6, 1/6)`$ for every unit vector $`u`$ with $`XT\,u = -u`$. Which mass state is $`\nu_1`$ (the TM1 choice) and that the charged-lepton mixing is $`U_\omega`$ remain inputs in Lean. Comparing with the parametrisation in Step 4 of 4A, $`c_{12}^2c_{13}^2 = 2/3`$, so

```math
\sin^2\theta_{12} = 1 - \frac{2}{3\cos^2\theta_{13}}
```

This relation (R1) is the Lean theorem `FlavourA4.tm1_sin_sq_theta12`; the numbers in the table below, obtained by substituting the measured $`\theta_{13}`$, are computations after an external input.

| $`\sin^2\theta_{12}`$ | corresponding $`\sin^2\theta_{13}`$ |
|:--|:--|
| 0.3184 (P1 centre) | 0.02191 |
| 0.3171, 0.3196 (P1 band endpoints) | 0.02377, 0.02018 |

$`|U_{\mu1}|^2 = 1/6`$ then gives the relation between $`\theta_{23}`$ and $`\delta`$ (with $`\sin^2\theta_{13} = 0.0219`$):

| $`\sin^2\theta_{23}`$ | $`\delta`$ |
|:--|:--|
| 0.45 | ±102.8° |
| 0.50 | ±90.0° |
| 0.55 | ±77.2° |

These two tables agree with P1 and P2 as preregistered in `notes/preregistration/PREREGISTRATION_TM1.md`, and they use no energy scale at all. That is why this prediction can wait for JUNO's verdict. Note that once $`\theta_{13}`$ is given, the first relation fixes $`\theta_{12}`$, while the second only ties $`\theta_{23}`$ and $`\delta`$ to a curve along which they can still move; so the mixing angles keep 1 continuous freedom (Majorana phases aside).

Two things matter when reading these results. First, use the registration's main criterion F2: whether the published two-dimensional $`3\sigma`$ region in $`(\sin^2\theta_{23}, \delta)`$ is completely disjoint from the TM1 band (including the $`3\sigma`$ width of $`\theta_{13}`$). The "special case of F2" listed in the original registration cannot be used over its whole range: by the same formulas, at $`\sin^2\theta_{23} = 0.30`$ or $`0.70`$ TM1 requires only $`|\sin\delta| \approx 0.28`$, which `notes/preregistration/ERRATUM_TM1_F2.md` already corrects. Second, the P1 value 0.3184 is what TM1 gives once the measured $`\theta_{13}`$ (mainly from reactor experiments) is substituted; the registration discloses that TM1 was chosen from two candidates, TM1 and TM2, after the data had been seen, so P1 counts only as half a prediction, and it is the P2 curve that was never adjusted to data.

**Masses need a chosen mass term.** A general $`XT`$-invariant symmetric complex matrix has 7 real parameters, against 7 quantities: 3 masses, $`\theta_{13}`$, $`\theta_{23}`$ or $`\delta`$, and two Majorana phases. The masses are not predicted at all. To get predictions one must choose a specific mass term, for example a minimal choice [Assumption H-TM1min]:

```math
M_\nu = a\,\mathbb 1 + b\,E_{23} + c\,N,\qquad E_{23} = \begin{pmatrix}0&0&0\\0&0&1\\0&1&0\end{pmatrix},\qquad N = \begin{pmatrix}0&1&-1\\1&0&0\\-1&0&0\end{pmatrix}
```

That is 5 real parameters ($`a`$ real, $`b`$ and $`c`$ complex), fitted to four inputs [Input]: $`\Delta m^2_{21} = 7.49\times10^{-5}\ \mathrm{eV}^2`$, $`\Delta m^2_{31} = 2.513\times10^{-3}\ \mathrm{eV}^2`$, $`\sin^2\theta_{13} = 0.0220`$, and $`\sin^2\theta_{23}`$ set to 0.45, 0.50 and 0.56 in turn, normal ordering. All four inputs must be matched exactly at these central values (residuals below $`10^{-6}`$), with no experimental uncertainties included; in addition, the TM1 column with $`|U_{e1}|^2 = 2/3`$ must belong to $`\nu_1`$. With 5 parameters and 4 equations the solution set is a curve, so the masses have no single value, only lower bounds.

**How the bounds were found.** Least-squares fits from 1500 random starting points collect all exact solutions, and the smallest $`m_1`$ among them is taken; with the $`\Delta m^2`$ fixed, $`\sum m`$ increases with $`m_1`$, so its lower bound is at the same point. A second, independently written program (different random numbers, a Levenberg–Marquardt solver, plus a check that fixes $`m_1`$ and bisects for the smallest feasible value) gives the same result:

| $`\sin^2\theta_{23}`$ | lower bound on $`m_1`$ | lower bound on $`\sum m`$ |
|:--|:--|:--|
| 0.45 | 13.5 meV | 81.5 meV |
| 0.50 | 13.2 meV | 80.8 meV |
| 0.56 | 13.7 meV | 81.8 meV |

So at these three values of $`\theta_{23}`$, $`m_1 \ge 13`$ meV and $`\sum m`$ is about 81 meV or more (80.8 meV at 0.50). These are bounds from a numerical search: random starts find no smaller solution, but there is no analytic proof; and only central values were used, so the experimental uncertainties of the inputs would move the bounds, which was not computed here. This is a model added in the notes, not a prediction of the preregistration.

**Does running change 0.3184?** Look at the RG equation in Step 6 of 4A. The $`\alpha_\kappa\,\kappa`$ term is proportional to $`\kappa`$ itself; it changes only the overall size, not the eigenvectors, so it leaves the mixing angles alone. Again, "diagonalisation sees only the shape". Only the $`C(Y_e^\dagger Y_e)`$ term differs between generations; it is dominated by $`y_\tau^2/16\pi^2`$, which is small. `notes/rg_p1_running.py` and `notes/rg_p1_degenerate.py` run the gauge couplings, the Yukawa matrices and $`\kappa`$ together (one loop): an exactly TM1 $`\kappa`$ is placed at $`2\times10^{16}`$ GeV and run to $`M_Z`$, the low-energy $`\Delta m^2`$, $`\sin^2\theta_{13} = 0.02191`$ and $`\theta_{23}`$ are fitted to the measured values, and $`\Delta = \sin^2\theta_{12}(M_Z) - 0.3184`$ is read off. Standard Model, normal ordering, worst Majorana phase $`\alpha_{21} = 0`$ [Result, one loop]:

| Lightest mass $`m_1`$ | $`\sum m`$ | $`\Delta`$ | times JUNO's uncertainty |
|:--|:--|:--|:--|
| 0 | 59 meV | $`-7.5\times10^{-6}`$ | 0.005 |
| 20 meV | 96 meV | $`-1.6\times10^{-4}`$ | 0.10 |
| 50 meV | 172 meV | $`-9.5\times10^{-4}`$ | 0.59 |
| 100 meV | 312 meV | $`-3.8\times10^{-3}`$ | 2.3 |
| 200 meV | 606 meV | $`-1.5\times10^{-2}`$ | 9.3 |
| 300 meV | 904 meV | $`-3.3\times10^{-2}`$ | 21 |

JUNO's target uncertainty is about 0.0016. The shift scales exactly with $`|m_1 + m_2 e^{i\alpha_{21}}|^2/\Delta m^2_{21}`$ (the coefficient changes by only 1.4% between 20 meV and 0.3 eV, so the leading-log formula still holds in the quasi-degenerate case; only the multiplier is large), and it equals the uncertainty at $`m_1 \approx 65`$ meV ($`\sum m \approx 213`$ meV). Cosmology gives $`\sum m < 0.12`$ eV (Planck 2018; DESI DR2 with the CMB is tighter in ΛCDM, about 0.064 eV); in that range the normal-ordering shift is at most about one fifth of the uncertainty, so JUNO's result can be compared with 0.3184 directly. Quasi-degenerate masses remain allowed only by the laboratory bound (KATRIN, 0.45 eV); there the shift exceeds the uncertainty unless $`\alpha_{21}`$ is near 180° (between 160° and 235° at $`m_1 = 0.2`$ eV). The minus signs in the table come from the leading term, which lowers $`\sin^2\theta_{12}`$; when the leading term nearly cancels, subleading terms can make the total shift slightly positive (at most $`+9.7\times10^{-4}`$ at $`m_1 = 0.3`$ eV in the phase scan). H-TM1min fixes the phases itself, and near its lower mass bound $`\alpha_{21} \approx 180^\circ`$, so the shift almost vanishes. Inverted ordering gives sixty percent of the uncertainty even at zero lightest mass; in the MSSM the leading term makes the shift upward, and much larger (with $`\tan\beta = 10`$ it exceeds the uncertainty from $`m_1 \approx 8`$ meV). Full tables for inverted ordering, the MSSM, the phase windows, H-TM1min and the error budget (about ±10% in the Standard Model, dominated by the scale at which TM1 holds) are in `notes/RG_P1.md` (in Chinese, with an English summary). Only one loop is computed, and no heavy right-handed neutrinos are included.

## Chapter 5　Summary

### 5.1　Summary table

| | Physics-line equation | Group-theory shape | Free coefficients | Remaining predictions |
|:--|:--|:--|:--|:--|
| GMO | quark mass term along $`\lambda_8`$ | three terms $`a`$, $`bY`$, $`c[\dots]`$ (see 1D) | 3 (octet) | one octet mass relation; equal decuplet spacing |
| Levels, general $`Z_3`$ | three-site ring $`i\hbar\dot\psi = H\psi`$ | $`a + bP + \overline{b}P^2`$ | 3 | eigenvectors only |
| Levels, cube | same, $`a=0`$, $`b=i`$ | $`\varepsilon\, i\cdot D`$ | 1 | equal spacing ($`\sum E = 0`$ is only the energy origin) |
| Colour, pure glue | Yang–Mills equation | $`F^aF^a`$ | 1 ($`\theta_{\mathrm{YM}} = 0`$; $`g`$ or $`\Lambda`$) | $`\alpha_s`$ at other energies; all dimensionless ratios |
| Colour, with quarks | Yang–Mills plus Dirac | four invariant terms | 8 | hadron spectrum (needs lattice calculation) |
| Flavour, charged leptons | mass-matrix diagonalisation | preserve $`\langle P\rangle`$ | 3 | left-handed mixing is $`U_\omega`$ |
| Flavour, TM1 angles | mixing matrix | also preserve $`\langle XT\rangle`$ (in $`S_4`$), assign $`\nu_1`$ | 1 continuous freedom once $`\theta_{13}`$ is given | $`\sin^2\theta_{12}`$ = 0.3184; the $`\theta_{23}`$–$`\delta`$ curve |
| Flavour, H-TM1min | add a chosen mass term | three terms | 5 | $`\sum m`$ about 81 meV or more (under the assumption, numerical search, central inputs) |

### 5.2　The three places students most often miss

1. **Thinking group theory gives numbers.** Group theory gives only shapes and ratios. A dimensionful number needs at least one experimental input as a scale. Where it can give pure numbers is for quantities that are dimensionless to begin with: ratios, mixing angles, degeneracies.
2. **Thinking physical derivations have nothing to do with symmetry.** Every term of the equations the physics line derives has in fact passed a symmetry check. Minimal coupling $`\mathbf p \to \mathbf p - q\mathbf A`$ is forced by the Lorentz force, and it is also exactly what local phase invariance requires. Here the two lines are two ways of saying the same thing.
3. **Not counting coefficients.** First specify the model's degrees of freedom, symmetry and order of approximation, then use group theory to find the allowed terms. Coefficients can be fixed by measurement, by fitting or by theoretical matching. The constraints the model leaves on observables, such as equal spacing or a mixing-angle relation, are what can be tested. Roughly, each observable beyond the number of independent coefficients gives one constraint; but coefficients may not be independent of each other, nor observables, so in the end what counts is which relations actually remain. If none remains, the model predicts nothing.

### 5.3　Keeping derived, assumed and fitted apart

- **Derived (group plus equations)**: the GMO relation; $`Z_3`$ fixes only the eigenvectors; $`i\cdot D`$ is a three-site ring with a phase, eigenvalues $`0`$, $`\pm\sqrt3`$; $`B = i(J - \mathbb 1)`$ comes from the symmetric part of the same $`P`$, and $`D`$, $`B`$ with the four sign-flip conjugations generate su(3); gauge invariance of the Wilson action on a single cube (Lean); the small-spacing expansion on a four-dimensional lattice, $`\beta = 6/g_0^2`$ (by hand and by script); the Yang–Mills equation and the sign of the colour current (in a convention); the colour factors in $`\beta_0`$; the $`\mathbf 3_a`$ contraction equals $`D`$; charged-lepton mixing equals $`U_\omega`$; $`XT`$ invariance gives the TM1 first column; the $`\sin^2\theta_{12}`$ formula and the $`\theta_{23}`$–$`\delta`$ relation.
- **Assumed**: that these cube objects are physical colour and flavour (the repository's dictionary layer); the choice of residual symmetries $`\langle P\rangle`$ and $`\langle XT\rangle`$ ($`XT`$ is in $`S_4`$, not in $`A_4`$); assigning the odd eigendirection of $`XT`$ to $`\nu_1`$; the flavon directions; $`\theta_{\mathrm{YM}} = 0`$ for pure glue; the Koide-type $`\sqrt M`$; the H-TM1min mass term; $`\beta_1`$ and the running formulas taken from the standard literature; the loop-integral factors $`11/3`$, $`4/3`$.
- **Fitted and input**: $`\alpha_s(M_Z)`$ (in a specified scheme), quark and lepton masses, $`\Delta m^2`$, $`\theta_{13}`$, $`\theta_{23}`$, the Koide phase $`\delta`$.

### 5.4　What can be pursued next

1. ~~Put "the Hermitian matrices commuting with $`P`$ are $`a\,\mathbb 1 + bP + \overline{b}P^2`$" into Lean~~: done, see `CubeToSU3/HermitianCommutant.lean`.
2. ~~Put the $`\mathbf 3\otimes\mathbf 3`$ decomposition and "$`XT`$ invariance gives the first column $`= (2/3,1/6,1/6)`$" into Lean~~: done, see `CubeToSU3/FlavourA4.lean` (the choice of $`\nu_1`$ and $`U_\omega`$ remain inputs).
3. ~~Write an RG script for the Yukawa matrices and $`\kappa`$, and compute properly the running correction to P1 in the quasi-degenerate case~~: done, see `notes/RG_P1.md` (one loop; two loops and right-handed-neutrino thresholds not computed).
