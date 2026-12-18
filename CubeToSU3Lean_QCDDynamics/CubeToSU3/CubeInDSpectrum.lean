import CubeToSU3.CubeInD
import CubeToSU3.LinkFromD

/-!
# `H = i·D`: a three-level Hamiltonian whose zero mode is the 乾-坤 axis

`CubeInD` showed that `Core.lean`'s `D` is the cross product with the cube
vertex 坤, so it is a real antisymmetric matrix.  Multiplying by `i` turns it
into a Hermitian matrix,

    H = i·D,

which can be read as the Hamiltonian of a three-level system, `H ψ = E ψ`, with
`exp (-i H t) = exp (D t)`.  This file computes its spectrum exactly.

* `H` is Hermitian (`H_isHermitian`).
* `E = 0`: the eigenvector is `(1,1,1)`, the 乾-坤 axis (`H_mulVec_axis`).
* `E = ∓√3`: the eigenvectors are the two discrete Fourier modes of the cyclic
  shift, `(1, ω, ω²)` and `(1, ω², ω)` with `ω = (-1 + i√3)/2`.  With the
  orientation of `Core.lean`'s `P`, the mode `(1, ω, ω²)` has `E = -√3`
  (`H_mulVec_fourier`) and `(1, ω², ω)` has `E = +√3`
  (`H_mulVec_fourier_conj`).  The `√3` is the length of `(1,1,1)`.

Underneath sits a purely algebraic statement that needs nothing about `√3`:
for **any** `ω` with `ω³ = 1`, `D (1, ω, ω²) = (ω - ω²) (1, ω, ω²)`
(`D_mulVec_cube_root`).  The value `ω - ω² = i√3` is then a single computation
(`omega3_sub_sq`).

The complex matrix `Dc` used here is `Core.lean`'s integer `D` with its entries
cast to `ℂ` (`toMatC_D`).  It is the negative of `LinkFromD`'s `DmatM`
(`Dc_eq_neg_DmatM`), because `LatticeNonFlat`'s `PmatM` runs the cycle the other
way round.

**Reading.**  This is a mathematical correspondence: `i·D` has the *form* of a
three-level Hamiltonian, the axis is its zero-energy state, and the time
evolution `exp (D t)` turns the plane of the six `A₂` roots about the axis at
angular speed `√3`.  It is not a claim that any physical system is described by
this `H`.
-/

noncomputable section

open Matrix Complex

namespace CubeToSU3.CubeInD

open CubeToSU3

/-! ## The complex matrices -/

/-- An integer `Mat3`, read as a complex `3 × 3` matrix. -/
def toMatC (A : Mat3) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(A.a00 : ℂ), A.a01, A.a02; A.a10, A.a11, A.a12; A.a20, A.a21, A.a22]

/-- `Core.lean`'s `D` over `ℂ`. -/
def Dc : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, -1; -1, 0, 1; 1, -1, 0]

/-- `Dc` is exactly `Core.lean`'s `D`, entry by entry. -/
theorem toMatC_D : toMatC D = Dc := by
  simp [toMatC, D, Dc]

/-- `LinkFromD`'s `DmatM` is built from the cycle in the opposite direction, so
    it is `-D`. -/
theorem Dc_eq_neg_DmatM : Dc = -Lattice.DmatM := by
  rw [Lattice.DmatM_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Dc, Matrix.neg_apply]

/-- `D` is real and antisymmetric, hence anti-Hermitian. -/
theorem Dc_conjTranspose : Dcᴴ = -Dc := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Dc, Matrix.conjTranspose_apply, Matrix.neg_apply]

/-- How `D` acts on a vector: `D (a, b, c) = (b - c, c - a, a - b)`. -/
theorem Dc_mulVec (a b c : ℂ) : Dc *ᵥ ![a, b, c] = ![b - c, c - a, a - b] := by
  ext i
  fin_cases i <;> simp [Dc, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_three] <;> ring

/-! ## The Hamiltonian -/

/-- The three-level Hamiltonian `H = i·D`. -/
def H : Matrix (Fin 3) (Fin 3) ℂ := Complex.I • Dc

/-- **`H` is Hermitian.** -/
theorem H_isHermitian : H.IsHermitian := by
  unfold Matrix.IsHermitian H
  rw [Matrix.conjTranspose_smul, Dc_conjTranspose, Complex.star_def, Complex.conj_I,
    neg_smul, smul_neg, neg_neg]

/-- `H ψ = i (D ψ)`. -/
theorem H_mulVec (v : Fin 3 → ℂ) : H *ᵥ v = Complex.I • (Dc *ᵥ v) := by
  unfold H
  rw [Matrix.smul_mulVec_assoc]

/-! ## `E = 0`: the 乾-坤 axis -/

/-- `D` kills the axis `(1,1,1)`. -/
theorem Dc_mulVec_axis : Dc *ᵥ ![1, 1, 1] = 0 := by
  rw [Dc_mulVec]
  ext i
  fin_cases i <;> simp

/-- **Zero energy.**  `H (1,1,1) = 0 · (1,1,1)`: the 乾-坤 axis is the
    zero-energy state. -/
theorem H_mulVec_axis : H *ᵥ ![1, 1, 1] = (0 : ℂ) • ![1, 1, 1] := by
  rw [H_mulVec, Dc_mulVec_axis, smul_zero, zero_smul]

/-! ## `E = ∓√3`: the Fourier modes -/

/-- **Algebraic core.**  For every cube root of unity `ω`, the Fourier mode
    `(1, ω, ω²)` is an eigenvector of `D` with eigenvalue `ω - ω²`. -/
theorem D_mulVec_cube_root (ω : ℂ) (h : ω ^ 3 = 1) :
    Dc *ᵥ ![1, ω, ω ^ 2] = (ω - ω ^ 2) • ![1, ω, ω ^ 2] := by
  rw [Dc_mulVec]
  ext i
  fin_cases i
  · simp
  · simp
    linear_combination h
  · simp
    linear_combination (ω - 1) * h

/-- The conjugate mode `(1, ω², ω)` has eigenvalue `ω² - ω`. -/
theorem D_mulVec_cube_root_conj (ω : ℂ) (h : ω ^ 3 = 1) :
    Dc *ᵥ ![1, ω ^ 2, ω] = (ω ^ 2 - ω) • ![1, ω ^ 2, ω] := by
  rw [Dc_mulVec]
  ext i
  fin_cases i
  · simp
  · simp
    linear_combination (1 - ω) * h
  · simp
    linear_combination (-1 : ℂ) * h

/-- The primitive cube root of unity `ω = (-1 + i√3)/2`. -/
def omega3 : ℂ := (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2

theorem sqrt3_sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem omega3_cube : omega3 ^ 3 = 1 := by
  unfold omega3
  linear_combination
    (((Real.sqrt 3 : ℂ) * Complex.I - 3) * Complex.I ^ 2 / 8) * sqrt3_sq +
    (3 * ((Real.sqrt 3 : ℂ) * Complex.I - 3) / 8) * Complex.I_sq

/-- `ω - ω² = i√3`. -/
theorem omega3_sub_sq : omega3 - omega3 ^ 2 = (Real.sqrt 3 : ℂ) * Complex.I := by
  unfold omega3
  linear_combination (-(Complex.I ^ 2) / 4) * sqrt3_sq + (-3 / 4 : ℂ) * Complex.I_sq

/-- **Energy `-√3`.**  `H (1, ω, ω²) = -√3 · (1, ω, ω²)`. -/
theorem H_mulVec_fourier :
    H *ᵥ ![1, omega3, omega3 ^ 2] =
      (-(Real.sqrt 3 : ℂ)) • ![1, omega3, omega3 ^ 2] := by
  rw [H_mulVec, D_mulVec_cube_root omega3 omega3_cube, omega3_sub_sq, smul_smul]
  congr 1
  linear_combination (Real.sqrt 3 : ℂ) * Complex.I_sq

/-- **Energy `+√3`.**  `H (1, ω², ω) = √3 · (1, ω², ω)`. -/
theorem H_mulVec_fourier_conj :
    H *ᵥ ![1, omega3 ^ 2, omega3] =
      (Real.sqrt 3 : ℂ) • ![1, omega3 ^ 2, omega3] := by
  have h : omega3 ^ 2 - omega3 = -((Real.sqrt 3 : ℂ) * Complex.I) := by
    rw [← omega3_sub_sq]; ring
  rw [H_mulVec, D_mulVec_cube_root_conj omega3 omega3_cube, h, smul_smul]
  congr 1
  linear_combination (-(Real.sqrt 3 : ℂ)) * Complex.I_sq

/-- **The spectrum of `H = i·D`, in one statement.**  `H` is Hermitian; the
    乾-坤 axis `(1,1,1)` has energy `0`; the Fourier modes `(1, ω, ω²)` and
    `(1, ω², ω)` have energies `-√3` and `+√3`. -/
theorem H_spectrum :
    H.IsHermitian ∧
    H *ᵥ ![1, 1, 1] = (0 : ℂ) • ![1, 1, 1] ∧
    H *ᵥ ![1, omega3, omega3 ^ 2] = (-(Real.sqrt 3 : ℂ)) • ![1, omega3, omega3 ^ 2] ∧
    H *ᵥ ![1, omega3 ^ 2, omega3] = (Real.sqrt 3 : ℂ) • ![1, omega3 ^ 2, omega3] :=
  ⟨H_isHermitian, H_mulVec_axis, H_mulVec_fourier, H_mulVec_fourier_conj⟩

/-! ## Axiom audit -/

#print axioms toMatC_D
#print axioms Dc_eq_neg_DmatM
#print axioms Dc_conjTranspose
#print axioms H_isHermitian
#print axioms H_mulVec_axis
#print axioms D_mulVec_cube_root
#print axioms D_mulVec_cube_root_conj
#print axioms omega3_cube
#print axioms omega3_sub_sq
#print axioms H_mulVec_fourier
#print axioms H_mulVec_fourier_conj
#print axioms H_spectrum

end CubeToSU3.CubeInD
