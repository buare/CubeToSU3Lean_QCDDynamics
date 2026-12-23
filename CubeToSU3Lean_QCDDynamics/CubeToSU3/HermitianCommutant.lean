import CubeToSU3.CubeInDSpectrum

/-!
# Hermitian matrices that commute with the cyclic shift: `a·1 + b·P + b̄·P²`

`CubeInDSpectrum` studied one Hermitian matrix, `H = i·D`.  This file answers
the question one step wider: which `3 × 3` complex Hermitian matrices commute
with the cyclic shift `P(x, y, z) = (y, z, x)`?

* **Commuting with `P` means circulant** (`commute_Pc_iff`).  `A P = P A`
  holds exactly when `A = circC x y z`, the matrix whose first row is
  `(x, y, z)` and whose other rows are that row shifted one place to the right
  each time.  Equivalently `A = x·1 + y·P + z·P²` (`circC_eq_poly`), and
  `circC x y z` is Mathlib's `Matrix.circulant ![x, z, y]`
  (`circC_eq_circulant`).
* **Hermitian on top of that** (`circC_isHermitian_iff`): `circC x y z` is
  Hermitian exactly when `x` is real and `z` is the complex conjugate of `y`:
  `conj x = x` and `z = conj y`.
* **The count** (`hermitian_commute_Pc_iff`, `hermitian_commute_Pc_iff_existsUnique`).
  A matrix is Hermitian and commutes with `P` exactly when

      A = hermCirc a b = a·1 + b·P + b̄·P²

  for a real `a` and a complex `b`, and the pair `(a, b) ∈ ℝ × ℂ` is unique
  (`hermCirc_injective`).  So the coefficient count is one real number plus
  one complex number, three real parameters in all, as a theorem.
* **`H = i·D` is the case `a = 0`, `b = i`** (`H_eq_hermCirc`).  With the
  orientation of `Cube.lean`'s `P` (`toMatC_P`), `D = P - P²`
  (`Dc_eq_Pc_sub_sq`), so `i·D = i·P + (-i)·P²`, and `-i = conj i`.
* **Energies.**  Every Fourier mode `(1, ω, ω²)` with `ω³ = 1` is an
  eigenvector of `hermCirc a b` with eigenvalue `a + b ω + b̄ ω²`
  (`hermCirc_mulVec_cube_root`).  At `ω = 1` this is the axis energy
  `a + b + b̄`; at `a = 0`, `b = i` it gives back the `∓√3` of `H_spectrum`.

`Pc` here is the same matrix as `CubeGeneratesSu3`'s `PcycC`; it is defined
again so that this file needs only `CubeInDSpectrum`.  The integer analogue of
the first bullet is `CG/SpringRing.lean`'s `commutes_iff_circulant`, whose
`Pm` runs the cycle the other way round (`Pm` is `Pcᵀ = Pc²`); the commutant
is the same set of matrices either way.

**Reading.**  This is a mathematical statement about `3 × 3` matrices: the
Hermitian matrices that commute with the cyclic shift form a real
three-dimensional family `a·1 + b·P + b̄·P²`, and `i·D` is one point of it.
It is not a claim that any physical Hamiltonian has this form.
-/

noncomputable section

open Matrix Complex

namespace CubeToSU3.CubeInD

open CubeToSU3

/-! ## The cyclic shift over `ℂ` -/

/-- The cyclic shift `P(x, y, z) = (y, z, x)` over `ℂ`. -/
def Pc : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

/-- `Pc` is exactly `Cube.lean`'s integer `P`, entry by entry. -/
theorem toMatC_P : toMatC P = Pc := by
  simp [toMatC, P, Pc]

/-- `P² = P⁻¹`, the shift the other way round. -/
theorem Pc_sq : Pc * Pc = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pc, Matrix.mul_apply, Fin.sum_univ_three]

/-- `D = P - P²` over `ℂ`, the complex form of `Cube.D_eq_P_sub_P_sq`. -/
theorem Dc_eq_Pc_sub_sq : Dc = Pc - Pc * Pc := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Dc, Pc, Matrix.mul_apply, Fin.sum_univ_three]

/-- Right multiplication by `P` moves each column one place to the right. -/
theorem mul_Pc (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A * Pc = !![A 0 2, A 0 0, A 0 1; A 1 2, A 1 0, A 1 1; A 2 2, A 2 0, A 2 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pc, Matrix.mul_apply, Fin.sum_univ_three]

/-- Left multiplication by `P` moves each row one place up. -/
theorem Pc_mul (A : Matrix (Fin 3) (Fin 3) ℂ) :
    Pc * A = !![A 1 0, A 1 1, A 1 2; A 2 0, A 2 1, A 2 2; A 0 0, A 0 1, A 0 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pc, Matrix.mul_apply, Fin.sum_univ_three]

/-! ## Commuting with `P` means circulant -/

/-- The circulant matrix with first row `(x, y, z)`: each row is the row above
    it shifted one place to the right. -/
def circC (x y z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![x, y, z; z, x, y; y, z, x]

/-- `circC x y z = x·1 + y·P + z·P²`: a circulant matrix is an element of the
    group algebra of `ℤ/3`. -/
theorem circC_eq_poly (x y z : ℂ) :
    circC x y z = x • (1 : Matrix (Fin 3) (Fin 3) ℂ) + y • Pc + z • (Pc * Pc) := by
  rw [Pc_sq, Matrix.one_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [circC, Pc]

/-- `circC x y z` is Mathlib's circulant matrix of the vector `(x, z, y)`
    (Mathlib's convention is `circulant v i j = v (i - j)`). -/
theorem circC_eq_circulant (x y z : ℂ) : circC x y z = Matrix.circulant ![x, z, y] := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | simp [circC, Matrix.circulant_apply]

/-- Every circulant matrix commutes with `P`. -/
theorem circC_commute (x y z : ℂ) : circC x y z * Pc = Pc * circC x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [circC, Pc, Matrix.mul_apply, Fin.sum_univ_three]

/-- **Commuting with `P` is the same as being circulant.**  `A P = P A` exactly
    when `A = circC x y z` for some `x, y, z`; then `x, y, z` is the first row
    of `A`. -/
theorem commute_Pc_iff (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A * Pc = Pc * A ↔ ∃ x y z : ℂ, A = circC x y z := by
  constructor
  · intro h
    have E : ∀ i j, (A * Pc) i j = (Pc * A) i j := fun i j => congrFun (congrFun h i) j
    have h10 : A 1 0 = A 0 2 := by simpa [mul_Pc, Pc_mul] using (E 0 0).symm
    have h11 : A 1 1 = A 0 0 := by simpa [mul_Pc, Pc_mul] using (E 0 1).symm
    have h12 : A 1 2 = A 0 1 := by simpa [mul_Pc, Pc_mul] using (E 0 2).symm
    have h20 : A 2 0 = A 0 1 := by simpa [mul_Pc, Pc_mul] using E 2 1
    have h21 : A 2 1 = A 0 2 := by simpa [mul_Pc, Pc_mul] using E 2 2
    have h22 : A 2 2 = A 0 0 := by simpa [mul_Pc, Pc_mul] using E 2 0
    refine ⟨A 0 0, A 0 1, A 0 2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [circC, h10, h11, h12, h20, h21, h22]
  · rintro ⟨x, y, z, rfl⟩
    exact circC_commute x y z

/-! ## Hermitian circulant matrices -/

/-- **A circulant matrix is Hermitian exactly when its diagonal entry is real
    and its two off-diagonal coefficients are complex conjugates.** -/
theorem circC_isHermitian_iff (x y z : ℂ) :
    (circC x y z).IsHermitian ↔ starRingEnd ℂ x = x ∧ z = starRingEnd ℂ y := by
  rw [Matrix.IsHermitian.ext_iff]
  constructor
  · intro h
    exact ⟨by simpa [circC] using h 0 0, by simpa [circC] using (h 0 2).symm⟩
  · rintro ⟨hx, rfl⟩ i j
    fin_cases i <;> fin_cases j <;> simp [circC, hx]

/-- The Hermitian element `a·1 + b·P + b̄·P²` of the group algebra, with `a`
    real and `b` complex. -/
def hermCirc (a : ℝ) (b : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (a : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + b • Pc + (starRingEnd ℂ b) • (Pc * Pc)

/-- `hermCirc a b` is the circulant matrix with first row `(a, b, b̄)`. -/
theorem hermCirc_eq_circC (a : ℝ) (b : ℂ) :
    hermCirc a b = circC a b (starRingEnd ℂ b) := by
  rw [hermCirc, circC_eq_poly]

/-- `hermCirc a b` is Hermitian. -/
theorem hermCirc_isHermitian (a : ℝ) (b : ℂ) : (hermCirc a b).IsHermitian := by
  rw [hermCirc_eq_circC]
  exact (circC_isHermitian_iff _ _ _).2 ⟨Complex.conj_ofReal a, rfl⟩

/-- `hermCirc a b` commutes with `P`. -/
theorem hermCirc_commute (a : ℝ) (b : ℂ) : hermCirc a b * Pc = Pc * hermCirc a b := by
  rw [hermCirc_eq_circC]
  exact circC_commute _ _ _

/-- **The Hermitian matrices that commute with `P` are exactly `a·1 + b·P + b̄·P²`**,
    with `a` real and `b` complex. -/
theorem hermitian_commute_Pc_iff (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (A.IsHermitian ∧ A * Pc = Pc * A) ↔ ∃ (a : ℝ) (b : ℂ), A = hermCirc a b := by
  constructor
  · rintro ⟨hH, hC⟩
    obtain ⟨x, y, z, rfl⟩ := (commute_Pc_iff A).1 hC
    obtain ⟨hx, rfl⟩ := (circC_isHermitian_iff x y z).1 hH
    refine ⟨x.re, y, ?_⟩
    rw [hermCirc_eq_circC, Complex.conj_eq_iff_re.1 hx]
  · rintro ⟨a, b, rfl⟩
    exact ⟨hermCirc_isHermitian a b, hermCirc_commute a b⟩

/-- The coefficients are determined by the matrix: `a` is the diagonal entry
    and `b` the entry in row 0, column 1. -/
theorem hermCirc_injective {a a' : ℝ} {b b' : ℂ} (h : hermCirc a b = hermCirc a' b') :
    a = a' ∧ b = b' := by
  rw [hermCirc_eq_circC, hermCirc_eq_circC] at h
  exact ⟨by simpa [circC] using congrFun (congrFun h 0) 0,
    by simpa [circC] using congrFun (congrFun h 0) 1⟩

/-- **The count, as one statement.**  A `3 × 3` complex matrix is Hermitian and
    commutes with the cyclic shift exactly when it is `a·1 + b·P + b̄·P²` for
    one and only one pair `(a, b) ∈ ℝ × ℂ`: one real coefficient and one
    complex coefficient. -/
theorem hermitian_commute_Pc_iff_existsUnique (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (A.IsHermitian ∧ A * Pc = Pc * A) ↔ ∃! p : ℝ × ℂ, A = hermCirc p.1 p.2 := by
  rw [hermitian_commute_Pc_iff]
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨(a, b), rfl, ?_⟩
    rintro ⟨a', b'⟩ h
    obtain ⟨rfl, rfl⟩ := hermCirc_injective h.symm
    rfl
  · rintro ⟨⟨a, b⟩, h, -⟩
    exact ⟨a, b, h⟩

/-! ## `H = i·D` is one point of the family -/

/-- **`H = i·D` is `hermCirc 0 i`**: `a = 0`, `b = i`, `b̄ = -i`, so
    `i·D = i·P - i·P²`. -/
theorem H_eq_hermCirc : H = hermCirc 0 Complex.I := by
  rw [hermCirc_eq_circC]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H, Dc, circC]

/-! ## The energies -/

/-- How a circulant matrix acts on a vector. -/
theorem circC_mulVec (x y z a b c : ℂ) :
    circC x y z *ᵥ ![a, b, c] =
      ![x * a + y * b + z * c, z * a + x * b + y * c, y * a + z * b + x * c] := by
  ext i
  fin_cases i <;> simp [circC, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_three] <;> ring

/-- For every cube root of unity `ω`, the Fourier mode `(1, ω, ω²)` is an
    eigenvector of `circC x y z` with eigenvalue `x + y ω + z ω²`. -/
theorem circC_mulVec_cube_root (x y z ω : ℂ) (h : ω ^ 3 = 1) :
    circC x y z *ᵥ ![1, ω, ω ^ 2] = (x + y * ω + z * ω ^ 2) • ![1, ω, ω ^ 2] := by
  rw [circC_mulVec]
  ext i
  fin_cases i
  · simp
  · simp
    linear_combination (-z) * h
  · simp
    linear_combination (-(y + z * ω)) * h

/-- **The energies of `a·1 + b·P + b̄·P²`.**  The Fourier mode `(1, ω, ω²)`,
    `ω³ = 1`, has energy `a + b ω + b̄ ω²`.  `ω = 1` gives the axis `(1,1,1)`
    with energy `a + b + b̄`. -/
theorem hermCirc_mulVec_cube_root (a : ℝ) (b ω : ℂ) (h : ω ^ 3 = 1) :
    hermCirc a b *ᵥ ![1, ω, ω ^ 2] =
      ((a : ℂ) + b * ω + starRingEnd ℂ b * ω ^ 2) • ![1, ω, ω ^ 2] := by
  rw [hermCirc_eq_circC]
  exact circC_mulVec_cube_root _ _ _ ω h

/-! ## Axiom audit -/

#print axioms toMatC_P
#print axioms Pc_sq
#print axioms Dc_eq_Pc_sub_sq
#print axioms circC_eq_poly
#print axioms circC_eq_circulant
#print axioms circC_commute
#print axioms commute_Pc_iff
#print axioms circC_isHermitian_iff
#print axioms hermCirc_eq_circC
#print axioms hermitian_commute_Pc_iff
#print axioms hermCirc_injective
#print axioms hermitian_commute_Pc_iff_existsUnique
#print axioms H_eq_hermCirc
#print axioms circC_mulVec_cube_root
#print axioms hermCirc_mulVec_cube_root

end CubeToSU3.CubeInD
