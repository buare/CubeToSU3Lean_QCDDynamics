import CubeToSU3.CubeS4
import CubeToSU3.ExpStage1

/-!
# The cube's `A₄` on three generations: `3 ⊗ 3` and the TM1 column

`CubeS4` proved that the cube's `⟨P, X⟩` is `A₄` and `⟨P, X, T⟩` is `S₄`.  The
flavour notes then use two further facts that so far were only computed with
`sympy`/`numpy`:

1. the tensor product of two triplets splits as
   `3 ⊗ 3 = 1 ⊕ 1′ ⊕ 1″ ⊕ 3_s ⊕ 3_a`, so the list of allowed invariant mass
   terms is fixed by the group;
2. a neutrino mass matrix that keeps the residual symmetry `XT` forces the
   first column of the lepton mixing matrix to have squared moduli
   `(2/3, 1/6, 1/6)` (the TM1 column of `PREREGISTRATION_TM1.md`).

This file proves both, in the basis the repo uses throughout:

* `P (x, y, z) = (y, z, x)`, `X = diag(1, -1, -1)`, `T (x, y, z) = (x, z, y)`,
  so `XT (x, y, z) = (x, -z, -y)`.  `P_eq_cube`, `X_eq_cube`, `T_eq_cube` and
  `XT_eq_cube` check that these matrices act on the ±1 coordinates of the
  eight vertices exactly as the lists `CubeS4.P`, `CubeS4.X`, `CubeS4.T` and
  `CubeS4.comp CubeS4.X CubeS4.T` do.
* `ω` is a primitive cube root of unity (`ω² + ω + 1 = 0`); the concrete value is
  `ExpStage1`'s `om = exp(2πi/3)`.

## Part 1: `3 ⊗ 3`

For triplets `a`, `b` the nine products `aᵢ bⱼ` are regrouped into

    1  : a₁b₁ + a₂b₂ + a₃b₃                       (P acts by 1)
    1′ : a₁b₁ + ω² a₂b₂ + ω a₃b₃                  (P acts by ω)
    1″ : a₁b₁ + ω a₂b₂ + ω² a₃b₃                  (P acts by ω²)
    3_s: (a₂b₃ + a₃b₂, a₃b₁ + a₁b₃, a₁b₂ + a₂b₁)
    3_a: a × b

(indices 1, 2, 3 here are `0, 1, 2` in Lean).  Which singlet is called `1′` is
a convention; here `1′` is the one on which `P` acts by `ω`.

* `tensor_decomposition`: each piece transforms as claimed under `P` and `X`,
  and the nine products are recovered from the pieces (`3 aᵢbᵢ` from the three
  singlets, `2 aᵢbⱼ` from `3_s` and `3_a`), so the pieces span all of `3 ⊗ 3`.
* `singletForm_iff`: a bilinear form `aᵀ C b` with `P` acting by a cube root of
  unity `χ` and `X` acting trivially is a multiple of `diag(1, χ², χ)`.  For
  `χ = 1, ω, ω²` this is `1`, `1′`, `1″`: each singlet occurs exactly once.  For
  `χ = 1` it says: **the only mass term `aᵀ C b` invariant under the whole
  group is `c (a₁b₁ + a₂b₂ + a₃b₃)`.**
* `tripletMap_iff`: the bilinear maps `3 × 3 → 3` that commute with `P` and `X`
  form a two-parameter family, spanned by `3_s` and `3_a` (`tripS_tc`,
  `tripA_tc`, `tc_span`): the triplet occurs exactly twice.
* `commutant_PX`: the only matrices commuting with `P` and `X` are scalars
  (Schur's lemma for this triplet: it is irreducible).

## Part 2: `XT` and the TM1 column

* `XT_invariant_iff_commute`: for a mass matrix `M`, the Majorana-type
  invariance `XTᵀ M XT = M` is the same as `XT M = M XT`.
* `XT_commute_eigen`: any such `M` has `(0, 1, 1)` as an eigenvector.  This holds
  over any commutative ring, so for complex symmetric `M`, for `M†`, and for
  `M M†` alike.
* `XT_odd_iff`: `(0, 1, 1)` spans the whole `-1` eigenspace of `XT`.
* `tm1_first_column`: if `u` is a unit vector in that eigenspace and
  `U_ω = (1/√3) V` with `V = ExpStage1.Vmat` (columns `(1,1,1)`, `(1,ω,ω²)`,
  `(1,ω²,ω)`), then `U_ω† u` has squared moduli `(2/3, 1/6, 1/6)`.
* `tm1_sin_sq_theta12`: with `|U_e1|² = c₁₂² c₁₃²` (PDG), `c₁₂² c₁₃² = 2/3` gives
  `sin²θ₁₂ = 1 - 2/(3 cos²θ₁₃)`, the relation (R1) behind P1.

**What is assumed, not proved.**  `XT` alone does not say which mass eigenstate
lies along `(0, 1, 1)`: calling it `ν₁` is the TM1 choice.  That the charged
lepton mixing is `U_ω` is the residual symmetry `⟨P⟩`: a Hermitian matrix
commuting with `P` is `a·1 + b·P + b̄·P²` (`HermitianCommutant`), and the columns
of `V` are its eigenvectors (`ExpStage1` diagonalises `D` with the same `V`).  So the chain is
`U_PMNS e₁ = U_ω† (U_ν e₁) = U_ω† u`, and only the last step is this file.

**Reading.**  This is mathematics: the group, its representations, and an
eigenvector computation.  It is not a claim that the cube's symmetries are the
flavour symmetry of nature; that identification is the separate input of the
preregistration files.
-/

noncomputable section

open Matrix

namespace CubeToSU3.FlavourA4

open CubeToSU3

/-! ## 1. The generators as matrices -/

section Generators

variable {R : Type*} [CommRing R]

/-- `P (x, y, z) = (y, z, x)`. -/
def Pm : Matrix (Fin 3) (Fin 3) R := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

/-- `X = diag(1, -1, -1)`: flip the second and third coordinates. -/
def Xm : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, -1, 0; 0, 0, -1]

/-- `T (x, y, z) = (x, z, y)`: swap the second and third coordinates. -/
def Tm : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

/-- `XT (x, y, z) = (x, -z, -y)`. -/
def XTm : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, 0, -1; 0, -1, 0]

theorem Pm_mulVec (a : Fin 3 → R) : Pm *ᵥ a = ![a 1, a 2, a 0] := by
  ext i
  fin_cases i <;>
    simp [Pm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]

theorem Xm_mulVec (a : Fin 3 → R) : Xm *ᵥ a = ![a 0, -a 1, -a 2] := by
  ext i
  fin_cases i <;>
    simp [Xm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]

theorem Tm_mulVec (a : Fin 3 → R) : Tm *ᵥ a = ![a 0, a 2, a 1] := by
  ext i
  fin_cases i <;>
    simp [Tm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]

theorem XTm_mulVec (a : Fin 3 → R) : XTm *ᵥ a = ![a 0, -a 2, -a 1] := by
  ext i
  fin_cases i <;>
    simp [XTm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]

/-- `XT` is the product `X · T`. -/
theorem Xm_mul_Tm : (Xm : Matrix (Fin 3) (Fin 3) R) * Tm = XTm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Xm, Tm, XTm, Matrix.mul_apply, Fin.sum_univ_three]

end Generators

/-! ## 2. These are the cube's `P`, `X`, `T` of `CubeS4`

A vertex `v : Fin 8` has coordinates `±1`: bit 2 is `x`, bit 1 is `y`, bit 0 is
`z` (as in `CubeS4`), with `1 ↦ +1` and `0 ↦ -1`. -/

/-- The `±1` coordinates of a cube vertex. -/
def sgn (v : Fin 8) (i : Fin 3) : ℤ := if CubeS4.bitv v (2 - i.val) = 1 then 1 else -1

theorem sgn_P_aux : ∀ v : Fin 8,
    sgn (CubeS4.ap CubeS4.P v) 0 = sgn v 1 ∧ sgn (CubeS4.ap CubeS4.P v) 1 = sgn v 2 ∧
      sgn (CubeS4.ap CubeS4.P v) 2 = sgn v 0 := by
  intro v
  fin_cases v <;> decide

theorem sgn_X_aux : ∀ v : Fin 8,
    sgn (CubeS4.ap CubeS4.X v) 0 = sgn v 0 ∧ sgn (CubeS4.ap CubeS4.X v) 1 = -sgn v 1 ∧
      sgn (CubeS4.ap CubeS4.X v) 2 = -sgn v 2 := by
  intro v
  fin_cases v <;> decide

theorem sgn_T_aux : ∀ v : Fin 8,
    sgn (CubeS4.ap CubeS4.T v) 0 = sgn v 0 ∧ sgn (CubeS4.ap CubeS4.T v) 1 = sgn v 2 ∧
      sgn (CubeS4.ap CubeS4.T v) 2 = sgn v 1 := by
  intro v
  fin_cases v <;> decide

/-- `CubeS4.P` on vertices is the matrix `Pm` on their coordinates. -/
theorem P_eq_cube (v : Fin 8) :
    sgn (CubeS4.ap CubeS4.P v) = (Pm : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ sgn v := by
  rw [Pm_mulVec]
  obtain ⟨h0, h1, h2⟩ := sgn_P_aux v
  ext i
  fin_cases i <;> simp [h0, h1, h2]

/-- `CubeS4.X` on vertices is the matrix `Xm` on their coordinates. -/
theorem X_eq_cube (v : Fin 8) :
    sgn (CubeS4.ap CubeS4.X v) = (Xm : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ sgn v := by
  rw [Xm_mulVec]
  obtain ⟨h0, h1, h2⟩ := sgn_X_aux v
  ext i
  fin_cases i <;> simp [h0, h1, h2]

/-- `CubeS4.T` on vertices is the matrix `Tm` on their coordinates. -/
theorem T_eq_cube (v : Fin 8) :
    sgn (CubeS4.ap CubeS4.T v) = (Tm : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ sgn v := by
  rw [Tm_mulVec]
  obtain ⟨h0, h1, h2⟩ := sgn_T_aux v
  ext i
  fin_cases i <;> simp [h0, h1, h2]

theorem ap_comp_XT : ∀ v : Fin 8,
    CubeS4.ap (CubeS4.comp CubeS4.X CubeS4.T) v = CubeS4.ap CubeS4.X (CubeS4.ap CubeS4.T v) := by
  intro v
  fin_cases v <;> decide

/-- The residual generator `XT` (the word `"XT"` of `CubeS4.words24`) on vertices is
    the matrix `XTm` on their coordinates. -/
theorem XT_eq_cube (v : Fin 8) :
    sgn (CubeS4.ap (CubeS4.comp CubeS4.X CubeS4.T) v) =
      (XTm : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ sgn v := by
  rw [ap_comp_XT, X_eq_cube, T_eq_cube, Matrix.mulVec_mulVec, Xm_mul_Tm]

/-! ## 3. `3 ⊗ 3 = 1 ⊕ 1′ ⊕ 1″ ⊕ 3_s ⊕ 3_a` -/

section Tensor

variable {R : Type*} [CommRing R]

/-- The invariant singlet `1`. -/
def sing (a b : Fin 3 → R) : R := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- The singlet `1′`, on which `P` acts by `ω`. -/
def sing' (ω : R) (a b : Fin 3 → R) : R := a 0 * b 0 + ω ^ 2 * (a 1 * b 1) + ω * (a 2 * b 2)

/-- The singlet `1″`, on which `P` acts by `ω²`. -/
def sing'' (ω : R) (a b : Fin 3 → R) : R := a 0 * b 0 + ω * (a 1 * b 1) + ω ^ 2 * (a 2 * b 2)

/-- The symmetric triplet `3_s`. -/
def tripS (a b : Fin 3 → R) : Fin 3 → R :=
  ![a 1 * b 2 + a 2 * b 1, a 2 * b 0 + a 0 * b 2, a 0 * b 1 + a 1 * b 0]

/-- The antisymmetric triplet `3_a = a × b`. -/
def tripA (a b : Fin 3 → R) : Fin 3 → R :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem sing_P (a b : Fin 3 → R) : sing (Pm *ᵥ a) (Pm *ᵥ b) = sing a b := by
  rw [Pm_mulVec, Pm_mulVec]
  simp [sing]
  ring

theorem sing_X (a b : Fin 3 → R) : sing (Xm *ᵥ a) (Xm *ᵥ b) = sing a b := by
  rw [Xm_mulVec, Xm_mulVec]
  simp [sing]

theorem sing'_P (ω : R) (hω : ω ^ 2 + ω + 1 = 0) (a b : Fin 3 → R) :
    sing' ω (Pm *ᵥ a) (Pm *ᵥ b) = ω * sing' ω a b := by
  rw [Pm_mulVec, Pm_mulVec]
  simp [sing']
  linear_combination (-(ω - 1) * (a 1 * b 1)) * hω

theorem sing'_X (ω : R) (a b : Fin 3 → R) : sing' ω (Xm *ᵥ a) (Xm *ᵥ b) = sing' ω a b := by
  rw [Xm_mulVec, Xm_mulVec]
  simp [sing']

theorem sing''_P (ω : R) (hω : ω ^ 2 + ω + 1 = 0) (a b : Fin 3 → R) :
    sing'' ω (Pm *ᵥ a) (Pm *ᵥ b) = ω ^ 2 * sing'' ω a b := by
  rw [Pm_mulVec, Pm_mulVec]
  simp [sing'']
  linear_combination (-(ω - 1) * (a 1 * b 1 + ω * (a 2 * b 2))) * hω

theorem sing''_X (ω : R) (a b : Fin 3 → R) :
    sing'' ω (Xm *ᵥ a) (Xm *ᵥ b) = sing'' ω a b := by
  rw [Xm_mulVec, Xm_mulVec]
  simp [sing'']

theorem tripS_P (a b : Fin 3 → R) : tripS (Pm *ᵥ a) (Pm *ᵥ b) = Pm *ᵥ tripS a b := by
  rw [Pm_mulVec, Pm_mulVec, Pm_mulVec]
  ext i
  fin_cases i <;> simp [tripS]

theorem tripS_X (a b : Fin 3 → R) : tripS (Xm *ᵥ a) (Xm *ᵥ b) = Xm *ᵥ tripS a b := by
  rw [Xm_mulVec, Xm_mulVec, Xm_mulVec]
  ext i
  fin_cases i <;> simp [tripS] <;> ring

theorem tripA_P (a b : Fin 3 → R) : tripA (Pm *ᵥ a) (Pm *ᵥ b) = Pm *ᵥ tripA a b := by
  rw [Pm_mulVec, Pm_mulVec, Pm_mulVec]
  ext i
  fin_cases i <;> simp [tripA]

theorem tripA_X (a b : Fin 3 → R) : tripA (Xm *ᵥ a) (Xm *ᵥ b) = Xm *ᵥ tripA a b := by
  rw [Xm_mulVec, Xm_mulVec, Xm_mulVec]
  ext i
  fin_cases i <;> simp [tripA] <;> ring

/-- The three singlets give back the diagonal products `3 aᵢbᵢ`. -/
theorem singlets_reconstruct (ω : R) (hω : ω ^ 2 + ω + 1 = 0) (a b : Fin 3 → R) :
    3 * (a 0 * b 0) = sing a b + sing' ω a b + sing'' ω a b ∧
    3 * (a 1 * b 1) = sing a b + ω * sing' ω a b + ω ^ 2 * sing'' ω a b ∧
    3 * (a 2 * b 2) = sing a b + ω ^ 2 * sing' ω a b + ω * sing'' ω a b := by
  unfold sing sing' sing''
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-(a 1 * b 1) - a 2 * b 2) * hω
  · linear_combination (-(a 0 * b 0) - 2 * (a 1 * b 1) * ω + 2 * (a 1 * b 1)
      - (a 2 * b 2) * ω ^ 2 + (a 2 * b 2) * ω - a 2 * b 2) * hω
  · linear_combination (-(a 0 * b 0) - (a 1 * b 1) * ω ^ 2 + (a 1 * b 1) * ω - a 1 * b 1
      - 2 * (a 2 * b 2) * ω + 2 * (a 2 * b 2)) * hω

/-- The two triplets give back the off-diagonal products `2 aᵢbⱼ`. -/
theorem triplets_reconstruct (a b : Fin 3 → R) :
    2 * (a 1 * b 2) = tripS a b 0 + tripA a b 0 ∧
    2 * (a 2 * b 1) = tripS a b 0 - tripA a b 0 ∧
    2 * (a 2 * b 0) = tripS a b 1 + tripA a b 1 ∧
    2 * (a 0 * b 2) = tripS a b 1 - tripA a b 1 ∧
    2 * (a 0 * b 1) = tripS a b 2 + tripA a b 2 ∧
    2 * (a 1 * b 0) = tripS a b 2 - tripA a b 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [tripS, tripA] <;> ring

/-- **`3 ⊗ 3 = 1 ⊕ 1′ ⊕ 1″ ⊕ 3_s ⊕ 3_a`.**  Under `P` the singlets pick up
    `1`, `ω`, `ω²` and under `X` nothing; both triplets transform like `a` itself;
    and the nine products `aᵢbⱼ` are recovered from the nine components (up to
    the factors `3` and `2`), so these pieces exhaust `3 ⊗ 3`.  Dimensions:
    `1 + 1 + 1 + 3 + 3 = 9`. -/
theorem tensor_decomposition (ω : R) (hω : ω ^ 2 + ω + 1 = 0) (a b : Fin 3 → R) :
    (sing (Pm *ᵥ a) (Pm *ᵥ b) = sing a b ∧ sing (Xm *ᵥ a) (Xm *ᵥ b) = sing a b) ∧
    (sing' ω (Pm *ᵥ a) (Pm *ᵥ b) = ω * sing' ω a b ∧
      sing' ω (Xm *ᵥ a) (Xm *ᵥ b) = sing' ω a b) ∧
    (sing'' ω (Pm *ᵥ a) (Pm *ᵥ b) = ω ^ 2 * sing'' ω a b ∧
      sing'' ω (Xm *ᵥ a) (Xm *ᵥ b) = sing'' ω a b) ∧
    (tripS (Pm *ᵥ a) (Pm *ᵥ b) = Pm *ᵥ tripS a b ∧
      tripS (Xm *ᵥ a) (Xm *ᵥ b) = Xm *ᵥ tripS a b) ∧
    (tripA (Pm *ᵥ a) (Pm *ᵥ b) = Pm *ᵥ tripA a b ∧
      tripA (Xm *ᵥ a) (Xm *ᵥ b) = Xm *ᵥ tripA a b) ∧
    (3 * (a 0 * b 0) = sing a b + sing' ω a b + sing'' ω a b ∧
      3 * (a 1 * b 1) = sing a b + ω * sing' ω a b + ω ^ 2 * sing'' ω a b ∧
      3 * (a 2 * b 2) = sing a b + ω ^ 2 * sing' ω a b + ω * sing'' ω a b) ∧
    (2 * (a 1 * b 2) = tripS a b 0 + tripA a b 0 ∧
      2 * (a 2 * b 1) = tripS a b 0 - tripA a b 0 ∧
      2 * (a 2 * b 0) = tripS a b 1 + tripA a b 1 ∧
      2 * (a 0 * b 2) = tripS a b 1 - tripA a b 1 ∧
      2 * (a 0 * b 1) = tripS a b 2 + tripA a b 2 ∧
      2 * (a 1 * b 0) = tripS a b 2 - tripA a b 2) :=
  ⟨⟨sing_P a b, sing_X a b⟩, ⟨sing'_P ω hω a b, sing'_X ω a b⟩,
    ⟨sing''_P ω hω a b, sing''_X ω a b⟩, ⟨tripS_P a b, tripS_X a b⟩,
    ⟨tripA_P a b, tripA_X a b⟩, singlets_reconstruct ω hω a b, triplets_reconstruct a b⟩

end Tensor

/-- `ExpStage1`'s `om = exp(2πi/3)` is a primitive cube root of unity. -/
theorem om_rel : Lattice.om ^ 2 + Lattice.om + 1 = 0 := by
  linear_combination Lattice.om_sq + Lattice.one_add_om_add_om2

/-! ## 4. Multiplicities: each singlet once, the triplet twice

A bilinear form is `aᵀ C b`.  It picks up the factor `χ` under `P` and is
invariant under `X` exactly when `Pᵀ C P = χ C` and `Xᵀ C X = C`.  A bilinear map
`3 × 3 → 3` has components `aᵀ Cₖ b`; it commutes with `P` and `X` exactly when
`Pᵀ Cₖ P = Cₖ₊₁` (since `(P v)ₖ = vₖ₊₁`) and `Xᵀ Cₖ X = xₖ Cₖ` with
`x = (1, -1, -1)`. -/

/-- `aᵀ C b` lies in the one-dimensional representation where `P` acts by `χ`. -/
def IsSingletForm (χ : ℂ) (C : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  Pmᵀ * C * Pm = χ • C ∧ Xmᵀ * C * Xm = C

theorem Pm_transpose : (Pm : Matrix (Fin 3) (Fin 3) ℂ)ᵀ = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pm, Matrix.vecHead, Matrix.vecTail]

theorem Xm_transpose : (Xm : Matrix (Fin 3) (Fin 3) ℂ)ᵀ = Xm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Xm, Matrix.vecHead, Matrix.vecTail]

section Multiplicity

variable (C : Matrix (Fin 3) (Fin 3) ℂ)

/-- `(Pᵀ C P)ᵢⱼ = C_{i-1, j-1}`. -/
theorem PtCP :
    Pmᵀ * C * Pm = !![C 2 2, C 2 0, C 2 1; C 0 2, C 0 0, C 0 1; C 1 2, C 1 0, C 1 1] := by
  rw [Pm_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Pm, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct,
      Matrix.vecHead, Matrix.vecTail]

/-- `(Xᵀ C X)ᵢⱼ = xᵢ xⱼ Cᵢⱼ`. -/
theorem XtCX :
    Xmᵀ * C * Xm = !![C 0 0, -C 0 1, -C 0 2; -C 1 0, C 1 1, C 1 2; -C 2 0, C 2 1, C 2 2] := by
  rw [Xm_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Xm, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct,
      Matrix.vecHead, Matrix.vecTail]

/-- **Each singlet occurs once.**  For a cube root of unity `χ`, the forms in the
    representation `χ` are exactly the multiples of `diag(1, χ², χ)`.  For
    `χ = 1` this is `sing`, for `χ = ω` it is `sing'` and for `χ = ω²` it is
    `sing''` (`sing_eq_form`, `sing'_eq_form`, `sing''_eq_form`). -/
theorem singletForm_iff (χ : ℂ) (hχ : χ ^ 3 = 1) :
    IsSingletForm χ C ↔ ∃ c : ℂ, C = !![c, 0, 0; 0, c * χ ^ 2, 0; 0, 0, c * χ] := by
  constructor
  · rintro ⟨hP, hX⟩
    rw [PtCP] at hP
    rw [XtCX] at hX
    have x01 : -C 0 1 = C 0 1 := by simpa using congrFun (congrFun hX 0) 1
    have x02 : -C 0 2 = C 0 2 := by simpa using congrFun (congrFun hX 0) 2
    have x10 : -C 1 0 = C 1 0 := by simpa using congrFun (congrFun hX 1) 0
    have x20 : -C 2 0 = C 2 0 := by simpa using congrFun (congrFun hX 2) 0
    have p00 : C 2 2 = χ * C 0 0 := by simpa using congrFun (congrFun hP 0) 0
    have p11 : C 0 0 = χ * C 1 1 := by simpa using congrFun (congrFun hP 1) 1
    have p12 : C 0 1 = χ * C 1 2 := by simpa using congrFun (congrFun hP 1) 2
    have p21 : C 1 0 = χ * C 2 1 := by simpa using congrFun (congrFun hP 2) 1
    have z01 : C 0 1 = 0 := by linear_combination (-1 / 2 : ℂ) * x01
    have z02 : C 0 2 = 0 := by linear_combination (-1 / 2 : ℂ) * x02
    have z10 : C 1 0 = 0 := by linear_combination (-1 / 2 : ℂ) * x10
    have z20 : C 2 0 = 0 := by linear_combination (-1 / 2 : ℂ) * x20
    have z12 : C 1 2 = 0 := by
      linear_combination (-χ ^ 2) * p12 + χ ^ 2 * z01 - C 1 2 * hχ
    have z21 : C 2 1 = 0 := by
      linear_combination (-χ ^ 2) * p21 + χ ^ 2 * z10 - C 2 1 * hχ
    have d11 : C 1 1 = C 0 0 * χ ^ 2 := by
      linear_combination (-χ ^ 2) * p11 - C 1 1 * hχ
    have d22 : C 2 2 = C 0 0 * χ := by linear_combination p00
    refine ⟨C 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [z01, z02, z10, z20, z12, z21, d11, d22]
  · rintro ⟨c, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [PtCP]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;>
        first
        | ring1
        | linear_combination (-c) * hχ
    · rw [XtCX]
      ext i j
      fin_cases i <;> fin_cases j <;> simp

/-- **Allowed mass terms without flavons.**  The bilinear forms invariant under the
    whole group are the multiples of `a₁b₁ + a₂b₂ + a₃b₃`. -/
theorem invariant_form_iff :
    IsSingletForm 1 C ↔ ∃ c : ℂ, C = c • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [singletForm_iff C 1 (one_pow 3)]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

end Multiplicity

/-- `sing` is the form of `diag(1, 1, 1)`. -/
theorem sing_eq_form (a b : Fin 3 → ℂ) :
    sing a b = a ⬝ᵥ (!![1, 0, 0; 0, 1, 0; 0, 0, 1] *ᵥ b) := by
  simp [sing, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecHead,
    Matrix.vecTail] <;> ring

/-- `sing'` is the form of `diag(1, ω², ω)`. -/
theorem sing'_eq_form (ω : ℂ) (a b : Fin 3 → ℂ) :
    sing' ω a b = a ⬝ᵥ (!![1, 0, 0; 0, ω ^ 2, 0; 0, 0, ω] *ᵥ b) := by
  simp [sing', Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecHead,
    Matrix.vecTail] <;> ring

/-- `sing''` is the form of `diag(1, ω, ω²)`. -/
theorem sing''_eq_form (ω : ℂ) (a b : Fin 3 → ℂ) :
    sing'' ω a b = a ⬝ᵥ (!![1, 0, 0; 0, ω, 0; 0, 0, ω ^ 2] *ᵥ b) := by
  simp [sing'', Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecHead,
    Matrix.vecTail] <;> ring

/-- The coefficient matrices of the general equivariant map `3 × 3 → 3`:
    component `k` is `aᵀ (tc s t k) b`. -/
def tc (s t : ℂ) : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![0, 0, 0; 0, 0, s; 0, t, 0], !![0, 0, t; 0, 0, 0; s, 0, 0], !![0, s, 0; t, 0, 0; 0, 0, 0]]

/-- Component `k` of a bilinear map `3 × 3 → 3` is `aᵀ Cₖ b`; this says the map
    commutes with `P` and `X`. -/
def IsTripletMap (C0 C1 C2 : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  Pmᵀ * C0 * Pm = C1 ∧ Pmᵀ * C1 * Pm = C2 ∧ Pmᵀ * C2 * Pm = C0 ∧
    Xmᵀ * C0 * Xm = C0 ∧ Xmᵀ * C1 * Xm = -C1 ∧ Xmᵀ * C2 * Xm = -C2

/-- **The triplet occurs twice.**  The equivariant bilinear maps `3 × 3 → 3` are
    exactly the two-parameter family `tc s t`. -/
theorem tripletMap_iff (C0 C1 C2 : Matrix (Fin 3) (Fin 3) ℂ) :
    IsTripletMap C0 C1 C2 ↔
      ∃ s t : ℂ, C0 = tc s t 0 ∧ C1 = tc s t 1 ∧ C2 = tc s t 2 := by
  constructor
  · rintro ⟨hP0, hP1, -, hX0, hX1, -⟩
    have hC1 : C1 = Pmᵀ * C0 * Pm := hP0.symm
    have hC2 : C2 = Pmᵀ * C1 * Pm := hP1.symm
    have hP0' := hP0
    rw [PtCP] at hP0'
    rw [XtCX] at hX0 hX1
    have x01 : -C0 0 1 = C0 0 1 := by simpa using congrFun (congrFun hX0 0) 1
    have x02 : -C0 0 2 = C0 0 2 := by simpa using congrFun (congrFun hX0 0) 2
    have x10 : -C0 1 0 = C0 1 0 := by simpa using congrFun (congrFun hX0 1) 0
    have x20 : -C0 2 0 = C0 2 0 := by simpa using congrFun (congrFun hX0 2) 0
    have a00 : C1 0 0 = -C1 0 0 := by simpa using congrFun (congrFun hX1 0) 0
    have a11 : C1 1 1 = -C1 1 1 := by simpa using congrFun (congrFun hX1 1) 1
    have a22 : C1 2 2 = -C1 2 2 := by simpa using congrFun (congrFun hX1 2) 2
    have b00 : C0 2 2 = C1 0 0 := by simpa using congrFun (congrFun hP0' 0) 0
    have b11 : C0 0 0 = C1 1 1 := by simpa using congrFun (congrFun hP0' 1) 1
    have b22 : C0 1 1 = C1 2 2 := by simpa using congrFun (congrFun hP0' 2) 2
    have z01 : C0 0 1 = 0 := by linear_combination (-1 / 2 : ℂ) * x01
    have z02 : C0 0 2 = 0 := by linear_combination (-1 / 2 : ℂ) * x02
    have z10 : C0 1 0 = 0 := by linear_combination (-1 / 2 : ℂ) * x10
    have z20 : C0 2 0 = 0 := by linear_combination (-1 / 2 : ℂ) * x20
    have z22 : C0 2 2 = 0 := by linear_combination b00 + (1 / 2 : ℂ) * a00
    have z00 : C0 0 0 = 0 := by linear_combination b11 + (1 / 2 : ℂ) * a11
    have z11 : C0 1 1 = 0 := by linear_combination b22 + (1 / 2 : ℂ) * a22
    have hC0 : C0 = tc (C0 1 2) (C0 2 1) 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [tc, z00, z01, z02, z10, z11, z20, z22]
    have hC1' : C1 = tc (C0 1 2) (C0 2 1) 1 := by
      rw [hC1, PtCP]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [tc, z00, z01, z02, z10, z11, z20, z22]
    refine ⟨C0 1 2, C0 2 1, hC0, hC1', ?_⟩
    rw [hC2, hC1', PtCP]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tc]
  · rintro ⟨s, t, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [PtCP]; ext i j; fin_cases i <;> fin_cases j <;> simp [tc]
    · rw [PtCP]; ext i j; fin_cases i <;> fin_cases j <;> simp [tc]
    · rw [PtCP]; ext i j; fin_cases i <;> fin_cases j <;> simp [tc]
    · rw [XtCX]; ext i j; fin_cases i <;> fin_cases j <;> simp [tc]
    · rw [XtCX]; ext i j; fin_cases i <;> fin_cases j <;> simp [tc]
    · rw [XtCX]; ext i j; fin_cases i <;> fin_cases j <;> simp [tc]

/-- `3_s` is the member `s = t = 1` of the family. -/
theorem tripS_tc (a b : Fin 3 → ℂ) (k : Fin 3) : tripS a b k = a ⬝ᵥ (tc 1 1 k *ᵥ b) := by
  fin_cases k <;>
    simp [tripS, tc, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecHead,
      Matrix.vecTail] <;> ring

/-- `3_a` is the member `s = 1, t = -1` of the family. -/
theorem tripA_tc (a b : Fin 3 → ℂ) (k : Fin 3) : tripA a b k = a ⬝ᵥ (tc 1 (-1) k *ᵥ b) := by
  fin_cases k <;>
    simp [tripA, tc, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecHead,
      Matrix.vecTail] <;> ring

/-- Every member of the family is a combination of `3_s` and `3_a`. -/
theorem tc_span (s t : ℂ) (k : Fin 3) :
    tc s t k = ((s + t) / 2) • tc 1 1 k + ((s - t) / 2) • tc 1 (-1) k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [tc] <;> ring

/-! ## 5. The triplet is irreducible -/

theorem Pm_mul (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Pm * M = !![M 1 0, M 1 1, M 1 2; M 2 0, M 2 1, M 2 2; M 0 0, M 0 1, M 0 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pm, Matrix.mul_apply, Fin.sum_univ_three]

theorem mul_Pm (M : Matrix (Fin 3) (Fin 3) ℂ) :
    M * Pm = !![M 0 2, M 0 0, M 0 1; M 1 2, M 1 0, M 1 1; M 2 2, M 2 0, M 2 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pm, Matrix.mul_apply, Fin.sum_univ_three]

theorem Xm_mul (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Xm * M = !![M 0 0, M 0 1, M 0 2; -M 1 0, -M 1 1, -M 1 2; -M 2 0, -M 2 1, -M 2 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Xm, Matrix.mul_apply, Fin.sum_univ_three]

theorem mul_Xm (M : Matrix (Fin 3) (Fin 3) ℂ) :
    M * Xm = !![M 0 0, -M 0 1, -M 0 2; M 1 0, -M 1 1, -M 1 2; M 2 0, -M 2 1, -M 2 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Xm, Matrix.mul_apply, Fin.sum_univ_three]

/-- **Schur for the triplet.**  A matrix commuting with `P` and `X` is a scalar,
    so the unbroken group allows only one common mass (compare
    `CubeFlavourNoGo.S4_commutant_scalar` for `S₄`). -/
theorem commutant_PX (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (Pm * M = M * Pm ∧ Xm * M = M * Xm) ↔
      ∃ c : ℂ, M = c • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  constructor
  · rintro ⟨hP, hX⟩
    rw [Pm_mul, mul_Pm] at hP
    rw [Xm_mul, mul_Xm] at hX
    have q01 : M 0 1 = -M 0 1 := by simpa using congrFun (congrFun hX 0) 1
    have q02 : M 0 2 = -M 0 2 := by simpa using congrFun (congrFun hX 0) 2
    have q10 : -M 1 0 = M 1 0 := by simpa using congrFun (congrFun hX 1) 0
    have q20 : -M 2 0 = M 2 0 := by simpa using congrFun (congrFun hX 2) 0
    have d11 : M 1 1 = M 0 0 := by simpa using congrFun (congrFun hP 0) 1
    have p02 : M 1 2 = M 0 1 := by simpa using congrFun (congrFun hP 0) 2
    have p11 : M 2 1 = M 1 0 := by simpa using congrFun (congrFun hP 1) 1
    have p12 : M 2 2 = M 1 1 := by simpa using congrFun (congrFun hP 1) 2
    have z01 : M 0 1 = 0 := by linear_combination (1 / 2 : ℂ) * q01
    have z02 : M 0 2 = 0 := by linear_combination (1 / 2 : ℂ) * q02
    have z10 : M 1 0 = 0 := by linear_combination (-1 / 2 : ℂ) * q10
    have z20 : M 2 0 = 0 := by linear_combination (-1 / 2 : ℂ) * q20
    have z12 : M 1 2 = 0 := by linear_combination p02 + z01
    have z21 : M 2 1 = 0 := by linear_combination p11 + z10
    have d22 : M 2 2 = M 0 0 := by linear_combination p12 + d11
    refine ⟨M 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.one_apply, z01, z02, z10, z20, z12, z21, d11, d22]
  · rintro ⟨c, rfl⟩
    constructor <;> simp [Matrix.mul_smul, Matrix.smul_mul]

/-! ## 6. The residual symmetry `XT` -/

section Residual

variable {R : Type*} [CommRing R]

theorem XTm_transpose : (XTm : Matrix (Fin 3) (Fin 3) R)ᵀ = XTm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [XTm]

theorem XTm_mul_self : (XTm : Matrix (Fin 3) (Fin 3) R) * XTm = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [XTm, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

theorem XTm_mul (M : Matrix (Fin 3) (Fin 3) R) :
    XTm * M = !![M 0 0, M 0 1, M 0 2; -M 2 0, -M 2 1, -M 2 2; -M 1 0, -M 1 1, -M 1 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [XTm, Matrix.mul_apply, Fin.sum_univ_three]

theorem mul_XTm (M : Matrix (Fin 3) (Fin 3) R) :
    M * XTm = !![M 0 0, -M 0 2, -M 0 1; M 1 0, -M 1 2, -M 1 1; M 2 0, -M 2 2, -M 2 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [XTm, Matrix.mul_apply, Fin.sum_univ_three]

/-- For a (Majorana) mass matrix, invariance `XTᵀ M XT = M` is commuting with `XT`. -/
theorem XT_invariant_iff_commute (M : Matrix (Fin 3) (Fin 3) R) :
    XTmᵀ * M * XTm = M ↔ XTm * M = M * XTm := by
  constructor
  · intro h
    calc XTm * M = XTm * (XTmᵀ * M * XTm) := by rw [h]
      _ = XTm * XTmᵀ * M * XTm := by simp only [Matrix.mul_assoc]
      _ = M * XTm := by rw [XTm_transpose, XTm_mul_self, Matrix.one_mul]
  · intro h
    rw [XTm_transpose, h, Matrix.mul_assoc, XTm_mul_self, Matrix.mul_one]

/-- **`(0, 1, 1)` is an eigenvector of every matrix commuting with `XT`**, with
    eigenvalue `M₂₂ + M₂₃`. -/
theorem XT_commute_eigen (M : Matrix (Fin 3) (Fin 3) R) (h : XTm * M = M * XTm) :
    M *ᵥ ![0, 1, 1] = (M 1 1 + M 1 2) • ![0, 1, 1] := by
  rw [XTm_mul, mul_XTm] at h
  have e01 : M 0 1 = -M 0 2 := by simpa using congrFun (congrFun h 0) 1
  have e21 : M 2 1 = M 1 2 := by simpa using congrFun (congrFun h 1) 1
  have e22 : M 2 2 = M 1 1 := by simpa using congrFun (congrFun h 1) 2
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail,
      e01, e21, e22] <;> ring

/-- The same, stated for an `XT`-invariant mass matrix. -/
theorem XT_invariant_eigen (M : Matrix (Fin 3) (Fin 3) R) (h : XTmᵀ * M * XTm = M) :
    M *ᵥ ![0, 1, 1] = (M 1 1 + M 1 2) • ![0, 1, 1] :=
  XT_commute_eigen M ((XT_invariant_iff_commute M).1 h)

end Residual

/-- `XT` is a reflection: determinant `-1`. -/
theorem det_XTm : (XTm : Matrix (Fin 3) (Fin 3) ℂ).det = -1 := by
  rw [Matrix.det_fin_three]
  norm_num [XTm]

/-- **The `-1` eigenspace of `XT` is the line through `(0, 1, 1)`.** -/
theorem XT_odd_iff (u : Fin 3 → ℂ) : XTm *ᵥ u = -u ↔ ∃ t : ℂ, u = t • ![0, 1, 1] := by
  rw [XTm_mulVec]
  constructor
  · intro h
    have e0 : u 0 = -u 0 := by simpa using congrFun h 0
    have e1 : u 2 = u 1 := by simpa using congrFun h 1
    have z0 : u 0 = 0 := by linear_combination (1 / 2 : ℂ) * e0
    refine ⟨u 1, ?_⟩
    ext i
    fin_cases i <;> simp [z0, e1]
  · rintro ⟨t, rfl⟩
    ext i
    fin_cases i <;> simp

/-! ## 7. The TM1 column -/

/-- `U_ω = V / √3`: columns `(1,1,1)/√3`, `(1,ω,ω²)/√3`, `(1,ω²,ω)/√3`. -/
def Uω : Matrix (Fin 3) (Fin 3) ℂ := ((Real.sqrt 3)⁻¹ : ℝ) • Lattice.Vmat

theorem Vmat_conjTranspose_eq : Lattice.Vmatᴴ = (3 : ℂ) • Lattice.Wmat := by
  rw [Lattice.Wmat_eq_conjTranspose, smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℂ) ≠ 0),
    one_smul]

/-- `V† (0, 1, 1) = (2, -1, -1)`: this is where `1 + ω + ω² = 0` enters. -/
theorem Vmat_conjTranspose_011 : Lattice.Vmatᴴ *ᵥ ![0, 1, 1] = ![2, -1, -1] := by
  rw [Vmat_conjTranspose_eq, Matrix.smul_mulVec_assoc]
  ext i
  fin_cases i <;>
    simp [Lattice.Wmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    first
    | ring1
    | linear_combination Lattice.one_add_om_add_om2

theorem Uω_conjTranspose : Uωᴴ = ((Real.sqrt 3)⁻¹ : ℝ) • Lattice.Vmatᴴ := by
  unfold Uω
  rw [Matrix.conjTranspose_smul, star_trivial]

/-- `U_ω† (0, 1, 1) = (2, -1, -1) / √3`. -/
theorem Uω_conjTranspose_011 :
    Uωᴴ *ᵥ ![0, 1, 1] = ((Real.sqrt 3)⁻¹ : ℝ) • ![(2 : ℂ), -1, -1] := by
  rw [Uω_conjTranspose, Matrix.smul_mulVec_assoc, Vmat_conjTranspose_011]

/-- **The TM1 column.**  Let `u` be a unit vector that `XT` sends to `-u` (by
    `XT_invariant_eigen` it is an eigenvector of every `XT`-invariant mass matrix).
    Then `U_ω† u`, the first column of `U_PMNS = U_ω† U_ν` when `u` is the first
    column of `U_ν`, has squared moduli `(2/3, 1/6, 1/6)`. -/
theorem tm1_first_column (u : Fin 3 → ℂ) (hodd : XTm *ᵥ u = -u)
    (hunit : Complex.normSq (u 0) + Complex.normSq (u 1) + Complex.normSq (u 2) = 1) :
    Complex.normSq ((Uωᴴ *ᵥ u) 0) = 2 / 3 ∧
      Complex.normSq ((Uωᴴ *ᵥ u) 1) = 1 / 6 ∧
      Complex.normSq ((Uωᴴ *ᵥ u) 2) = 1 / 6 := by
  obtain ⟨t, rfl⟩ := (XT_odd_iff u).1 hodd
  have ht : Complex.normSq t = 1 / 2 := by
    simp at hunit
    linarith
  have hr : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (1 / 3 : ℝ) := by
    rw [← mul_inv, Lattice.sqrt3_mul_self]
    norm_num
  have h2 : Complex.normSq 2 = 4 := by norm_num [Complex.normSq_apply]
  rw [Matrix.mulVec_smul, Uω_conjTranspose_011]
  have e0 : (t • ((Real.sqrt 3)⁻¹ • ![(2 : ℂ), -1, -1])) 0 =
      t * ((((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * 2) := by simp
  have e1 : (t • ((Real.sqrt 3)⁻¹ • ![(2 : ℂ), -1, -1])) 1 =
      t * ((((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * (-1)) := by simp
  have e2 : (t • ((Real.sqrt 3)⁻¹ • ![(2 : ℂ), -1, -1])) 2 =
      t * ((((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * (-1)) := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e0, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, hr, ht, h2]
    norm_num
  · rw [e1, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, hr, ht,
      Complex.normSq_neg, Complex.normSq_one]
    norm_num
  · rw [e2, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, hr, ht,
      Complex.normSq_neg, Complex.normSq_one]
    norm_num

/-- **(R1).**  With the PDG parametrisation `|U_e1|² = c₁₂² c₁₃²`, the TM1 value
    `2/3` gives `sin²θ₁₂ = 1 - 2/(3 cos²θ₁₃)`. -/
theorem tm1_sin_sq_theta12 {c12 s12 c13 : ℝ} (hc13 : c13 ≠ 0)
    (hpy : c12 ^ 2 + s12 ^ 2 = 1) (h : c12 ^ 2 * c13 ^ 2 = 2 / 3) :
    s12 ^ 2 = 1 - 2 / (3 * c13 ^ 2) := by
  have hc : c13 ^ 2 ≠ 0 := pow_ne_zero 2 hc13
  have key : 2 / (3 * c13 ^ 2) = c12 ^ 2 := by
    rw [div_eq_iff (mul_ne_zero three_ne_zero hc)]
    linear_combination -3 * h
  rw [key]
  linarith

/-- **Summary of the flavour step.**  `3 ⊗ 3` has each singlet once and the
    triplet twice; the only fully invariant mass term is `a₁b₁ + a₂b₂ + a₃b₃`;
    every `XT`-invariant mass matrix has `(0, 1, 1)` as an eigenvector; and that
    direction, seen through `U_ω`, is the TM1 column `(2/3, 1/6, 1/6)`. -/
theorem flavour_step_summary :
    (∀ C : Matrix (Fin 3) (Fin 3) ℂ,
      IsSingletForm 1 C ↔ ∃ c : ℂ, C = c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
    (∀ C0 C1 C2 : Matrix (Fin 3) (Fin 3) ℂ, IsTripletMap C0 C1 C2 ↔
      ∃ s t : ℂ, C0 = tc s t 0 ∧ C1 = tc s t 1 ∧ C2 = tc s t 2) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) ℂ, XTmᵀ * M * XTm = M →
      M *ᵥ ![0, 1, 1] = (M 1 1 + M 1 2) • ![0, 1, 1]) ∧
    (∀ u : Fin 3 → ℂ, XTm *ᵥ u = -u →
      Complex.normSq (u 0) + Complex.normSq (u 1) + Complex.normSq (u 2) = 1 →
      Complex.normSq ((Uωᴴ *ᵥ u) 0) = 2 / 3 ∧
        Complex.normSq ((Uωᴴ *ᵥ u) 1) = 1 / 6 ∧
        Complex.normSq ((Uωᴴ *ᵥ u) 2) = 1 / 6) :=
  ⟨invariant_form_iff, tripletMap_iff, XT_invariant_eigen, tm1_first_column⟩

end CubeToSU3.FlavourA4
