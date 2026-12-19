import CubeToSU3.CubeInDSpectrum
import CubeToSU3.ExpStage2
import CubeToSU3.SU3SpectralStage5

/-!
# 立方體共軛生成 `su(3)`:從立方體到整個 `SU(3)`

`CubeInDSpectrum` showed that `Core.lean`'s `D` is an element of `su(3)`.  One
element is far from the whole algebra: `D` and its square generate only a
two-dimensional abelian piece.  This file shows that the cube's own symmetries
close the gap.

**The seeds.**

    D = [[0, 1, -1], [-1, 0, 1], [1, -1, 0]]          (= `Dc`)
    B = i (D² + 2·1) = i (J - 1)                       (= `Bc`, `Bc_eq_I_smul`)

`B` is a polynomial in `D`, so `D` and `B` commute (`Dc_mul_Bc_comm`), and the
Lie closure of `{D, B}` alone is just `ℝ D + ℝ B`.

**The symmetries.**  The four diagonal sign matrices of determinant `+1`,

    Q ∈ {diag(1,1,1), diag(1,-1,-1), diag(-1,1,-1), diag(-1,-1,1)},

are the identity and the three half-turns of the cube about the coordinate
axes (`signFlips`, `det_diagonal_signFlip`, `diagonal_signFlip_mul_self`).

**The theorem** (`cubeLieClosure_eq_su3`).  The real Lie closure of the eight
matrices `Q D Q⁻¹`, `Q B Q⁻¹` is the whole of `su(3)`, the eight-dimensional
space of traceless anti-Hermitian `3 × 3` matrices of `CompactSU3Real`.

**The proof is constructive.**

1. `(Q X Q⁻¹)ᵢⱼ = qᵢ qⱼ Xᵢⱼ` (`signConj_apply`).  The four flips satisfy
   `q₀ q₁ q₂ = 1`, so weighting by `qᵢ qⱼ` and averaging over the four flips
   keeps exactly the `(i,j)` and `(j,i)` entries.
2. On `D` this isolates the three real antisymmetric directions
   `Aᵢⱼ = Eᵢⱼ - Eⱼᵢ` (up to a sign that is absorbed); on `B` it isolates the
   three imaginary symmetric directions `Bᵢⱼ = i (Eᵢⱼ + Eⱼᵢ)`
   (`A01_eq_avg` … `S12_eq_avg`).
3. One commutator each gives the two traceless diagonal directions:
   `[Aᵢⱼ, Bᵢⱼ] = 2i (Eᵢᵢ - Eⱼⱼ)` (`bracket_A01_S01`, `bracket_A12_S12`).

That is `3 + 3 + 2 = 8` directions, which span `su(3)`
(`compactMatrixR_eq_sum`).  Only linear averages and two single commutators are
used, so in fact one round of brackets already suffices.

**From the cube to all of `SU(3)`** (`cube_generates_SU3`).  Combined with the
unconditional `expSU3_surjective` of `SU3SpectralStage5`, every element of
`SU(3)` is `exp X` for some `X` in the Lie closure of the cube conjugates.

**Sign convention for the cyclic rotation** (`exp_theta_Dc`, `exp_neg_theta_Dc`).
Let `P(x, y, z) = (y, z, x)`, the matrix of `Cube.P` (`PcycC`).  Then
`D = P - P²` (`Dc_eq_PcycC_sub_sq`) and, at `θ = 2π/(3√3)`,

    exp (θ D) = P,        exp (-θ D) = P⁻¹ = P².

`LatticeNonFlat`'s `PmatM` is `P⁻¹` (`PmatM_eq_PcycC_sq`), and `LinkFromD`'s
`DmatM` is `-D` (`Dc_eq_neg_DmatM`); `ExpStage2.exp_theta_DmatM`, read in
these terms, is exactly `exp (-θ D) = P⁻¹`.

Nothing here is a physical claim.  Numerically, conjugating `D` alone by all
48 signed permutations of the cube spans only three dimensions; it is the pair
`D`, `B` together with the four flips that reaches eight.  (That numerical
remark is not formalized here.)
-/

noncomputable section

set_option maxHeartbeats 1000000

open Matrix Complex

namespace CubeToSU3.Continuous

open CubeToSU3.CubeInD (Dc)

/-! ## The second seed `B = i (D² + 2·1) = i (J − 1)` -/

/-- The second seed, written out: `i` off the diagonal, `0` on it. -/
def Bc : M3C := !![0, I, I; I, 0, I; I, I, 0]

/-- `B` is built from `D` alone: `B = i (D² + 2·1)`.  (`D² = J − 3·1`, so
    `D² + 2·1 = J − 1`.) -/
theorem Bc_eq_I_smul : Bc = I • (Dc * Dc + (2 : ℂ) • (1 : M3C)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Bc, Dc, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
    norm_num

/-- **`D` and `B` commute.**  `B` is a polynomial in `D`, so the Lie closure of
    the two seeds alone is the two-dimensional abelian span `ℝ D + ℝ B`.  The
    cube's sign flips below are what carry it to all eight dimensions. -/
theorem Dc_mul_Bc_comm : Dc * Bc = Bc * Dc := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Bc, Dc, Matrix.mul_apply, Fin.sum_univ_three]

/-! ## The four sign flips of determinant one -/

/-- Conjugation by the diagonal sign matrix `diag q`.  For `q i = ±1` the
    matrix `diag q` is its own inverse, so this is `Q X Q⁻¹`. -/
def signConj (q : Fin 3 → ℂ) (X : M3C) : M3C :=
  Matrix.diagonal q * X * Matrix.diagonal q

theorem signConj_apply (q : Fin 3 → ℂ) (X : M3C) (i j : Fin 3) :
    signConj q X i j = q i * X i j * q j := by
  simp [signConj, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- The four diagonal sign matrices of determinant `+1`: the identity and the
    three half-turns about the coordinate axes.  All four are symmetries of
    the cube `[-1,1]³`. -/
def signFlips : Set (Fin 3 → ℂ) :=
  {![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]}

/-- Each flip is real and squares to one entrywise, so `diag q` is a real
    orthogonal involution. -/
theorem signFlips_entry {q : Fin 3 → ℂ} (hq : q ∈ signFlips) (i : Fin 3) :
    star (q i) = q i ∧ q i * q i = 1 := by
  simp only [signFlips, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp

theorem diagonal_signFlip_mul_self {q : Fin 3 → ℂ} (hq : q ∈ signFlips) :
    Matrix.diagonal q * Matrix.diagonal q = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun i => (signFlips_entry hq i).2)

theorem det_diagonal_signFlip {q : Fin 3 → ℂ} (hq : q ∈ signFlips) :
    (Matrix.diagonal q).det = 1 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [signFlips, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp

/-- Conjugating by a flip keeps a matrix inside `su(3)`. -/
theorem signConj_mem {q : Fin 3 → ℂ} (hq : q ∈ signFlips) {X : M3C}
    (hX : IsSu3R X) : IsSu3R (signConj q X) := by
  constructor
  · ext i j
    have hij := congrArg (fun M : M3C => M i j) hX.1
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at hij
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply, signConj_apply,
      signConj_apply]
    simp only [star_mul', (signFlips_entry hq i).1, (signFlips_entry hq j).1, hij]
    ring
  · have h1 := (signFlips_entry hq 0).2
    have h2 := (signFlips_entry hq 1).2
    have h3 := (signFlips_entry hq 2).2
    have ht := hX.2
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, signConj_apply] at ht ⊢
    linear_combination (X 0 0) * h1 + (X 1 1) * h2 + (X 2 2) * h3 + ht

/-! ## The generating set -/

/-- The eight cube conjugates `Q D Q⁻¹` and `Q B Q⁻¹`, for the four flips
    `Q`. -/
def cubeConjugates : Set M3C :=
  {X | ∃ q ∈ signFlips, X = signConj q Dc ∨ X = signConj q Bc}

theorem Dc_mem : IsSu3R Dc := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Dc, Matrix.conjTranspose_apply, Matrix.neg_apply]
  · simp [Dc, Matrix.trace, Fin.sum_univ_three]

theorem Bc_mem : IsSu3R Bc := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Bc, Matrix.conjTranspose_apply, Matrix.neg_apply]
  · simp [Bc, Matrix.trace, Fin.sum_univ_three]

theorem cubeConjugates_subset : cubeConjugates ⊆ su3Submodule := by
  rintro X ⟨q, hq, rfl | rfl⟩
  · exact signConj_mem hq Dc_mem
  · exact signConj_mem hq Bc_mem

/-! ## su(3) as a real Lie subalgebra of the 3 × 3 complex matrices -/

/-- `su3Submodule`, closed under the matrix commutator (`bracketR_mem`). -/
def su3LieSubalgebra : LieSubalgebra ℝ M3C :=
  { su3Submodule with
    lie_mem' := by
      intro A B hA hB
      have h := bracketR_mem hA hB
      rw [Ring.lie_def]
      exact h }

theorem su3LieSubalgebra_toSubmodule :
    su3LieSubalgebra.toSubmodule = su3Submodule := rfl

/-! ## The eight directions -/

/-- Real antisymmetric directions `Aᵢⱼ = Eᵢⱼ − Eⱼᵢ`. -/
def A01 : M3C := !![0, 1, 0; -1, 0, 0; 0, 0, 0]
def A02 : M3C := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
def A12 : M3C := !![0, 0, 0; 0, 0, 1; 0, -1, 0]
/-- Imaginary symmetric directions `Bᵢⱼ = i (Eᵢⱼ + Eⱼᵢ)`. -/
def S01 : M3C := !![0, I, 0; I, 0, 0; 0, 0, 0]
def S02 : M3C := !![0, 0, I; 0, 0, 0; I, 0, 0]
def S12 : M3C := !![0, 0, 0; 0, 0, I; 0, I, 0]
/-- The two traceless diagonal directions. -/
def Hd01 : M3C := !![I, 0, 0; 0, -I, 0; 0, 0, 0]
def Hd12 : M3C := !![0, 0, 0; 0, I, 0; 0, 0, -I]

/-- The eight-coordinate form of `CompactSU3Real` is the obvious combination
    of the eight directions. -/
theorem compactMatrixR_eq_sum (c : RCoeff8) :
    compactMatrixR c =
      c 0 • Hd01 + c 1 • Hd12 + c 2 • A01 + c 3 • S01 +
        c 4 • A02 + c 5 • S02 + c 6 • A12 + c 7 • S12 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compactMatrixR, Hd01, Hd12, A01, S01, A02, S02, A12, S12,
      Complex.ext_iff]

/-! ### Averaging over the flips isolates one off-diagonal pair

Weighting `Q X Q⁻¹` by `qᵢ qⱼ` and averaging over the four flips leaves only
the `(i,j)` and `(j,i)` entries of `X`, because the four flips satisfy
`q₀ q₁ q₂ = 1`.  On `D` this gives `±Aᵢⱼ`, on `B` it gives `Bᵢⱼ`. -/

abbrev q0 : Fin 3 → ℂ := ![1, 1, 1]
abbrev q1 : Fin 3 → ℂ := ![1, -1, -1]
abbrev q2 : Fin 3 → ℂ := ![-1, 1, -1]
abbrev q3 : Fin 3 → ℂ := ![-1, -1, 1]

theorem A01_eq_avg :
    A01 = (1 / 4 : ℝ) • (signConj q0 Dc - signConj q1 Dc
      - signConj q2 Dc + signConj q3 Dc) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A01, Dc, signConj_apply, Complex.ext_iff] <;> norm_num

theorem A02_eq_avg :
    A02 = (1 / 4 : ℝ) • (-signConj q0 Dc + signConj q1 Dc
      - signConj q2 Dc + signConj q3 Dc) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A02, Dc, signConj_apply, Complex.ext_iff] <;> norm_num

theorem A12_eq_avg :
    A12 = (1 / 4 : ℝ) • (signConj q0 Dc + signConj q1 Dc
      - signConj q2 Dc - signConj q3 Dc) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A12, Dc, signConj_apply, Complex.ext_iff] <;> norm_num

theorem S01_eq_avg :
    S01 = (1 / 4 : ℝ) • (signConj q0 Bc - signConj q1 Bc
      - signConj q2 Bc + signConj q3 Bc) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S01, Bc, signConj_apply, Complex.ext_iff] <;> norm_num

theorem S02_eq_avg :
    S02 = (1 / 4 : ℝ) • (signConj q0 Bc - signConj q1 Bc
      + signConj q2 Bc - signConj q3 Bc) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S02, Bc, signConj_apply, Complex.ext_iff] <;> norm_num

theorem S12_eq_avg :
    S12 = (1 / 4 : ℝ) • (signConj q0 Bc + signConj q1 Bc
      - signConj q2 Bc - signConj q3 Bc) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S12, Bc, signConj_apply, Complex.ext_iff] <;> norm_num

/-! ### One commutator supplies each diagonal direction

`[Aᵢⱼ, Bᵢⱼ] = 2i (Eᵢᵢ − Eⱼⱼ)`. -/

theorem bracket_A01_S01 : bracketR A01 S01 = (2 : ℝ) • Hd01 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bracketR, A01, S01, Hd01, Matrix.mul_apply, Fin.sum_univ_three,
      Complex.ext_iff] <;> norm_num

theorem bracket_A12_S12 : bracketR A12 S12 = (2 : ℝ) • Hd12 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bracketR, A12, S12, Hd12, Matrix.mul_apply, Fin.sum_univ_three,
      Complex.ext_iff] <;> norm_num

/-! ## The generation theorem -/

/-- The real Lie closure of the eight cube conjugates. -/
abbrev cubeLieClosure : LieSubalgebra ℝ M3C :=
  LieSubalgebra.lieSpan ℝ M3C cubeConjugates

section Membership


private theorem flipD_mem {q : Fin 3 → ℂ} (hq : q ∈ signFlips) :
    signConj q Dc ∈ cubeLieClosure :=
  LieSubalgebra.subset_lieSpan ⟨q, hq, Or.inl rfl⟩

private theorem flipB_mem {q : Fin 3 → ℂ} (hq : q ∈ signFlips) :
    signConj q Bc ∈ cubeLieClosure :=
  LieSubalgebra.subset_lieSpan ⟨q, hq, Or.inr rfl⟩

private theorem q0_mem : q0 ∈ signFlips := by simp [signFlips]
private theorem q1_mem : q1 ∈ signFlips := by simp [signFlips]
private theorem q2_mem : q2 ∈ signFlips := by simp [signFlips]
private theorem q3_mem : q3 ∈ signFlips := by simp [signFlips]

theorem A01_mem : A01 ∈ cubeLieClosure := by
  rw [A01_eq_avg]
  refine cubeLieClosure.smul_mem _ ?_
  exact cubeLieClosure.add_mem (cubeLieClosure.sub_mem (cubeLieClosure.sub_mem
    (flipD_mem q0_mem) (flipD_mem q1_mem)) (flipD_mem q2_mem)) (flipD_mem q3_mem)

theorem A02_mem : A02 ∈ cubeLieClosure := by
  rw [A02_eq_avg]
  refine cubeLieClosure.smul_mem _ ?_
  exact cubeLieClosure.add_mem (cubeLieClosure.sub_mem (cubeLieClosure.add_mem
    (cubeLieClosure.neg_mem (flipD_mem q0_mem)) (flipD_mem q1_mem))
    (flipD_mem q2_mem)) (flipD_mem q3_mem)

theorem A12_mem : A12 ∈ cubeLieClosure := by
  rw [A12_eq_avg]
  refine cubeLieClosure.smul_mem _ ?_
  exact cubeLieClosure.sub_mem (cubeLieClosure.sub_mem (cubeLieClosure.add_mem
    (flipD_mem q0_mem) (flipD_mem q1_mem)) (flipD_mem q2_mem)) (flipD_mem q3_mem)

theorem S01_mem : S01 ∈ cubeLieClosure := by
  rw [S01_eq_avg]
  refine cubeLieClosure.smul_mem _ ?_
  exact cubeLieClosure.add_mem (cubeLieClosure.sub_mem (cubeLieClosure.sub_mem
    (flipB_mem q0_mem) (flipB_mem q1_mem)) (flipB_mem q2_mem)) (flipB_mem q3_mem)

theorem S02_mem : S02 ∈ cubeLieClosure := by
  rw [S02_eq_avg]
  refine cubeLieClosure.smul_mem _ ?_
  exact cubeLieClosure.sub_mem (cubeLieClosure.add_mem (cubeLieClosure.sub_mem
    (flipB_mem q0_mem) (flipB_mem q1_mem)) (flipB_mem q2_mem)) (flipB_mem q3_mem)

theorem S12_mem : S12 ∈ cubeLieClosure := by
  rw [S12_eq_avg]
  refine cubeLieClosure.smul_mem _ ?_
  exact cubeLieClosure.sub_mem (cubeLieClosure.sub_mem (cubeLieClosure.add_mem
    (flipB_mem q0_mem) (flipB_mem q1_mem)) (flipB_mem q2_mem)) (flipB_mem q3_mem)

private theorem bracketR_mem_closure {A B : M3C} (hA : A ∈ cubeLieClosure)
    (hB : B ∈ cubeLieClosure) : bracketR A B ∈ cubeLieClosure := by
  have h := cubeLieClosure.lie_mem hA hB
  rw [Ring.lie_def] at h
  exact h

theorem H01_mem : Hd01 ∈ cubeLieClosure := by
  have h : Hd01 = (1 / 2 : ℝ) • bracketR A01 S01 := by
    rw [bracket_A01_S01, smul_smul]; norm_num
  rw [h]
  exact cubeLieClosure.smul_mem _ (bracketR_mem_closure A01_mem S01_mem)

theorem H12_mem : Hd12 ∈ cubeLieClosure := by
  have h : Hd12 = (1 / 2 : ℝ) • bracketR A12 S12 := by
    rw [bracket_A12_S12, smul_smul]; norm_num
  rw [h]
  exact cubeLieClosure.smul_mem _ (bracketR_mem_closure A12_mem S12_mem)

end Membership

/-- Every element of `su(3)` lies in the Lie closure of the cube conjugates. -/
theorem su3_le_cubeLieClosure :
    su3Submodule ≤ cubeLieClosure.toSubmodule := by
  intro X hX
  have hX' : IsSu3R X := hX
  rw [← compactMatrixR_coordinatesR hX', compactMatrixR_eq_sum]
  simp only [LieSubalgebra.mem_toSubmodule]
  refine cubeLieClosure.add_mem (cubeLieClosure.add_mem (cubeLieClosure.add_mem
    (cubeLieClosure.add_mem (cubeLieClosure.add_mem (cubeLieClosure.add_mem
    (cubeLieClosure.add_mem ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
    refine cubeLieClosure.smul_mem _ ?_
  exacts [H01_mem, H12_mem, A01_mem, S01_mem, A02_mem, S02_mem, A12_mem, S12_mem]

/-- **The cube conjugates generate su(3).**  The real Lie closure of the eight
    matrices `Q D Q⁻¹`, `Q B Q⁻¹` (`Q` one of the four sign flips of
    determinant one, `B = i (D² + 2·1)`) is exactly the space of traceless
    anti-Hermitian `3 × 3` matrices.  Six directions are linear averages of the
    conjugates; the last two are one commutator each. -/
theorem cubeLieClosure_eq_su3 :
    cubeLieClosure.toSubmodule = su3Submodule := by
  apply le_antisymm
  · rw [← su3LieSubalgebra_toSubmodule, LieSubalgebra.toSubmodule_le_toSubmodule,
      LieSubalgebra.lieSpan_le]
    exact cubeConjugates_subset
  · exact su3_le_cubeLieClosure

/-- The same statement as an equality of Lie subalgebras. -/
theorem cubeLieClosure_eq_su3LieSubalgebra :
    cubeLieClosure = su3LieSubalgebra := by
  apply LieSubalgebra.toSubmodule_injective
  rw [cubeLieClosure_eq_su3, su3LieSubalgebra_toSubmodule]

/-- Membership form, for use with `Su3R`. -/
theorem mem_cubeLieClosure (X : Su3R) : (X : M3C) ∈ cubeLieClosure := by
  have h := su3_le_cubeLieClosure X.2
  exact h

end CubeToSU3.Continuous

namespace CubeToSU3.Continuous

open CubeToSU3.CubeInD (Dc Dc_eq_neg_DmatM)

/-! ## From the cube to all of `SU(3)` -/

/-- **From the cube to all of `SU(3)`.**  Every element of `SU(3)` is the
    exponential of an element of the real Lie closure of the cube conjugates
    `Q D Q⁻¹`, `Q B Q⁻¹`.  This joins `cubeLieClosure_eq_su3` to the
    unconditional `expSU3_surjective`. -/
theorem cube_generates_SU3 (U : SU3) :
    ∃ X : Su3R, (X : M3C) ∈ cubeLieClosure ∧ expSU3 X = U := by
  obtain ⟨X, hX⟩ := expSU3_surjective U
  exact ⟨X, mem_cubeLieClosure X, hX⟩

/-! ## The sign convention for the cyclic rotation -/

/-- `P(x, y, z) = (y, z, x)` over `ℂ`: the matrix of `Cube.P`. -/
def PcycC : M3C := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

/-- `D = P - P²`, the complex form of `Cube.D_eq_P_sub_P_sq`. -/
theorem Dc_eq_PcycC_sub_sq : Dc = PcycC - PcycC * PcycC := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Dc, PcycC, Matrix.mul_apply, Fin.sum_univ_three]

/-- `LatticeNonFlat`'s `PmatM` is `P² = P⁻¹`. -/
theorem PmatM_eq_PcycC_sq : Lattice.PmatM = PcycC * PcycC := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lattice.PmatM, PcycC, Matrix.mul_apply, Fin.sum_univ_three]

theorem PmatM_mul_PcycC : Lattice.PmatM * PcycC = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lattice.PmatM, PcycC, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply]

/-- `exp (-θ D) = P⁻¹`: this is `ExpStage2.exp_theta_DmatM`, rewritten with
    `DmatM = -D`. -/
theorem exp_neg_theta_Dc :
    NormedSpace.exp ℂ (-((Lattice.theta : ℂ) • Dc)) = Lattice.PmatM := by
  rw [Dc_eq_neg_DmatM, smul_neg, neg_neg, Lattice.exp_theta_DmatM]

/-- **`exp (θ D) = P`** with `P(x, y, z) = (y, z, x)` and `θ = 2π/(3√3)`. -/
theorem exp_theta_Dc :
    NormedSpace.exp ℂ ((Lattice.theta : ℂ) • Dc) = PcycC := by
  rw [Dc_eq_neg_DmatM, smul_neg, Matrix.exp_neg ℂ, Lattice.exp_theta_DmatM]
  exact Matrix.inv_eq_right_inv PmatM_mul_PcycC

/-! ## Axiom audit -/

#print axioms Bc_eq_I_smul
#print axioms Dc_mul_Bc_comm
#print axioms signConj_mem
#print axioms det_diagonal_signFlip
#print axioms cubeConjugates_subset
#print axioms compactMatrixR_eq_sum
#print axioms bracket_A01_S01
#print axioms bracket_A12_S12
#print axioms cubeLieClosure_eq_su3
#print axioms cubeLieClosure_eq_su3LieSubalgebra
#print axioms cube_generates_SU3
#print axioms Dc_eq_PcycC_sub_sq
#print axioms exp_neg_theta_Dc
#print axioms exp_theta_Dc

end CubeToSU3.Continuous
