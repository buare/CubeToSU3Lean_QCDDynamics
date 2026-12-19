import CubeToSU3.CrossProduct
import CubeToSU3.RootMatch

/-!
# 立方體藏在 D 的定義裡

The original main line to `su(3)` (through `SU3Global` to exp surjectivity)
starts from `Core.lean`'s `D` and never imports `Cube.lean`; the later
`CubeGeneratesSu3` imports it indirectly, through this file.  This file shows that the cube is nevertheless already inside `D`:
`D` *is* the matrix of the cross product with a cube vertex.

1. **`D = P - Pᵀ`.**  `P` is the cyclic shift and `P³ = I`, so `P² = P⁻¹ = Pᵀ`
   (`P_sq_eq_transpose`).  Hence `D = P - P² = P - Pᵀ` (`D_eq_P_sub_transpose`):
   `D` is twice the antisymmetric part of `P`.

2. **`D` is a cross-product matrix.**  Writing `crossMat a` for the matrix of
   `v ↦ a × v` (`crossMat_mulVec`), the nine entries of `D` are exactly those of
   `crossMat 坤`, where 坤 `= (-1,-1,-1)` is the all-yin vertex in centred
   coordinates (`D_eq_crossMat_kun`).  Equivalently `D = -crossMat 乾`
   (`D_eq_neg_crossMat_qian`), so

       D v = 坤 × v = v × 乾 = v × (1,1,1).

   The sign is fixed by the orientation of `P`: `D v` is `(1,1,1) × v` only up
   to a minus sign, and the honest statement is `v × (1,1,1)`.  This agrees with
   `CrossProduct.D_is_cross` and `Axis.D_is_cross_with_axis`, which state the
   same thing on vectors; what is new here is the matrix identity and the fact
   that the vector involved is a vertex of the cube.

3. **What `D` does to the eight vertices** (centred `±1` coordinates of
   `QianKunAxis`).
   * 乾 and 坤 lie on the axis and go to zero, and they are the only vertices
     that do (`D_vtx_eq_zero_iff`).
   * Every vertex goes to exactly twice the root that `RootMatch` assigns it in
     `{0,1}³` coordinates (`D_vtx_eq_two_rootOf`), because the two coordinate
     systems differ by `2v - (1,1,1)` and `D` kills `(1,1,1)`.  So the six
     non-axis vertices land on the six roots `e_i - e_j` of `A₂`, scaled by two
     (`D_vtx_table`, squared length `8 = 2² · 2` in `D_vtx_norm_sq`).

`cube_in_D` collects these statements next to `RootMatch`'s structural theorem
`adjoint_eigenvalue_is_root`, so that one line says: the seed matrix of the main
line is the cross product with a cube vertex, it collapses the 乾-坤 axis, and it
sends the other six vertices to the roots of `su(3)`.

Nothing here is a physical claim.
-/

namespace CubeToSU3.CubeInD

open CubeToSU3

/-! ## `D = P - Pᵀ` -/

/-- The cyclic shift is orthogonal: its square is its transpose. -/
theorem P_sq_eq_transpose : Mat3.mul P P = Mat3.transpose P := by decide

/-- `D = P - P² = P - Pᵀ`, twice the antisymmetric part of `P`. -/
theorem D_eq_P_sub_transpose : D = Mat3.sub P (Mat3.transpose P) := by decide

/-! ## Cross-product matrices -/

/-- The matrix of `v ↦ a × v`. -/
def crossMat (a : Vec3) : Mat3 :=
  ⟨0, -a.z, a.y,
   a.z, 0, -a.x,
   -a.y, a.x, 0⟩

/-- `crossMat a` really is left cross product with `a`. -/
theorem crossMat_mulVec (a v : Vec3) :
    Mat3.mulVec (crossMat a) v = Vec3.cross a v := by
  cases a with
  | mk a1 a2 a3 =>
    cases v with
    | mk x y z =>
      simp only [Mat3.mulVec, crossMat, Vec3.cross, Vec3.mk.injEq, Int.neg_mul,
        Int.zero_mul]
      refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ## `D` is the cross product with a cube vertex -/

/-- **The cube is inside `D`.**  Entry by entry, `D` is the cross-product matrix
    of 坤, the all-yin vertex `(-1,-1,-1)` of the centred cube. -/
theorem D_eq_crossMat_kun : D = crossMat (Axis.vtx 0) := by
  rw [Axis.vtx_kun]
  decide

/-- The same matrix, read off 乾: `D = -[乾]ₓ`. -/
theorem D_eq_neg_crossMat_qian : D = Mat3.neg (crossMat (Axis.vtx 7)) := by
  rw [Axis.vtx_qian]
  decide

/-- On vectors: `D v = 坤 × v`. -/
theorem D_mulVec_eq_cross_kun (v : Vec3) :
    Mat3.mulVec D v = Vec3.cross (Axis.vtx 0) v := by
  rw [D_eq_crossMat_kun, crossMat_mulVec]

/-- On vectors, the other way round: `D v = v × 乾 = v × (1,1,1)`. -/
theorem D_mulVec_eq_cross_qian (v : Vec3) :
    Mat3.mulVec D v = Vec3.cross v (Axis.vtx 7) := by
  rw [Axis.vtx_qian]
  exact D_is_cross v

/-! ## What `D` does to the eight vertices -/

/-- 乾 and 坤 lie on the axis of the cross product and go to zero. -/
theorem D_kills_qian_kun :
    Mat3.mulVec D (Axis.vtx 0) = ⟨0, 0, 0⟩ ∧
    Mat3.mulVec D (Axis.vtx 7) = ⟨0, 0, 0⟩ := by decide

/-- Exactly 乾 and 坤 go to zero. -/
theorem D_vtx_eq_zero_iff : ∀ i : Fin 8,
    Mat3.mulVec D (Axis.vtx i) = ⟨0, 0, 0⟩ ↔ (i = 0 ∨ i = 7) := by decide

/-- On centred vertices `D` gives exactly twice `RootMatch`'s root. -/
theorem D_vtx_eq_two_rootOf : ∀ i : Fin 8,
    Mat3.mulVec D (Axis.vtx i) = Vec3.scale 2 (Root.rootOf i) := by decide

/-- The six non-axis vertices land on `2(e_i - e_j)`. -/
theorem D_vtx_table :
    Mat3.mulVec D (Axis.vtx 1) = ⟨0, -2, 2⟩ ∧
    Mat3.mulVec D (Axis.vtx 2) = ⟨2, 0, -2⟩ ∧
    Mat3.mulVec D (Axis.vtx 3) = ⟨2, -2, 0⟩ ∧
    Mat3.mulVec D (Axis.vtx 4) = ⟨-2, 2, 0⟩ ∧
    Mat3.mulVec D (Axis.vtx 5) = ⟨-2, 0, 2⟩ ∧
    Mat3.mulVec D (Axis.vtx 6) = ⟨0, 2, -2⟩ := by decide

/-- All six images have squared length `8 = 2² · 2`, the `A₂` length scaled by two. -/
theorem D_vtx_norm_sq : ∀ i : Fin 8, i ≠ 0 → i ≠ 7 →
    Root.pair (Mat3.mulVec D (Axis.vtx i)) (Mat3.mulVec D (Axis.vtx i)) = 8 := by
  decide

/-! ## One line -/

/-- **The cube in the main line's seed matrix.**  `D = P - Pᵀ`; `D` is the
    cross-product matrix of the cube vertex 坤; it sends 乾 and 坤 to zero and
    every vertex to twice its `RootMatch` root; and those roots are the
    eigenvalues of the Cartan's adjoint action (`adjoint_eigenvalue_is_root`). -/
theorem cube_in_D :
    D = Mat3.sub P (Mat3.transpose P) ∧
    D = crossMat (Axis.vtx 0) ∧
    (∀ v : Vec3, Mat3.mulVec D v = Vec3.cross (Axis.vtx 0) v) ∧
    (∀ i : Fin 8, Mat3.mulVec D (Axis.vtx i) = ⟨0, 0, 0⟩ ↔ (i = 0 ∨ i = 7)) ∧
    (∀ i : Fin 8, Mat3.mulVec D (Axis.vtx i) = Vec3.scale 2 (Root.rootOf i)) ∧
    (∀ h : Vec3,
      Mat3.commutator (Root.diagH h) E21 = Mat3.smul (Root.pair ⟨0, -1, 1⟩ h) E21 ∧
      Mat3.commutator (Root.diagH h) E02 = Mat3.smul (Root.pair ⟨1, 0, -1⟩ h) E02 ∧
      Mat3.commutator (Root.diagH h) E01 = Mat3.smul (Root.pair ⟨1, -1, 0⟩ h) E01 ∧
      Mat3.commutator (Root.diagH h) E10 = Mat3.smul (Root.pair ⟨-1, 1, 0⟩ h) E10 ∧
      Mat3.commutator (Root.diagH h) E20 = Mat3.smul (Root.pair ⟨-1, 0, 1⟩ h) E20 ∧
      Mat3.commutator (Root.diagH h) E12 = Mat3.smul (Root.pair ⟨0, 1, -1⟩ h) E12) :=
  ⟨D_eq_P_sub_transpose, D_eq_crossMat_kun, D_mulVec_eq_cross_kun,
    D_vtx_eq_zero_iff, D_vtx_eq_two_rootOf, Root.adjoint_eigenvalue_is_root⟩

/-! ## Axiom audit -/

#print axioms P_sq_eq_transpose
#print axioms D_eq_P_sub_transpose
#print axioms crossMat_mulVec
#print axioms D_eq_crossMat_kun
#print axioms D_eq_neg_crossMat_qian
#print axioms D_mulVec_eq_cross_kun
#print axioms D_mulVec_eq_cross_qian
#print axioms D_kills_qian_kun
#print axioms D_vtx_eq_zero_iff
#print axioms D_vtx_eq_two_rootOf
#print axioms D_vtx_table
#print axioms D_vtx_norm_sq
#print axioms cube_in_D

end CubeToSU3.CubeInD
