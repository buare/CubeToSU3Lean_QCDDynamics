import CubeToSU3.LatticeNonFlat

/-!
# Wilson 作用量:曲率變成一個數

`LatticeGauge` made the plaquette holonomy gauge covariant and its trace an
observable; `LatticeNonFlat` exhibited a connection whose holonomy is not `1`.
This file turns that into a number.

The Wilson action assigns to each face the quantity

    3 - Re tr W(face)

The `3` is `tr 1`, so the contribution vanishes exactly when the holonomy is
trivial and is otherwise positive.  `wilsonAction` sums it over the
twenty-four (vertex, plane) pairs of the cube.  **Normalization:** that is
one term for each of the six faces based at each of its four corners.  If
`ReverseInv` holds (reversed edges carry the inverse), then the four corner
terms of a face agree, so that each face is *counted four times*.  This is
sufficient, not necessary: `Connection` does not enforce it, and without it
the factor can fail (e.g. only the reversed edge from vertex `1` in direction
`0` carrying `P`, all others `1`: corner sum `12`, per-face sum `0`), though
for a particular connection it may still hold.  The standard Wilson action counts each face once;
that is `wilsonActionFaces` below, and under `ReverseInv` the two differ by
exactly that factor,

    wilsonAction U = 4 * wilsonActionFaces U        (`wilsonAction_eq_four_mul_faces`).

Two facts make it an observable rather than an artefact of the frame:

* it is gauge invariant, which follows in one step from
  `trace_plaquette_gaugeAct`;
* it vanishes on pure-gauge connections, since every plaquette is then `1`.

And one computation makes it concrete.  For the connection of `LatticeNonFlat`,
built from the 120° rotation about the 乾-坤 diagonal and a sign flip, the
holonomy in the `(0,1)` plane is `diag(-1,-1,1)` with trace `-1`, while the
other two planes have holonomy `1` because direction `2` carries the identity.
Each vertex therefore contributes `3 - (-1) = 4`, and

    S = 8 × 4 = 32        (each face counted at all four corners)

Counted once per face, the same connection has action `8`: the two faces in the
`(0,1)` plane contribute `4` each and the other four faces contribute `0`
(`cubeConn_wilsonActionFaces`).  `32 = 4 × 8` is the corner count, not a
different answer; for this `constConn` both numbers are computed directly,
since it does not satisfy `ReverseInv` (next paragraph); for it, `32 = 4 × 8`
holds without that hypothesis.

`constConn` itself puts the *same* element on both orientations of an edge, so
it does not satisfy `ReverseInv` (`cubeConn_not_reverseInv`: `P` is not its own
inverse).  The value is unaffected: `orientedConn` is the version whose
reversed edges carry the inverse, it satisfies `ReverseInv`, and it gives the
same numbers, `8` per face and `32` per corner
(`orientedConn_wilsonActionFaces`, `orientedConn_wilsonAction`).  Both are
non-flat because `P` and `S` do not commute.

This is the first non-zero gauge-invariant *number* in the project.  Everything
before it was either an identity, a vanishing no-go, or a matrix.

Nothing here is a physical claim.

**角色須知:這裡的立方體是底空間,不是內部結構。**

專案其他地方(`QianKunAxis`、`RootMatch`、`Weyl`、`WeylReal`)把立方體當作
**纖維側的內部結構**:三個爻是 `su(3)` 的三個色方向,乾坤軸挑出一個 Cartan
方向,六個非軸頂點是 `A₂` 的六個根,`S₄` 是 `SU(3)` 的一個特選有限子群。那一
側和時空毫無關係。

本檔案反過來,把 `Q₃` 當作**底空間**——每條有向稜掛一個群元素,繞一個面走一
圈。在纖維叢的語言裡,底空間與纖維是兩個不能互換的角色,而這裡用的是前者。

所以這一塊是**格點規範理論的一個小示範**,不是「立方體的內部結構長出了曲率」。
它證明的定理都成立,而且格點規範理論本身是有意義的數學;但它不是
`QianKunAxis → RootMatch` 那條主線的自然延伸,讀者不該把兩者接在一起讀。

真正的格點規範理論用的是四維時空格子(`32⁴` 以上),而 `Q₃` 是三維的八個點,
既不是時空、也裝不下任何強子。這裡不做任何物理計算的宣稱。

`32` 是「每個面在四個角各算一次」的寫法;每面只算一次的標準寫法是 `8`,兩者
差的就是這個 4 倍。若滿足 `ReverseInv`(反向邊帶逆元),則四個角點的貢獻相同,
4 倍關係成立;這是充分條件,不是必要條件。沒有它時,同一面四個角的值可以不同,
也可能碰巧相同(`constConn` 就是這樣)。

那個作用量(`32` 或 `8`)是這個示範格點上的一個位形的作用量,不是物理量:物理的作用量帶
著耦合前因子 `β`,而可觀測量是對所有位形的路徑積分平均,不是單一位形的值。
-/

noncomputable section

open Matrix

namespace CubeToSU3.Lattice

open CubeToSU3 CubeToSU3.Continuous

/-! ## The action -/

/-- The Wilson energy of one plaquette: `3 - Re tr W`. -/
def plaqEnergy (U : Connection) (v : Fin 8) (b c : Fin 3) : ℝ :=
  3 - (Matrix.trace ((plaquette U v b c : SU3) : M3C)).re

/-- The Wilson action, corner-summed: the three coordinate planes summed over
    the eight vertices, i.e. each of the cube's six faces based at each of its
    four corners.  For an arbitrary `Connection` those four terms need not
    agree; if `ReverseInv` holds, each face is counted **four times**.
    `wilsonActionFaces` is the once-per-face version; see
    `wilsonAction_eq_four_mul_faces`. -/
def wilsonAction (U : Connection) : ℝ :=
  ∑ v : Fin 8, (plaqEnergy U v 0 1 + plaqEnergy U v 0 2 + plaqEnergy U v 1 2)

/-! ## Gauge invariance -/

theorem plaqEnergy_gaugeAct (g : LatticeGauge) (U : Connection)
    (v : Fin 8) (b c : Fin 3) :
    plaqEnergy (gaugeAct g U) v b c = plaqEnergy U v b c := by
  unfold plaqEnergy
  rw [trace_plaquette_gaugeAct]

/-- **The Wilson action is an observable.**  It depends on the connection, not
    on the frame chosen at each vertex. -/
theorem wilsonAction_gaugeAct (g : LatticeGauge) (U : Connection) :
    wilsonAction (gaugeAct g U) = wilsonAction U := by
  unfold wilsonAction
  simp only [plaqEnergy_gaugeAct]

/-! ## Vanishing on flat connections -/

theorem plaqEnergy_of_plaquette_one (U : Connection) (v : Fin 8) (b c : Fin 3)
    (h : plaquette U v b c = 1) : plaqEnergy U v b c = 0 := by
  unfold plaqEnergy
  rw [h]
  show 3 - (Matrix.trace ((1 : M3C))).re = 0
  rw [Matrix.trace_one]
  norm_num

/-- A flat connection has zero action. -/
theorem wilsonAction_of_flat (U : Connection) (h : IsFlat U) :
    wilsonAction U = 0 := by
  unfold wilsonAction
  have h01 : ∀ v : Fin 8, plaqEnergy U v 0 1 = 0 :=
    fun v => plaqEnergy_of_plaquette_one U v 0 1 (h v 0 1)
  have h02 : ∀ v : Fin 8, plaqEnergy U v 0 2 = 0 :=
    fun v => plaqEnergy_of_plaquette_one U v 0 2 (h v 0 2)
  have h12 : ∀ v : Fin 8, plaqEnergy U v 1 2 = 0 :=
    fun v => plaqEnergy_of_plaquette_one U v 1 2 (h v 1 2)
  simp [h01, h02, h12]

theorem wilsonAction_pureGauge (g : LatticeGauge) :
    wilsonAction (pureGauge g) = 0 :=
  wilsonAction_of_flat _ (pureGauge_isFlat g)

/-! ## The concrete value -/

/-- The commutator, written out as a matrix.  Inverses in `SU(3)` are conjugate
    transposes, which is what `coe_su3_inv` supplies. -/
theorem cubeComm_coe :
    ((Prot * Sflip * Prot⁻¹ * Sflip⁻¹ : SU3) : M3C)
      = PmatM * SmatM * PmatMᴴ * SmatMᴴ := by
  show ((Prot : SU3) : M3C) * ((Sflip : SU3) : M3C)
      * ((Prot⁻¹ : SU3) : M3C) * ((Sflip⁻¹ : SU3) : M3C) = _
  rw [coe_su3_inv, coe_su3_inv]
  rfl

/-- The conjugate transposes, written out.  Both matrices are real, so these
    are plain transposes; computing them first keeps the product below from
    stalling on unevaluated entries. -/
theorem PmatM_conjTranspose : PmatMᴴ = !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PmatM, Matrix.conjTranspose_apply]

theorem SmatM_conjTranspose : SmatMᴴ = SmatM := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SmatM, Matrix.conjTranspose_apply]

/-- The commutator as an explicit matrix. -/
theorem cubeComm_matrix :
    PmatM * SmatM * PmatMᴴ * SmatMᴴ = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] := by
  rw [PmatM_conjTranspose, SmatM_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PmatM, SmatM, Matrix.mul_apply, Fin.sum_univ_three]

theorem cubeComm_trace :
    Matrix.trace ((Prot * Sflip * Prot⁻¹ * Sflip⁻¹ : SU3) : M3C) = -1 := by
  rw [cubeComm_coe, cubeComm_matrix]
  simp [Matrix.trace_fin_three]

/-- The `(0,1)` plaquette of the cube connection has energy four. -/
theorem cubeConn_plaqEnergy_01 (v : Fin 8) :
    plaqEnergy (constConn Prot Sflip) v 0 1 = 4 := by
  unfold plaqEnergy
  rw [constConn_plaquette, cubeComm_trace]
  norm_num

/-- The other two planes are flat, because direction `2` carries the identity;
    the holonomy there is `a · 1 · a⁻¹ · 1 = 1`. -/
-- `simp` reduces `if (0 : Fin 3) = 0` on its own but stalls on
-- `if (2 : Fin 3) = 0`; supplying the two disequalities lets it discharge them.
theorem cubeConn_plaquette_02 (v : Fin 8) :
    plaquette (constConn Prot Sflip) v 0 2 = 1 := by
  have e0 : (2 : Fin 3) ≠ 0 := by decide
  have e1 : (2 : Fin 3) ≠ 1 := by decide
  simp [plaquette, constConn, e0, e1]

theorem cubeConn_plaquette_12 (v : Fin 8) :
    plaquette (constConn Prot Sflip) v 1 2 = 1 := by
  have e0 : (2 : Fin 3) ≠ 0 := by decide
  have e1 : (2 : Fin 3) ≠ 1 := by decide
  have e2 : (1 : Fin 3) ≠ 0 := by decide
  simp [plaquette, constConn, e0, e1, e2]

/-- **The first non-zero gauge-invariant number.**  No choice of frame at the
    eight vertices can lower it. -/
theorem cubeConn_wilsonAction :
    wilsonAction (constConn Prot Sflip) = 32 := by
  unfold wilsonAction
  have h02 : ∀ v : Fin 8, plaqEnergy (constConn Prot Sflip) v 0 2 = 0 :=
    fun v => plaqEnergy_of_plaquette_one _ v 0 2 (cubeConn_plaquette_02 v)
  have h12 : ∀ v : Fin 8, plaqEnergy (constConn Prot Sflip) v 1 2 = 0 :=
    fun v => plaqEnergy_of_plaquette_one _ v 1 2 (cubeConn_plaquette_12 v)
  simp [cubeConn_plaqEnergy_01, h02, h12]
  norm_num

/-- Hence it is not flat, recovered from the action rather than from the
    holonomy directly. -/
theorem cubeConn_not_flat' : ¬ IsFlat (constConn Prot Sflip) := by
  intro h
  have h0 := wilsonAction_of_flat _ h
  rw [cubeConn_wilsonAction] at h0
  norm_num at h0

/-! ## Normalization: corners versus faces

`wilsonAction` counts every face at each of its four corners.  For a connection
with `ReverseInv`, moving the base corner along an edge of the face turns the
holonomy into a conjugate of its inverse, and reversing the orientation inverts
it.  Neither changes `Re tr`, so the four corner terms of a face agree. -/

/-- Inverting a holonomy does not change `Re tr`. -/
theorem re_trace_inv (W : SU3) :
    (Matrix.trace ((W⁻¹ : SU3) : M3C)).re = (Matrix.trace (W : M3C)).re := by
  rw [coe_su3_inv, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  simp

/-- Conjugating a holonomy does not change its trace. -/
theorem trace_conj_su3 (g W : SU3) :
    Matrix.trace ((g * W * g⁻¹ : SU3) : M3C) = Matrix.trace (W : M3C) := by
  have hcoe : ((g * W * g⁻¹ : SU3) : M3C)
      = ((g : SU3) : M3C) * ((W : SU3) : M3C) * (((g)⁻¹ : SU3) : M3C) := rfl
  have hinv : (((g)⁻¹ : SU3) : M3C) * ((g : SU3) : M3C) = 1 := by
    have h : ((g)⁻¹ * g : SU3) = 1 := inv_mul_cancel _
    calc (((g)⁻¹ : SU3) : M3C) * ((g : SU3) : M3C)
        = (((g)⁻¹ * g : SU3) : M3C) := rfl
      _ = ((1 : SU3) : M3C) := by rw [h]
      _ = 1 := rfl
  rw [hcoe, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

/-- Reversing the orientation of a face inverts its holonomy.  This holds for
    every connection. -/
theorem plaquette_swap (U : Connection) (v : Fin 8) (b c : Fin 3) :
    plaquette U v c b = (plaquette U v b c)⁻¹ := by
  unfold plaquette
  group

theorem plaqEnergy_swap (U : Connection) (v : Fin 8) (b c : Fin 3) :
    plaqEnergy U v c b = plaqEnergy U v b c := by
  unfold plaqEnergy
  rw [plaquette_swap, re_trace_inv]

/-- With `ReverseInv`, basing the face at `v ⊕ b` instead of `v` gives a
    conjugate of the inverse holonomy. -/
theorem plaquette_flip_left {U : Connection} (h : ReverseInv U)
    (v : Fin 8) (b c : Fin 3) :
    plaquette U (flip v b) b c = (U v b)⁻¹ * (plaquette U v b c)⁻¹ * U v b := by
  unfold plaquette
  rw [flip_flip, flip_comm v b c, h (flip v c) b, h v b]
  group

theorem plaqEnergy_flip_left {U : Connection} (h : ReverseInv U)
    (v : Fin 8) (b c : Fin 3) :
    plaqEnergy U (flip v b) b c = plaqEnergy U v b c := by
  unfold plaqEnergy
  rw [plaquette_flip_left h]
  have e : (U v b)⁻¹ * (plaquette U v b c)⁻¹ * U v b
      = (U v b)⁻¹ * (plaquette U v b c)⁻¹ * ((U v b)⁻¹)⁻¹ := by rw [inv_inv]
  rw [e, trace_conj_su3, re_trace_inv]

theorem plaqEnergy_flip_right {U : Connection} (h : ReverseInv U)
    (v : Fin 8) (b c : Fin 3) :
    plaqEnergy U (flip v c) b c = plaqEnergy U v b c := by
  rw [← plaqEnergy_swap U (flip v c) b c, plaqEnergy_flip_left h v c b,
    plaqEnergy_swap]

/-- All four corners of a face give the same energy. -/
theorem plaqEnergy_corner {U : Connection} (h : ReverseInv U)
    {v w : Fin 8} {b c : Fin 3}
    (hw : w = flip v b ∨ w = flip v c ∨ w = flip (flip v b) c) :
    plaqEnergy U w b c = plaqEnergy U v b c := by
  rcases hw with rfl | rfl | rfl
  · exact plaqEnergy_flip_left h v b c
  · exact plaqEnergy_flip_right h v b c
  · rw [plaqEnergy_flip_right h, plaqEnergy_flip_left h]

/-- The Wilson action with each of the six faces counted **once**: the two
    faces in each coordinate plane, each based at its corner whose two in-plane
    bits are zero.  This is the standard normalization.  Without `ReverseInv`
    the choice of base corner can matter. -/
def wilsonActionFaces (U : Connection) : ℝ :=
  (plaqEnergy U 0 0 1 + plaqEnergy U 4 0 1) +
  (plaqEnergy U 0 0 2 + plaqEnergy U 2 0 2) +
  (plaqEnergy U 0 1 2 + plaqEnergy U 1 1 2)

/-- **Normalization.**  For a connection whose reversed edges carry the
    inverse (`ReverseInv`), the corner-summed action is four times the
    per-face action.  The hypothesis is needed: without it the factor can
    fail. -/
theorem wilsonAction_eq_four_mul_faces {U : Connection} (h : ReverseInv U) :
    wilsonAction U = 4 * wilsonActionFaces U := by
  unfold wilsonAction wilsonActionFaces
  rw [Fin.sum_univ_eight]
  rw [plaqEnergy_corner h (v := 0) (w := 1) (b := 0) (c := 1) (by decide),
    plaqEnergy_corner h (v := 0) (w := 2) (b := 0) (c := 1) (by decide),
    plaqEnergy_corner h (v := 0) (w := 3) (b := 0) (c := 1) (by decide),
    plaqEnergy_corner h (v := 4) (w := 5) (b := 0) (c := 1) (by decide),
    plaqEnergy_corner h (v := 4) (w := 6) (b := 0) (c := 1) (by decide),
    plaqEnergy_corner h (v := 4) (w := 7) (b := 0) (c := 1) (by decide),
    plaqEnergy_corner h (v := 0) (w := 1) (b := 0) (c := 2) (by decide),
    plaqEnergy_corner h (v := 0) (w := 4) (b := 0) (c := 2) (by decide),
    plaqEnergy_corner h (v := 0) (w := 5) (b := 0) (c := 2) (by decide),
    plaqEnergy_corner h (v := 2) (w := 3) (b := 0) (c := 2) (by decide),
    plaqEnergy_corner h (v := 2) (w := 6) (b := 0) (c := 2) (by decide),
    plaqEnergy_corner h (v := 2) (w := 7) (b := 0) (c := 2) (by decide),
    plaqEnergy_corner h (v := 0) (w := 2) (b := 1) (c := 2) (by decide),
    plaqEnergy_corner h (v := 0) (w := 4) (b := 1) (c := 2) (by decide),
    plaqEnergy_corner h (v := 0) (w := 6) (b := 1) (c := 2) (by decide),
    plaqEnergy_corner h (v := 1) (w := 3) (b := 1) (c := 2) (by decide),
    plaqEnergy_corner h (v := 1) (w := 5) (b := 1) (c := 2) (by decide),
    plaqEnergy_corner h (v := 1) (w := 7) (b := 1) (c := 2) (by decide)]
  ring

/-! ### The cube connection, counted once per face -/

/-- **Once per face, the cube connection has action `8`**: the two `(0,1)`
    faces contribute `4` each, the other four faces `0`. -/
theorem cubeConn_wilsonActionFaces :
    wilsonActionFaces (constConn Prot Sflip) = 8 := by
  unfold wilsonActionFaces
  rw [cubeConn_plaqEnergy_01, cubeConn_plaqEnergy_01,
    plaqEnergy_of_plaquette_one _ _ 0 2 (cubeConn_plaquette_02 _),
    plaqEnergy_of_plaquette_one _ _ 0 2 (cubeConn_plaquette_02 _),
    plaqEnergy_of_plaquette_one _ _ 1 2 (cubeConn_plaquette_12 _),
    plaqEnergy_of_plaquette_one _ _ 1 2 (cubeConn_plaquette_12 _)]
  norm_num

/-- `constConn` stores the same element on both orientations of an edge, so it
    is not orientation-consistent: `P` is not its own inverse. -/
theorem cubeConn_not_reverseInv : ¬ ReverseInv (constConn Prot Sflip) := by
  intro h
  have h0 : Prot = Prot⁻¹ := h 0 0
  have hc : PmatM = star PmatM := congrArg (fun A : SU3 => (A : M3C)) h0
  rw [Matrix.star_eq_conjTranspose, PmatM_conjTranspose] at hc
  have h02 := congrFun (congrFun hc 0) 2
  simp [PmatM] at h02

/-! ### The orientation-consistent version -/

/-- Bit `d` of the vertex label `v`. -/
def bitOf (v : Fin 8) (d : Fin 3) : Bool := v.val.testBit d.val

theorem bitOf_flip : ∀ (v : Fin 8) (d : Fin 3), bitOf (flip v d) d = !bitOf v d := by
  decide

theorem bitOf_flip_ne :
    ∀ (v : Fin 8) (d e : Fin 3), d ≠ e → bitOf (flip v d) e = bitOf v e := by
  decide

/-- The orientation-consistent version of `constConn`: the edge in direction
    `d` carries `constConn`'s value when read from its end with bit `d` equal
    to `0`, and the inverse when read from the other end. -/
def orientedConn (a b : SU3) : Connection :=
  fun v d => if bitOf v d then (constConn a b v d)⁻¹ else constConn a b v d

theorem orientedConn_reverseInv (a b : SU3) : ReverseInv (orientedConn a b) := by
  intro v d
  unfold orientedConn
  rw [bitOf_flip]
  cases bitOf v d <;> simp [constConn]

/-- At a corner whose two in-plane bits are zero, all four edges of the face
    are read from their `0` end, so `orientedConn` and `constConn` agree there. -/
theorem plaquette_orientedConn_base (a b : SU3) (v : Fin 8) (d e : Fin 3)
    (hde : d ≠ e) (hd : bitOf v d = false) (he : bitOf v e = false) :
    plaquette (orientedConn a b) v d e = plaquette (constConn a b) v d e := by
  have h1 : bitOf (flip v d) e = false := by rw [bitOf_flip_ne v d e hde, he]
  have h2 : bitOf (flip v e) d = false := by rw [bitOf_flip_ne v e d hde.symm, hd]
  simp only [plaquette, orientedConn, hd, he, h1, h2, Bool.false_eq_true, if_false]

theorem plaqEnergy_orientedConn_base (a b : SU3) (v : Fin 8) (d e : Fin 3)
    (hde : d ≠ e) (hd : bitOf v d = false) (he : bitOf v e = false) :
    plaqEnergy (orientedConn a b) v d e = plaqEnergy (constConn a b) v d e := by
  unfold plaqEnergy
  rw [plaquette_orientedConn_base a b v d e hde hd he]

/-- The orientation-consistent cube connection, once per face: `8`. -/
theorem orientedConn_wilsonActionFaces :
    wilsonActionFaces (orientedConn Prot Sflip) = 8 := by
  unfold wilsonActionFaces
  rw [plaqEnergy_orientedConn_base _ _ 0 0 1 (by decide) (by decide) (by decide),
    plaqEnergy_orientedConn_base _ _ 4 0 1 (by decide) (by decide) (by decide),
    plaqEnergy_orientedConn_base _ _ 0 0 2 (by decide) (by decide) (by decide),
    plaqEnergy_orientedConn_base _ _ 2 0 2 (by decide) (by decide) (by decide),
    plaqEnergy_orientedConn_base _ _ 0 1 2 (by decide) (by decide) (by decide),
    plaqEnergy_orientedConn_base _ _ 1 1 2 (by decide) (by decide) (by decide)]
  exact cubeConn_wilsonActionFaces

/-- And at every corner: `32 = 4 × 8`. -/
theorem orientedConn_wilsonAction :
    wilsonAction (orientedConn Prot Sflip) = 32 := by
  rw [wilsonAction_eq_four_mul_faces (orientedConn_reverseInv _ _),
    orientedConn_wilsonActionFaces]
  norm_num

/-- The orientation-consistent cube connection is not flat either. -/
theorem orientedConn_not_flat : ¬ IsFlat (orientedConn Prot Sflip) := by
  intro h
  have h0 := wilsonAction_of_flat _ h
  rw [orientedConn_wilsonAction] at h0
  norm_num at h0

/-! ## Axiom audit -/

#print axioms plaqEnergy_gaugeAct
#print axioms wilsonAction_gaugeAct
#print axioms wilsonAction_pureGauge
#print axioms cubeComm_matrix
#print axioms cubeComm_trace
#print axioms cubeConn_plaqEnergy_01
#print axioms cubeConn_wilsonAction
#print axioms cubeConn_not_flat'
#print axioms wilsonAction_eq_four_mul_faces
#print axioms cubeConn_wilsonActionFaces
#print axioms cubeConn_not_reverseInv
#print axioms orientedConn_reverseInv
#print axioms orientedConn_wilsonActionFaces
#print axioms orientedConn_wilsonAction
#print axioms orientedConn_not_flat

end CubeToSU3.Lattice
