import CubeToSU3.CG.NonlinearColour

/-!
# 色因子:C_F、C_A、T_F 與 b₀ 的符號

The group-theory numbers that enter every QCD colour factor and the one-loop
running of the coupling.  All three are fixed by `su(3)` alone.

## Normalisation

The integer layer works with the trace form `⟨X,Y⟩ = tr(XY)`, under which the
matrix units `E_ab` and `E_ba` are dual.  Physics conventionally normalises
generators by `tr(T^a T^b) = ½ δ^{ab}`, i.e. `T_F = ½`.  The two are related by
one factor `½`, so every physical Casimir is half the trace-form one.

## Contents

* `fundamental_casimir` — on the fundamental, `Σ_{ab} E_ab E_ba = 3·1`; removing
  the singlet direction gives `3·Σ - 1 = 8·1`, i.e. the trace-form su(3)
  Casimir is `8/3`.  With the factor `½`: **`C_F = 4/3`**.
* `adjoint_casimir` — on each of the eight traceless basis elements,
  `Σ_{ab} [E_ab, [E_ba, X]] = 6 X`, i.e. the trace-form adjoint Casimir is `6`.
  With the factor `½`: **`C_A = 3`**.
* `index_relation` — `C_F · dim(3) = T_F · dim(8)`: `(4/3)·3 = (1/2)·8 = 4`.
* `b0_positive_iff` — the one-loop coefficient
  `b₀ = (11/3) C_A - (4/3) T_F n_f` is, after multiplying by 3,
  `33 - 2 n_f`; it is positive exactly when `n_f ≤ 16`.

The `b₀` *formula* is a physics input (a one-loop computation, not done here);
given it, the sign statement is arithmetic.  Asymptotic freedom for the six
known flavours (`3 b₀ = 21 > 0`) is `b0_six_flavours`.

Exact integer arithmetic, no Mathlib.
-/

namespace CubeToSU3.CG

/-- `Σ_{ab} E_ab E_ba`, the gl(3) Casimir on the fundamental. -/
def casimirGl : Mat := fun i j =>
  sum3 (fun a => sum3 (fun b => mmul (E a b) (E b a) i j))

/-- On the fundamental the gl(3) Casimir is `3·1`. -/
theorem casimirGl_eq : ∀ i j : Idx, casimirGl i j = 3 * delta i j := by decide

/-- **`C_F`.**  Removing the singlet direction (whose dual contributes `1/3`)
leaves `3·Σ - 1 = 8·1`: the su(3) Casimir in the trace form is `8/3`, and with
`T_F = ½`, `C_F = 4/3`. -/
theorem fundamental_casimir :
    ∀ i j : Idx, 3 * casimirGl i j - delta i j = 8 * delta i j := by decide

/-- Adjoint Casimir `Σ_{ab} [E_ab, [E_ba, X]]`. -/
def casimirAd (X : Mat) : Mat := fun i j =>
  sum3 (fun a => sum3 (fun b => br (E a b) (br (E b a) X) i j))

/-- **`C_A`.**  On every one of the eight traceless basis elements the adjoint
Casimir is `6`, so with `T_F = ½`, `C_A = 3`. -/
theorem adjoint_casimir :
    (∀ a b i j : Idx, a ≠ b → casimirAd (E a b) i j = 6 * E a b i j)
    ∧ (∀ i j : Idx, casimirAd H1 i j = 6 * H1 i j)
    ∧ (∀ i j : Idx, casimirAd H2 i j = 6 * H2 i j) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The singlet is invisible to the adjoint Casimir: `[E, [E, 1]] = 0`. -/
theorem adjoint_casimir_identity : ∀ i j : Idx, casimirAd idm i j = 0 := by decide

/-- Scaled physical values: `3·C_F = 4`, `C_A = 3`, `2·T_F = 1`. -/
def CF3 : Int := 4
def CA : Int := 3
def TF2 : Int := 1

/-- The scaled values follow from the trace-form Casimirs `8/3` and `6` with the
factor `½`: `2·(3 C_F) = 8` and `2·C_A = 6`. -/
theorem scaled_values : 2 * CF3 = 8 ∧ 2 * CA = 6 := by decide

/-- **`C_F · dim(3) = T_F · dim(8)`**, scaled by 6: `2·(3C_F)·3 = 3·(2T_F)·8`. -/
theorem index_relation : 2 * CF3 * 3 = 3 * TF2 * 8 := by decide

/-- `3·b₀ = 11·C_A - 4·T_F·n_f = 33 - 2 n_f`. -/
def b0x3 (nf : Nat) : Int := 11 * CA - 2 * TF2 * (nf : Int)

/-- **Asymptotic freedom, given the formula.**  `b₀ > 0 ⟺ n_f ≤ 16`. -/
theorem b0_positive_iff (nf : Nat) : 0 < b0x3 nf ↔ nf ≤ 16 := by
  unfold b0x3 CA TF2
  omega

/-- Six known flavours: `3 b₀ = 21 > 0`. -/
theorem b0_six_flavours : b0x3 6 = 21 := by decide

end CubeToSU3.CG
