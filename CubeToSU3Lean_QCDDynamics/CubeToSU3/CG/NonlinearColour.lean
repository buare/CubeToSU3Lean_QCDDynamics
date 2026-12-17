import CubeToSU3.CG.BCJ
import CubeToSU3.CG.Gluons

/-!
# Δ_nonlinear:膠子自作用的色結構

The QCD field strength `F = dA + g[A,A]` makes the Yang–Mills density
`-¼ tr F²` contain two self-interaction terms beyond the free part:

* a cubic term `g · (∂A)·[A,A]`   — the three-gluon vertex,
* a quartic term `g² · [A,A]·[A,A]` — the four-gluon vertex.

Their *coefficients* `g`, `g²` are physics; their *colour structure* is pure
Lie algebra.  This module proves that the colour structure is supplied by the
same brackets the cube already gives, and nothing else.

## Contents

* `f3 A B C = ⟨[A,B], C⟩` — the three-gluon colour tensor (the structure
  constants in the trace-form basis).  `f3_antisymm`, `f3_cyclic`: it is
  totally antisymmetric.
* `f3_identity_decouples` — pairing with the identity gives zero: the ninth,
  colour-singlet direction never enters a gluon vertex.  (Same fact as
  `no_ninth_gluon`, seen from the interaction side.)
* `form_dual` — the matrix units are self-dual up to transposition under the
  trace form: `⟨E_ab, E_cd⟩ = δ_bc δ_ad`, so `E_ji` is the dual of `E_ij`.
* **`quartic_is_glued`** — the four-gluon colour factor is two three-gluon
  vertices glued by one internal gluon line:

      ⟨[A,B],[C,D]⟩ = Σ_{i,j} f3(A,B,E_ji) · f3(C,D,E_ij).

  This is the colour content of the statement "the quartic vertex is forced
  by gauge invariance once the cubic one is fixed".
* `glued_bcj` — in glued form, the three channels satisfy
  `c_s + c_t + c_u = 0`: the Jacobi identity is exactly the constraint on the
  four-gluon colour tensor.

So for `Δ_nonlinear` the cube supplies the full colour tensor; the only
external input is the coupling `g_s` (which classically can even be absorbed
into the field, leaving `g_s²` in front of the matter source).

Exact integer arithmetic, no Mathlib.  Nothing here is a new physical claim.
-/

set_option maxHeartbeats 20000000

namespace CubeToSU3.CG

/-- The three-gluon colour tensor `⟨[A,B], C⟩`. -/
def f3 (A B C : Mat) : Int := form (br A B) C

/-- Antisymmetric in the first two legs. -/
theorem f3_antisymm :
    ∀ a b c d e g : Idx, f3 (E a b) (E c d) (E e g) = - f3 (E c d) (E a b) (E e g) := by
  decide

/-- Cyclic in the three legs: with antisymmetry, totally antisymmetric. -/
theorem f3_cyclic :
    ∀ a b c d e g : Idx, f3 (E a b) (E c d) (E e g) = f3 (E c d) (E e g) (E a b) := by
  decide

/-- The colour-singlet direction decouples from every gluon vertex. -/
theorem f3_identity_decouples : ∀ a b c d : Idx, f3 (E a b) (E c d) idm = 0 := by
  decide

/-- The trace form pairs `E_ab` with `E_ba`: `E_ji` is the dual of `E_ij`. -/
theorem form_dual :
    ∀ a b c d : Idx, form (E a b) (E c d) = delta b c * delta a d := by
  decide

/-- Two three-gluon vertices glued by one internal line, summed over the
nine directions (the singlet contributes nothing by `f3_identity_decouples`). -/
def glue (A B C D : Mat) : Int :=
  sum3 (fun i => sum3 (fun j => f3 A B (E j i) * f3 C D (E i j)))

/-- **The four-gluon colour factor is two three-gluon vertices glued.** -/
theorem quartic_is_glued :
    ∀ a b c d e g h k : Idx,
      cS (E a b) (E c d) (E e g) (E h k)
        = glue (E a b) (E c d) (E e g) (E h k) := by
  decide

/-- The other two channels are the same gluing with the legs permuted. -/
theorem cT_is_glue (A B C D : Mat) : cT A B C D = cS B C A D := rfl
theorem cU_is_glue (A B C D : Mat) : cU A B C D = cS C A B D := rfl

/-- **BCJ in glued form.**  The three channel gluings cancel:
the Jacobi identity is precisely the constraint on the four-gluon colour
tensor. -/
theorem glued_bcj :
    ∀ a b c d e g h k : Idx,
      glue (E a b) (E c d) (E e g) (E h k)
        + glue (E c d) (E e g) (E a b) (E h k)
        + glue (E e g) (E a b) (E c d) (E h k) = 0 := by
  intro a b c d e g h k
  rw [← quartic_is_glued a b c d e g h k,
      ← quartic_is_glued c d e g a b h k,
      ← quartic_is_glued e g a b c d h k]
  have := bcj a b c d e g h k
  simp only [cT, cU, cS] at this ⊢
  exact this

end CubeToSU3.CG
