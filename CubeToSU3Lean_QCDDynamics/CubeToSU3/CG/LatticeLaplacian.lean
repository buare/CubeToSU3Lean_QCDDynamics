/-!
# Δ_spacetime^cube:立方體當格點時的離散拉普拉斯

When the cube is used as the *base space* (the role it plays in
`WilsonAction`), the spatial-derivative part of the curvature has a discrete
counterpart: the graph Laplacian of the cube graph `Q₃`,

    L = 3·1 - A,     A v w = 1  iff  v and w differ in exactly one bit.

This is the one piece of `Δ_spacetime` that the cube supplies by itself.

## Contents

* `chi S v = (-1)^{|S ∧ v|}` — the eight characters of `(ℤ/2)³`, one per
  vertex `S`.
* `laplacian_eigen` — `L χ_S = 2|S| χ_S`: every character is an eigenvector,
  with eigenvalue twice the number of yang lines of `S`.
* `chi_orthogonal` — `Σ_v χ_S(v) χ_T(v) = 8 δ_ST`: the eight eigenvectors are
  independent, so they are all of them.
* `spectrum_multiplicities` — the eigenvalues `0, 2, 4, 6` occur `1, 3, 3, 1`
  times: the binomial layers of the cube, now as a spectrum.

Role boundary (as in `WilsonAction`): here the cube is the base graph, not the
colour space.  Nothing links these eight vertices to the three colours.  The
continuum limit (lattice spacing `a → 0`) is external and not treated.

Exact arithmetic, no Mathlib.
-/

namespace CubeToSU3.CG.Lattice3

/-- Vertices of the cube: three bits. -/
abbrev V := Fin 8

/-- Bit `i` of a vertex, as `0` or `1`. -/
def bit (v : V) (i : Fin 3) : Nat := (v.val / 2 ^ i.val) % 2

/-- Number of yang lines. -/
def weight (v : V) : Nat := bit v 0 + bit v 1 + bit v 2

/-- Hamming distance. -/
def dist (v w : V) : Nat :=
  (if bit v 0 = bit w 0 then 0 else 1) + (if bit v 1 = bit w 1 then 0 else 1)
    + (if bit v 2 = bit w 2 then 0 else 1)

/-- Graph Laplacian of `Q₃`: degree 3 on the diagonal, `-1` on edges. -/
def L (v w : V) : Int :=
  if v = w then 3 else if dist v w = 1 then -1 else 0

/-- Sum over the eight vertices. -/
def sum8 (f : V → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

/-- The characters `χ_S(v) = (-1)^{|S ∧ v|}`. -/
def chi (S v : V) : Int :=
  if (bit S 0 * bit v 0 + bit S 1 * bit v 1 + bit S 2 * bit v 2) % 2 = 0 then 1 else -1

/-- Laplacian applied to a function on the vertices. -/
def applyL (x : V → Int) (v : V) : Int := sum8 (fun w => L v w * x w)

theorem L_symm : ∀ v w : V, L v w = L w v := by decide

/-- Every vertex has three neighbours: the row sums of `L` vanish. -/
theorem L_row_sum_zero : ∀ v : V, sum8 (fun w => L v w) = 0 := by decide

/-- **The eigenvalue equation.**  `L χ_S = 2|S| χ_S`. -/
theorem laplacian_eigen :
    ∀ S v : V, applyL (chi S) v = 2 * (weight S : Int) * chi S v := by decide

/-- The eight eigenvectors are mutually orthogonal, hence a basis. -/
theorem chi_orthogonal :
    ∀ S T : V, sum8 (fun v => chi S v * chi T v) = if S = T then 8 else 0 := by decide

/-- Number of vertices with a given weight. -/
def layerCount (k : Nat) : Nat :=
  (List.finRange 8).countP (fun v => weight v = k)

/-- **Spectrum with multiplicities.**  Eigenvalue `2k` occurs `C(3,k)` times:
`0, 2, 4, 6` with multiplicities `1, 3, 3, 1`. -/
theorem spectrum_multiplicities :
    layerCount 0 = 1 ∧ layerCount 1 = 3 ∧ layerCount 2 = 3 ∧ layerCount 3 = 1 := by
  decide

/-- The zero mode is the constant function: the only eigenvalue-zero character
is `S = 0`, and `χ₀ ≡ 1`. -/
theorem zero_mode_constant : ∀ v : V, chi 0 v = 1 := by decide

end CubeToSU3.CG.Lattice3
