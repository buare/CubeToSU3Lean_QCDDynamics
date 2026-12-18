import CubeToSU3.Cube

/-!
# The cube as three qubits: flipping one yao is `X₁ + X₂ + X₃`

`CubeInD` and `CubeInDSpectrum` take the route along the 乾-坤 body diagonal:
the cube is hidden in the `3 × 3` matrix `D`, and `H = i·D` has the form of a
three-level Hamiltonian.  This file takes the other route, in which **the eight
vertices themselves are the basis states.**

A trigram is three yao, each 陰 or 陽, so the eight vertices of the cube are the
eight basis states `|b₂ b₁ b₀⟩` of three qubits (bit `0` is 上爻, as in
`QianKunAxis`; vertex `i` has `i = 4 b₂ + 2 b₁ + b₀`).  Two vertices are joined
by an edge exactly when they differ in one yao.  So the cube's adjacency matrix
`A` from `Cube.lean` is the operator "flip one yao, in all three ways":

    A = X ⊗ I ⊗ I + I ⊗ X ⊗ I + I ⊗ I ⊗ X        (`A_eq_three_qubit_X`)

where `X` is the Pauli flip `|0⟩ ↔ |1⟩`.  Read as a Hamiltonian, `H = A` is three
uncoupled spins in a transverse field.

Its spectrum is explicit.  For each vertex `s`, the Walsh (Hadamard) vector
`w_s(i) = (-1)^{popcount(s AND i)}` is an eigenvector with energy
`3 - 2·|s|`, where `|s|` is the number of yang yao of `s`
(`A_walsh_eigen`).  The eight Walsh vectors are mutually orthogonal
(`walsh_orthogonal`), so they form a full eigenbasis, and counting vertices by
yao-weight gives the energies

    3, 1, -1, -3   with multiplicities   1, 3, 3, 1     (`energy_multiplicities`).

The ground and top states are the uniform and the alternating vectors:
`w_坤 = (1,…,1)` has energy `3` and `w_乾` (the chirality `S` of `Cube.lean`) has
energy `-3`.

Everything is an integer identity on `Fin 8`, checked by `decide` with the Lean
core only.

**Reading.**  This is a mathematical correspondence: the cube's "flip one yao"
operator has the form of a three-qubit Hamiltonian.  It is not a claim that the
trigrams are physical qubits.
-/

namespace CubeToSU3.Qubits

open CubeToSU3

/-! ## One qubit -/

/-- The identity on one qubit. -/
def I2 (a b : Fin 2) : Int := if a = b then 1 else 0

/-- The Pauli flip `X`. -/
def X (a b : Fin 2) : Int := if a = b then 0 else 1

/-- Bit `k` of a vertex label, as a one-qubit index. -/
def bit (k : Nat) (i : Fin 8) : Fin 2 :=
  ⟨(i.val / 2 ^ k) % 2, Nat.mod_lt _ (by decide)⟩

/-- The Kronecker product `M₂ ⊗ M₁ ⊗ M₀` on three qubits, in the ordering
    `i = 4 b₂ + 2 b₁ + b₀`. -/
def tensor3 (M₂ M₁ M₀ : Fin 2 → Fin 2 → Int) (i j : Fin 8) : Int :=
  M₂ (bit 2 i) (bit 2 j) * M₁ (bit 1 i) (bit 1 j) * M₀ (bit 0 i) (bit 0 j)

/-! ## The adjacency matrix is `X₁ + X₂ + X₃` -/

/-- **Flipping one yao is the sum of three Pauli flips.** -/
theorem A_eq_three_qubit_X : ∀ i j : Fin 8,
    A i j = tensor3 X I2 I2 i j + tensor3 I2 X I2 i j + tensor3 I2 I2 X i j := by
  decide

/-- Flip yao `k` of vertex `i`. -/
def flip (k : Fin 3) (i : Fin 8) : Fin 8 :=
  ⟨(i.val ^^^ 2 ^ k.val) % 8, Nat.mod_lt _ (by decide)⟩

/-- Two vertices are adjacent exactly when one yao flips the first into the
    second. -/
theorem A_eq_one_iff_flip : ∀ i j : Fin 8,
    A i j = 1 ↔ (j = flip 0 i ∨ j = flip 1 i ∨ j = flip 2 i) := by
  decide

/-- Each `Xₖ` acts as "flip yao `k`". -/
theorem X_flips : ∀ i j : Fin 8,
    tensor3 I2 I2 X i j = (if j = flip 0 i then 1 else 0) ∧
    tensor3 I2 X I2 i j = (if j = flip 1 i then 1 else 0) ∧
    tensor3 X I2 I2 i j = (if j = flip 2 i then 1 else 0) := by
  decide

/-! ## The spectrum: Walsh vectors -/

/-- Number of yang yao among the three bits of `n`. -/
def popc (n : Nat) : Nat := n % 2 + (n / 2) % 2 + (n / 4) % 2

/-- The Walsh (Hadamard) vector of vertex `s`. -/
def walsh (s : Fin 8) (i : Fin 8) : Int :=
  if popc (s.val &&& i.val) % 2 = 0 then 1 else -1

/-- **The eigenvectors.**  `A w_s = (3 - 2|s|) w_s`, with `|s|` the yao-weight. -/
theorem A_walsh_eigen : ∀ s i : Fin 8,
    mulVec8 A (walsh s) i = (3 - 2 * (weight s : Int)) * walsh s i := by
  decide

/-- The eight Walsh vectors are mutually orthogonal, hence a full eigenbasis. -/
theorem walsh_orthogonal : ∀ s t : Fin 8, s ≠ t →
    (List.finRange 8).foldl (fun acc i => acc + walsh s i * walsh t i) 0 = 0 := by
  decide

/-- Each Walsh vector has squared length `8`. -/
theorem walsh_norm_sq : ∀ s : Fin 8,
    (List.finRange 8).foldl (fun acc i => acc + walsh s i * walsh s i) 0 = 8 := by
  decide

/-- **Energies and multiplicities.**  Counting vertices by yao-weight: energy `3`
    once (坤), `1` three times, `-1` three times, `-3` once (乾). -/
theorem energy_multiplicities :
    (List.finRange 8).countP (fun s => 3 - 2 * (weight s : Int) == 3) = 1 ∧
    (List.finRange 8).countP (fun s => 3 - 2 * (weight s : Int) == 1) = 3 ∧
    (List.finRange 8).countP (fun s => 3 - 2 * (weight s : Int) == -1) = 3 ∧
    (List.finRange 8).countP (fun s => 3 - 2 * (weight s : Int) == -3) = 1 := by
  decide

/-- The energy-`3` state is uniform, and the energy-`-3` state is the chirality
    `S` of `Cube.lean`. -/
theorem extreme_states : (∀ i : Fin 8, walsh 0 i = 1) ∧ (∀ i : Fin 8, walsh 7 i = S i) := by
  decide

/-- **The cube as three qubits, in one statement.** -/
theorem cube_three_qubits :
    (∀ i j : Fin 8,
      A i j = tensor3 X I2 I2 i j + tensor3 I2 X I2 i j + tensor3 I2 I2 X i j) ∧
    (∀ s i : Fin 8, mulVec8 A (walsh s) i = (3 - 2 * (weight s : Int)) * walsh s i) ∧
    (∀ s t : Fin 8, s ≠ t →
      (List.finRange 8).foldl (fun acc i => acc + walsh s i * walsh t i) 0 = 0) :=
  ⟨A_eq_three_qubit_X, A_walsh_eigen, walsh_orthogonal⟩

/-! ## Axiom audit -/

#print axioms A_eq_three_qubit_X
#print axioms A_eq_one_iff_flip
#print axioms X_flips
#print axioms A_walsh_eigen
#print axioms walsh_orthogonal
#print axioms walsh_norm_sq
#print axioms energy_multiplicities
#print axioms extreme_states
#print axioms cube_three_qubits

end CubeToSU3.Qubits
