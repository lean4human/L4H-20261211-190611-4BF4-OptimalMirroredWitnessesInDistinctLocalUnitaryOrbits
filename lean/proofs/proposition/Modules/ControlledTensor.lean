import ControlledCovariance
import ThreeQubitBase

open Matrix Set
open scoped Kronecker

namespace FourBFour

private theorem kron3_eq_kronecker (A B C : QubitMatrix) :
    kron3 A B C = A ⊗ₖ (B ⊗ₖ C) := by
  ext i j
  exact mul_assoc _ _ _

theorem kron3_mul (A B C D E F : QubitMatrix) :
    kron3 A B C * kron3 D E F = kron3 (A*D) (B*E) (C*F) := by
  simp only [kron3_eq_kronecker, Matrix.mul_kronecker_mul]

theorem kron3_adjoint (A B C : QubitMatrix) :
    (kron3 A B C)ᴴ = kron3 Aᴴ Bᴴ Cᴴ := by
  simp only [kron3_eq_kronecker, Matrix.conjTranspose_kronecker]

theorem kron3_unitary {A B C : QubitMatrix}
    (hA : Aᴴ*A = 1 ∧ A*Aᴴ = 1) (hB : Bᴴ*B = 1 ∧ B*Bᴴ = 1)
    (hC : Cᴴ*C = 1 ∧ C*Cᴴ = 1) :
    (kron3 A B C)ᴴ * kron3 A B C = 1 ∧ kron3 A B C * (kron3 A B C)ᴴ = 1 := by
  constructor
  · rw [kron3_adjoint, kron3_mul, hA.1, hB.1, hC.1, kron3_one]
  · rw [kron3_adjoint, kron3_mul, hA.2, hB.2, hC.2, kron3_one]

def baseProducts : Set (BaseIndex → ℂ) := {v | ∃ a b c : Qubit, v = prod3 a b c}

theorem base_blockPositive_iff (A : BaseMatrix) :
    blockPositiveOn baseProducts A ↔
      ∀ a b c : Qubit, 0 ≤ (quadratic A (prod3 a b c)).re := by
  constructor
  · intro h a b c
    exact h _ ⟨a,b,c,rfl⟩
  · rintro h _ ⟨a,b,c,rfl⟩
    exact h a b c

theorem kron3_mem_baseProducts (A B C : QubitMatrix) {v : BaseIndex → ℂ}
    (hv : v ∈ baseProducts) : kron3 A B C *ᵥ v ∈ baseProducts := by
  obtain ⟨a,b,c,rfl⟩ := hv
  exact ⟨A *ᵥ a, B *ᵥ b, C *ᵥ c, kron3_mulVec_prod3 A B C a b c⟩

theorem kron3_optimalOn {X : BaseMatrix} {A B C : QubitMatrix}
    (hX : optimalOn baseProducts X)
    (hA : Aᴴ*A = 1 ∧ A*Aᴴ = 1) (hB : Bᴴ*B = 1 ∧ B*Bᴴ = 1)
    (hC : Cᴴ*C = 1 ∧ C*Cᴴ = 1) :
    optimalOn baseProducts (kron3 A B C * X * (kron3 A B C)ᴴ) := by
  obtain ⟨hl,hr⟩ := kron3_unitary hA hB hC
  apply optimalOn_conjugate hX hl hr
  · exact fun _ => kron3_mem_baseProducts A B C
  · rw [kron3_adjoint]
    exact fun _ => kron3_mem_baseProducts Aᴴ Bᴴ Cᴴ

end FourBFour
