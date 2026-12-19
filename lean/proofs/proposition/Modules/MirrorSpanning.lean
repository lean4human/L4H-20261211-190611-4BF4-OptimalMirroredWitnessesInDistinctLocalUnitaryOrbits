import ControlledTensor

open Matrix
open scoped BigOperators ComplexOrder

namespace FourBFour

/-- The local Pauli product exchanging the two base witnesses. -/
def mirrorU : BaseMatrix := kron3 pauliY pauliY pauliY

private theorem y_hermitian : pauliY.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.conjTranspose_apply]

theorem mirrorU_hermitian : mirrorU.IsHermitian := kron3_isHermitian y_hermitian y_hermitian y_hermitian

private theorem y_square : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliY, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Complex.I_sq]

theorem pauliY_unitary : pauliYᴴ * pauliY = 1 ∧ pauliY * pauliYᴴ = 1 := by
  rw [y_hermitian.eq, y_square]
  exact ⟨rfl, rfl⟩

theorem mirrorU_square : mirrorU * mirrorU = 1 := by
  rw [mirrorU, kron3_mul, y_square, kron3_one]

private theorem y_conj_x : pauliY * pauliX * pauliY = -pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliY, pauliX, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_sq]

private theorem y_conj_z : pauliY * pauliZ * pauliY = -pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_sq]

private theorem y_conj_y : pauliY * pauliY * pauliY = pauliY := by
  rw [y_square, one_mul]

theorem mirrorU_conj_W : mirrorU * W * mirrorUᴴ = M := by
  have hconj (A B C : QubitMatrix) :
      mirrorU * kron3 A B C * mirrorU =
        kron3 (pauliY*A*pauliY) (pauliY*B*pauliY) (pauliY*C*pauliY) := by
    simp only [mirrorU, kron3_mul]
  have hO : mirrorU * O * mirrorU = -O := by
    simp only [O, G, C, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      hconj, y_conj_x, y_conj_y, y_conj_z]
    ext i j
    simp [kron3]
    ring
  rw [mirrorU_hermitian.eq, W, M, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    mirrorU_square, hO, sub_neg_eq_add]

end FourBFour
