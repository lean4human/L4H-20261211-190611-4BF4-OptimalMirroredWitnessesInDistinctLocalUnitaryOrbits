import ThreeQubitBase
import ControlObstruction

open Matrix

namespace FourBFour

private def leftPoint : BaseIndex := (0,0,1)
private def rightPoint : BaseIndex := (1,1,0)

private def amplitude : Fin 3 → ℂ := ![4, -(4 * Complex.I), -4]

def flagObs (i : Fin 3) : BaseMatrix :=
  G + Matrix.single leftPoint rightPoint (amplitude i) +
    Matrix.single rightPoint leftPoint (star (amplitude i))

private theorem C_sparse : C =
    Matrix.single leftPoint rightPoint 4 + Matrix.single rightPoint leftPoint 4 := by
  ext ⟨a,b,c⟩ ⟨d,e,f⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases d <;> fin_cases e <;> fin_cases f <;>
    norm_num [C, kron3, pauliX, pauliY, Matrix.single, leftPoint, rightPoint, Complex.I_sq]

theorem flagObs_zero : flagObs 0 = O := by
  rw [O, C_sparse, flagObs]
  simp [amplitude, add_assoc]

theorem flagObs_injective : Function.Injective flagObs := by
  intro i j eq
  have ht := congrArg (fun Y : BaseMatrix => Y leftPoint rightPoint) eq
  have href : flagObs i leftPoint rightPoint = amplitude i := by
    simp [flagObs, G, kron3, pauliZ, leftPoint, rightPoint, Matrix.single]
  have hrep : flagObs j leftPoint rightPoint = amplitude j := by
    simp [flagObs, G, kron3, pauliZ, leftPoint, rightPoint, Matrix.single]
  rw [href, hrep] at ht
  have cases3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have hRe (k : Fin 3) : (amplitude k).re = 4 - 4 * (k.val : ℝ) := by
    rcases cases3 k with rfl | rfl | rfl
    · rw [show amplitude 0 = 4 from rfl, show (0 : Fin 3).val = 0 from rfl]
      norm_num
    · rw [show amplitude 1 = -(4 * Complex.I) from rfl, show (1 : Fin 3).val = 1 from rfl]
      norm_num [Complex.mul_re]
    · rw [show amplitude 2 = -4 from rfl, show (2 : Fin 3).val = 2 from rfl]
      norm_num
  have htRe := congrArg Complex.re ht
  rw [hRe i, hRe j] at htRe
  apply Fin.ext
  exact_mod_cast (show (i.val : ℝ) = (j.val : ℝ) by linarith)

theorem flagObs_triple_trace :
    (flagObs 0 * flagObs 1 * flagObs 2).trace = -64 * Complex.I := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.mul_apply]
  norm_num [flagObs, amplitude, G, kron3, pauliZ, leftPoint, rightPoint, Matrix.single,
    Fintype.sum_prod_type, Fin.sum_univ_two, Complex.I_sq]
  ring

def phaseGate : QubitMatrix := !![1, 0; 0, Complex.I]

theorem phaseGate_adj_mul : phaseGateᴴ * phaseGate = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [phaseGate, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.I_sq, Matrix.one_apply]

theorem phaseGate_mul_adj : phaseGate * phaseGateᴴ = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [phaseGate, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.I_sq, Matrix.one_apply]

theorem pauliZ_adj_mul : pauliZᴴ * pauliZ = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply]

theorem pauliZ_mul_adj : pauliZ * pauliZᴴ = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply]

private def phaseEntry (a : BaseIndex) : ℂ :=
  phaseGate a.1 a.1 * phaseGate a.2.1 a.2.1 * phaseGate a.2.2 a.2.2

private theorem phaseIsDiagonal :
    kron3 phaseGate phaseGate phaseGate = diagonal phaseEntry := by
  ext ⟨a,b,c⟩ ⟨d,e,f⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases d <;> fin_cases e <;> fin_cases f <;>
    norm_num [kron3, phaseEntry, phaseGate, Matrix.diagonal_apply]

private theorem signIsDiagonal :
    kron3 pauliZ 1 1 = diagonal (fun a => pauliZ a.1 a.1) := by
  ext ⟨a,b,c⟩ ⟨d,e,f⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases d <;> fin_cases e <;> fin_cases f <;>
    norm_num [kron3, pauliZ, Matrix.one_apply, Matrix.diagonal_apply]

theorem flagObs_one :
    flagObs 1 = kron3 phaseGate phaseGate phaseGate * O *
      (kron3 phaseGate phaseGate phaseGate)ᴴ := by
  rw [phaseIsDiagonal, Matrix.diagonal_conjTranspose, O, C_sparse]
  ext ⟨a,b,c⟩ ⟨d,e,f⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases d <;> fin_cases e <;> fin_cases f <;>
    norm_num [flagObs, amplitude, G, kron3, pauliZ, phaseEntry, phaseGate, leftPoint, rightPoint,
      Matrix.single, Complex.I_sq]
  ring

theorem flagObs_two :
    flagObs 2 = kron3 pauliZ 1 1 * O * (kron3 pauliZ 1 1)ᴴ := by
  rw [signIsDiagonal, Matrix.diagonal_conjTranspose, O, C_sparse]
  ext ⟨a,b,c⟩ ⟨d,e,f⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases d <;> fin_cases e <;> fin_cases f <;>
    norm_num [flagObs, amplitude, G, kron3, pauliZ, leftPoint, rightPoint, Matrix.single]

end FourBFour
