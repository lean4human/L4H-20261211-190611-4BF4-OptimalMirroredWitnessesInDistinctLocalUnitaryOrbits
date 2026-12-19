import ThreeQubitBase
import ProductSpanning
import SpanningCriterion

open Matrix
open scoped BigOperators ComplexOrder

namespace FourBFour

private theorem quadratic_W_prod (a b c : Qubit) :
    quadratic W (prod3 a b c) =
      quadratic 1 a * quadratic 1 b * quadratic 1 c -
        (quadratic pauliZ a * quadratic pauliZ b * quadratic pauliZ c +
         (quadratic pauliX a * quadratic pauliX b * quadratic pauliX c +
          quadratic pauliX a * quadratic pauliY b * quadratic pauliY c +
          quadratic pauliY a * quadratic pauliX b * quadratic pauliY c -
          quadratic pauliY a * quadratic pauliY b * quadratic pauliX c)) := by
  simp only [W, O, G, C, quadratic_sub, quadratic_add, ← kron3_one, quadratic_kron3_prod3]

private theorem bit_quadratics (a : Fin 2) :
    quadratic 1 (bitVector a) = 1 ∧
    quadratic pauliX (bitVector a) = 0 ∧ quadratic pauliY (bitVector a) = 0 ∧
    quadratic pauliZ (bitVector a) = (if a = 0 then 1 else -1) := by
  fin_cases a <;>
    norm_num [quadratic, bitVector, Matrix.mulVec_single_one, Matrix.col_apply, dotProduct,
      Fin.sum_univ_two, Pi.single_apply, Matrix.one_apply, pauliX, pauliY, pauliZ]

private theorem sign_quadratics (a : Fin 2) :
    quadratic 1 (signVector a) = 2 ∧
    quadratic pauliX (signVector a) = (if a = 0 then 2 else -2) ∧
    quadratic pauliY (signVector a) = 0 ∧ quadratic pauliZ (signVector a) = 0 := by
  fin_cases a <;>
    norm_num [quadratic, signVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.one_apply, pauliX, pauliY, pauliZ]

theorem W_computational_zeros (a b : Fin 2) : quadratic W (computationalVector a b) = 0 := by
  rw [computationalVector_factorization]
  change quadratic W (prod3 (bitVector a) (bitVector b) (bitVector (bitParity a b))) = 0
  rw [quadratic_W_prod]
  simp only [(bit_quadratics _).1, (bit_quadratics _).2.1, (bit_quadratics _).2.2.1,
    (bit_quadratics _).2.2.2]
  fin_cases a <;> fin_cases b <;> norm_num [bitParity]

theorem W_sign_zeros (a b : Fin 2) : quadratic W (signProductVector a b) = 0 := by
  change quadratic W (prod3 (signVector a) (signVector b) (signVector (bitParity a b))) = 0
  rw [quadratic_W_prod]
  simp only [(sign_quadratics _).1, (sign_quadratics _).2.1, (sign_quadratics _).2.2.1,
    (sign_quadratics _).2.2.2]
  fin_cases a <;> fin_cases b <;> norm_num [bitParity]

theorem W_product_zeros_annihilate (P : BaseMatrix)
    (hP : ∀ a b c : Qubit, (quadratic W (prod3 a b c)).re = 0 →
      P *ᵥ prod3 a b c = 0) : P = 0 := by
  apply eq_zero_of_annihilates_computational_and_sign P
  · intro a b
    have hf : computationalVector a b = prod3 (bitVector a) (bitVector b) (bitVector (bitParity a b)) :=
      computationalVector_factorization a b
    rw [hf]
    apply hP
    rw [← hf, W_computational_zeros, Complex.zero_re]
  · intro a b
    change P *ᵥ prod3 (signVector a) (signVector b) (signVector (bitParity a b)) = 0
    apply hP
    change (quadratic W (signProductVector a b)).re = 0
    rw [W_sign_zeros, Complex.zero_re]

theorem W_subtraction_obstruction (ε : ℝ) (P : BaseMatrix)
    (hε : 0 < ε) (hP : P.PosSemidef) (hP0 : P ≠ 0) :
    ¬ ∀ a b c : Qubit, 0 ≤ (quadratic (W - (ε : ℂ) • P) (prod3 a b c)).re := by
  have h :=
    subtraction_obstruction_of_product_zeros W (fun t : Qubit × Qubit × Qubit =>
      prod3 t.1 t.2.1 t.2.2)
      (fun M hM => W_product_zeros_annihilate M (fun a b c => hM (a,b,c))) ε hε P hP hP0
  exact fun hs => h (fun t => hs t.1 t.2.1 t.2.2)

private def negIndex₁ : BaseIndex := (0,0,1)
private def negIndex₂ : BaseIndex := (1,1,0)

private def negativeVector : BaseIndex → ℂ := Pi.single negIndex₁ 1 + Pi.single negIndex₂ 1

private theorem negativeVector_quadratic (A : BaseMatrix) :
    quadratic A negativeVector = A negIndex₁ negIndex₁ + A negIndex₁ negIndex₂ +
      A negIndex₂ negIndex₁ + A negIndex₂ negIndex₂ := by
  norm_num [quadratic, negativeVector, Matrix.mulVec_add, Matrix.col_apply,
    dotProduct, Pi.single_apply, negIndex₁, negIndex₂, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private theorem W_negativeVector : quadratic W negativeVector = -6 := by
  rw [negativeVector_quadratic]
  norm_num [negIndex₁, negIndex₂, W, O, G, C, kron3, pauliX, pauliY, pauliZ,
    Matrix.one_apply, Complex.I_sq]

private theorem negativeVector_trace :
    (Matrix.vecMulVec negativeVector (star negativeVector)).trace = 2 := by
  rw [Matrix.trace_vecMulVec]
  norm_num [negativeVector, dotProduct, Pi.single_apply, negIndex₁, negIndex₂,
    Fintype.sum_prod_type, Fin.sum_univ_two]

theorem W_negative_density :
    ∃ ρ : BaseMatrix, ρ.PosSemidef ∧ ρ.trace = 1 ∧ (W * ρ).trace.re < 0 := by
  let D : BaseMatrix := Matrix.vecMulVec negativeVector (star negativeVector)
  refine ⟨(1/2 : ℝ) • D, (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num), ?_, ?_⟩
  · rw [Matrix.trace_smul, show D.trace = 2 from negativeVector_trace]
    norm_num
  · have h : (W * D).trace = quadratic W negativeVector := by
      change (W * Matrix.vecMulVec negativeVector (star negativeVector)).trace = _
      rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
      rfl
    rw [Matrix.mul_smul, Matrix.trace_smul, h, W_negativeVector]
    norm_num

end FourBFour
