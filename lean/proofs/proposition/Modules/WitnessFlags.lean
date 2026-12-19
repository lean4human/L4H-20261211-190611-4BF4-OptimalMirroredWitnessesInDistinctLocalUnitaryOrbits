import FlaggedBasis
import MirrorSpanning
import ThreeQubitSpanning
import FlagSparsity

open Matrix
open scoped ComplexOrder

namespace FourBFour

theorem W_optimalOn : optimalOn baseProducts W := by
  refine ⟨W_isHermitian, (base_blockPositive_iff W).mpr W_prod_nonneg, W_negative_density, ?_⟩
  intro ε P hε hP hne hb
  exact W_subtraction_obstruction ε P hε hP hne ((base_blockPositive_iff _).mp hb)

theorem M_optimalOn : optimalOn baseProducts M := by
  rw [← mirrorU_conj_W]
  exact kron3_optimalOn W_optimalOn pauliY_unitary pauliY_unitary pauliY_unitary

private theorem block_pair_optimal {A B C : QubitMatrix}
    (hA : Aᴴ*A = 1 ∧ A*Aᴴ = 1) (hB : Bᴴ*B = 1 ∧ B*Bᴴ = 1)
    (hC : Cᴴ*C = 1 ∧ C*Cᴴ = 1) :
    let S := kron3 A B C
    optimalOn baseProducts (1 - S*O*Sᴴ) ∧ optimalOn baseProducts (1 + S*O*Sᴴ) := by
  let S := kron3 A B C
  have hright : S*Sᴴ = 1 := (kron3_unitary hA hB hC).2
  change optimalOn baseProducts (1 - S*O*Sᴴ) ∧ optimalOn baseProducts (1 + S*O*Sᴴ)
  have hw : S*W*Sᴴ = 1 - S*O*Sᴴ := by
    rw [W, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hright]
  have hm : S*M*Sᴴ = 1 + S*O*Sᴴ := by
    rw [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hright]
  exact ⟨hw ▸ kron3_optimalOn W_optimalOn hA hB hC, hm ▸ kron3_optimalOn M_optimalOn hA hB hC⟩

theorem flagObs_blocks_optimal (i : Fin 3) :
    optimalOn baseProducts (1 - flagObs i) ∧ optimalOn baseProducts (1 + flagObs i) := by
  fin_cases i
  · change optimalOn baseProducts (1 - flagObs 0) ∧ optimalOn baseProducts (1 + flagObs 0)
    rw [flagObs_zero]
    exact ⟨W_optimalOn, M_optimalOn⟩
  · change optimalOn baseProducts (1 - flagObs 1) ∧ optimalOn baseProducts (1 + flagObs 1)
    rw [flagObs_one]
    have hp := And.intro phaseGate_adj_mul phaseGate_mul_adj
    exact block_pair_optimal hp hp hp
  · change optimalOn baseProducts (1 - flagObs 2) ∧ optimalOn baseProducts (1 + flagObs 2)
    rw [flagObs_two]
    have hz := And.intro pauliZ_adj_mul pauliZ_mul_adj
    have ho : (1 : QubitMatrix)ᴴ * 1 = 1 ∧ (1 : QubitMatrix) * (1 : QubitMatrix)ᴴ = 1 := by simp
    exact block_pair_optimal hz ho ho

theorem flagged_pair_optimal :
    optimalOn (flaggedProductVectors 6)
      (flaggedReindex (controlled (fun i => 1 - flagObs (flagType i)))) ∧
    optimalOn (flaggedProductVectors 6)
      (flaggedReindex (controlled (fun i => 1 + flagObs (flagType i)))) :=
  ⟨flaggedReindex_controlled_optimal _ (fun i => (flagObs_blocks_optimal (flagType i)).1),
    flaggedReindex_controlled_optimal _ (fun i => (flagObs_blocks_optimal (flagType i)).2)⟩

theorem flagged_pair_sum :
    flaggedReindex (controlled (fun i => 1 - flagObs (flagType i))) +
      flaggedReindex (controlled (fun i => 1 + flagObs (flagType i))) =
      (2 : ℂ) • (1 : Matrix (FlaggedBasis 6) (FlaggedBasis 6) ℂ) := by
  have hs :
      controlled (fun i => 1 - flagObs (flagType i)) +
        controlled (fun i => 1 + flagObs (flagType i)) =
        (2 : ℂ) • (1 : Matrix (Fin 6 × BaseIndex) (Fin 6 × BaseIndex) ℂ) := by
    ext ⟨s,i⟩ ⟨t,j⟩
    by_cases h : s = t
    · subst t
      by_cases hij : i = j <;> norm_num [controlled, Matrix.one_apply, hij, smul_eq_mul]
    · simp [controlled, Matrix.one_apply, h]
  have h := congrArg flaggedReindex hs
  change (controlled (fun i => 1 - flagObs (flagType i)) +
    controlled (fun i => 1 + flagObs (flagType i))).submatrix
    (flaggedBasisEquiv 6) (flaggedBasisEquiv 6) =
      ((2 : ℂ) • (1 : Matrix (Fin 6 × BaseIndex) (Fin 6 × BaseIndex) ℂ)).submatrix
        (flaggedBasisEquiv 6) (flaggedBasisEquiv 6) at h
  ext i j
  let entry (A : Matrix (FlaggedBasis 6) (FlaggedBasis 6) ℂ) := A i j
  exact (congrArg entry h).trans <|
    congrArg (fun z : ℂ => 2*z) <|
      congrArg entry (Matrix.submatrix_one_equiv (flaggedBasisEquiv 6))

end FourBFour
