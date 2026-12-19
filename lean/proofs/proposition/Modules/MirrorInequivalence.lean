import WitnessFlags
import ControlObstruction

open Matrix
open scoped Kronecker

namespace FourBFour

abbrev FlagMatrix := Matrix (Fin 6 × BaseIndex) (Fin 6 × BaseIndex) ℂ

private theorem controlled_left_tensor (A : Fin 6 → BaseMatrix)
    (U : Matrix (Fin 6) (Fin 6) ℂ) (V : BaseMatrix)
    (b a : Fin 6) (x y : BaseIndex) :
    (controlled A * (U ⊗ₖ V)) (b,x) (a,y) = U b a * (A b * V) x y := by
  change (∑ i : Fin 6 × BaseIndex, (if b = i.1 then A b x i.2 else 0) *
    (U i.1 a * V i.2 y)) = U b a * ∑ i : BaseIndex, A b x i * V i y
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single b]
  · simp only [ite_true]
    ring
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

private theorem tensor_right_controlled (A : Fin 6 → BaseMatrix)
    (U : Matrix (Fin 6) (Fin 6) ℂ) (V : BaseMatrix)
    (b a : Fin 6) (x y : BaseIndex) :
    ((U ⊗ₖ V) * controlled A) (b,x) (a,y) = U b a * (V * A a) x y := by
  change (∑ i : Fin 6 × BaseIndex, (U b i.1 * V x i.2) *
    (if i.1 = a then A i.1 i.2 y else 0)) = U b a * ∑ i : BaseIndex, V x i * A a i y
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single a]
  · simp only [ite_true, mul_assoc]
  · intro t _ ht
    simp [ht]
  · simp

private def blockObs : FlagMatrix :=
  controlled (fun a => flagObs (flagType a))

theorem flagWitness_sub :
    controlled (fun a => 1 - flagObs (flagType a)) = (1 : FlagMatrix) - blockObs := by
  ext ⟨b,x⟩ ⟨a,y⟩
  by_cases h : b = a
  · subst a
    simp [blockObs, controlled, Matrix.one_apply]
  · simp [blockObs, controlled, Matrix.one_apply, h]

theorem flagWitness_add :
    controlled (fun a => 1 + flagObs (flagType a)) = (1 : FlagMatrix) + blockObs := by
  ext ⟨b,x⟩ ⟨a,y⟩
  by_cases h : b = a
  · subst a
    simp [blockObs, controlled, Matrix.one_apply]
  · simp [blockObs, controlled, Matrix.one_apply, h]

theorem controlled_mirrors_inequivalent
    (U : Matrix (Fin 6) (Fin 6) ℂ) (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1)
    (V : BaseMatrix) (hVL : Vᴴ * V = 1) (hVR : V * Vᴴ = 1) :
    controlled (fun a => 1 + flagObs (flagType a)) ≠
      (U ⊗ₖ V) * controlled (fun a => 1 - flagObs (flagType a)) * (U ⊗ₖ V)ᴴ := by
  intro h
  rw [flagWitness_add, flagWitness_sub] at h
  have hunit : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = (1 : FlagMatrix) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUL, hVL,
      Matrix.one_kronecker_one]
  have hmul := congrArg (fun Q : FlagMatrix => Q * (U ⊗ₖ V)) h
  have hanti : blockObs * (U ⊗ₖ V) = -((U ⊗ₖ V) * blockObs) := by
    simp only [Matrix.mul_assoc _ ((U ⊗ₖ V)ᴴ), hunit, Matrix.mul_one, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one] at hmul
    abel_nf at hmul ⊢
    exact add_left_cancel hmul
  have he (b a : Fin 6) (hU : U b a ≠ 0) :
      flagObs (flagType b) * V = -(V * flagObs (flagType a)) := by
    ext x y
    have hh := congrArg (fun Q : FlagMatrix => Q (b,x) (a,y)) hanti
    change (blockObs * (U ⊗ₖ V)) (b,x) (a,y) =
      -(((U ⊗ₖ V) * blockObs) (b,x) (a,y)) at hh
    rw [blockObs, controlled_left_tensor, tensor_right_controlled, ← mul_neg] at hh
    exact mul_left_cancel₀ hU hh
  have ha := same_label_anticommute flagObs flagObs_injective U hUL hUR V hVL hVR he
  have hz := triple_trace_zero (flagObs 0) (flagObs 1) (flagObs 2) V hVL hVR
    (ha 0) (ha 1) (ha 2)
  rw [flagObs_triple_trace] at hz
  exact (by norm_num [Complex.I_ne_zero] : -64 * Complex.I ≠ 0) hz

theorem flagged_mirrors_inequivalent
    (U : (i : Fin 4) → Matrix (Fin (flaggedDim 6 i)) (Fin (flaggedDim 6 i)) ℂ)
    (hU : ∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) :
    let T : Matrix (FlaggedBasis 6) (FlaggedBasis 6) ℂ :=
      fun a b => ∏ i : Fin 4, U i (a i) (b i)
    flaggedReindex (controlled (fun a => 1 + flagObs (flagType a))) ≠
      T * flaggedReindex (controlled (fun a => 1 - flagObs (flagType a))) * Tᴴ := by
  intro T h
  let V := kron3 (U 1) (U 2) (U 3)
  let u : Matrix (Fin 6) (Fin 6) ℂ := U 0
  let K : FlagMatrix := u ⊗ₖ V
  have hTV : T = flaggedReindex K := flaggedTensor_entries U
  rw [hTV, ← flaggedReindex_adjoint, ← flaggedReindex_mul, ← flaggedReindex_mul] at h
  have hinj : Function.Injective (@flaggedReindex 6) := by
    intro A B hAB
    ext a b
    have hv := congrArg (fun M : Matrix (FlaggedBasis 6) (FlaggedBasis 6) ℂ =>
      M ((flaggedBasisEquiv 6).symm a) ((flaggedBasisEquiv 6).symm b)) hAB
    simpa [flaggedReindex] using hv
  have hv := kron3_unitary (hU 1) (hU 2) (hU 3)
  exact controlled_mirrors_inequivalent u (hU 0).1 (hU 0).2 V hv.1 hv.2 (hinj h)

end FourBFour
