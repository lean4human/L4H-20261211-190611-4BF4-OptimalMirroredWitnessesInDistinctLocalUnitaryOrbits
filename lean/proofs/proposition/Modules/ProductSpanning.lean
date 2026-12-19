import Mathlib

open Matrix

namespace FourBFour

abbrev ThreeBits := Fin 2 × Fin 2 × Fin 2

def bitParity (a b : Fin 2) : Fin 2 := if a = b then 0 else 1

def bitVector (a : Fin 2) : Fin 2 → ℂ := Pi.single a 1

def signVector (a : Fin 2) : Fin 2 → ℂ := ![1, if a = 0 then 1 else -1]

def computationalVector (a b : Fin 2) : ThreeBits → ℂ :=
  Pi.single (a,b,bitParity a b) 1

def signProductVector (a b : Fin 2) : ThreeBits → ℂ :=
  fun i => signVector a i.1 * signVector b i.2.1 * signVector (bitParity a b) i.2.2

theorem computationalVector_factorization (a b : Fin 2) :
    computationalVector a b =
      fun i => bitVector a i.1 * bitVector b i.2.1 * bitVector (bitParity a b) i.2.2 := by
  funext ⟨i,j,k⟩
  simp only [computationalVector, bitVector, Pi.single_apply, Prod.mk.injEq]
  by_cases ha : i = a <;> by_cases hb : j = b <;> by_cases hk : k = bitParity a b <;>
    simp [ha,hb,hk]

/-- The even computational vectors with the four even-sign product vectors
span the full three-qubit space. The odd coordinates give a Walsh system. -/
theorem eq_zero_of_annihilates_computational_and_sign
    (P : Matrix ThreeBits ThreeBits ℂ)
    (hc : ∀ a b, P *ᵥ computationalVector a b = 0)
    (hs : ∀ a b, P *ᵥ signProductVector a b = 0) :
    P = 0 := by
  ext row col
  have he (a b : Fin 2) : P row (a,b,bitParity a b) = 0 := by
    have h := congrFun (hc a b) row
    simpa only [computationalVector, Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply]
      using h
  have he₀ : P row (0,0,0) = 0 := by simpa [bitParity] using he 0 0
  have he₁ : P row (0,1,1) = 0 := by simpa [bitParity] using he 0 1
  have he₂ : P row (1,0,1) = 0 := by simpa [bitParity] using he 1 0
  have he₃ : P row (1,1,0) = 0 := by simpa [bitParity] using he 1 1
  have h₀ := congrFun (hs 0 0) row
  have h₁ := congrFun (hs 0 1) row
  have h₂ := congrFun (hs 1 0) row
  have h₃ := congrFun (hs 1 1) row
  norm_num [Matrix.mulVec, dotProduct, signProductVector, signVector, bitParity,
    Fintype.sum_prod_type, Fin.sum_univ_two, he₀, he₁, he₂, he₃] at h₀ h₁ h₂ h₃
  have ho₀ : P row (0,0,1) = 0 := by linear_combination (h₀ - h₁ - h₂ + h₃) / 4
  have ho₁ : P row (0,1,0) = 0 := by linear_combination (h₀ - h₁ + h₂ - h₃) / 4
  have ho₂ : P row (1,0,0) = 0 := by linear_combination (h₀ + h₁ - h₂ - h₃) / 4
  have ho₃ : P row (1,1,1) = 0 := by linear_combination (h₀ + h₁ + h₂ + h₃) / 4
  rcases col with ⟨i,j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact he₀
  · exact ho₀
  · exact ho₁
  · exact he₁
  · exact ho₂
  · exact he₂
  · exact he₃
  · exact ho₃

end FourBFour
