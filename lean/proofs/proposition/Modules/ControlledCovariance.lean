import ControlledOptimal

open Matrix Set
open scoped ComplexOrder

namespace FourBFour

variable {ι : Type*} [Fintype ι]

theorem blockPositiveOn_conjugate {vectors : Set (ι → ℂ)} {A U : Matrix ι ι ℂ}
    (hA : blockPositiveOn vectors A)
    (hU : ∀ v ∈ vectors, Uᴴ *ᵥ v ∈ vectors) :
    blockPositiveOn vectors (U * A * Uᴴ) := by
  intro v hv
  have hstar : star (Uᴴ *ᵥ v) = star v ᵥ* U := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  change 0 ≤ (star v ⬝ᵥ ((U * A * Uᴴ) *ᵥ v)).re
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hstar]
  exact hA _ (hU v hv)

/-- Unitary conjugation preserves optimality when both directions carry
allowed product vectors to allowed product vectors. -/
theorem optimalOn_conjugate [DecidableEq ι] {vectors : Set (ι → ℂ)}
    {A U : Matrix ι ι ℂ} (hA : optimalOn vectors A)
    (hleft : Uᴴ * U = 1) (hright : U * Uᴴ = 1)
    (hU : ∀ v ∈ vectors, U *ᵥ v ∈ vectors)
    (hUadj : ∀ v ∈ vectors, Uᴴ *ᵥ v ∈ vectors) :
    optimalOn vectors (U * A * Uᴴ) := by
  refine ⟨?_, blockPositiveOn_conjugate hA.2.1 hUadj, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.1.eq, Matrix.mul_assoc]
  · obtain ⟨ρ,hρ,htrace,hneg⟩ := hA.2.2.1
    have hcancel (B : Matrix ι ι ℂ) : Uᴴ * (U * B) = B := by
      rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]
    have htrace' (B : Matrix ι ι ℂ) : (U * B * Uᴴ).trace = B.trace := by
      rw [Matrix.trace_mul_comm, hcancel]
    refine ⟨U * ρ * Uᴴ, hρ.mul_mul_conjTranspose_same U, (htrace' _).trans htrace, ?_⟩
    have he : U * A * Uᴴ * (U * ρ * Uᴴ) = U * (A * ρ) * Uᴴ := by
      calc
        _ = U * ((A * (Uᴴ * U)) * ρ) * Uᴴ := by noncomm_ring
        _ = _ := by rw [hleft, Matrix.mul_one]
    rwa [he, htrace']
  · intro ε P hε hP hne hbp
    let Q := Uᴴ * P * U
    have hQ : Q.PosSemidef := hP.conjTranspose_mul_mul_same U
    have hQne : Q ≠ 0 := by
      intro he
      apply hne
      have h : U * Q * Uᴴ = P := by
        calc
          _ = (U * Uᴴ) * P * (U * Uᴴ) := by unfold Q; noncomm_ring
          _ = _ := by rw [hright, Matrix.one_mul, Matrix.mul_one]
      rw [he, Matrix.mul_zero, Matrix.zero_mul] at h
      exact h.symm
    have hc := blockPositiveOn_conjugate (U := Uᴴ) hbp (by
      rw [Matrix.conjTranspose_conjTranspose]
      exact hU)
    rw [Matrix.conjTranspose_conjTranspose] at hc
    have he : Uᴴ * (U * A * Uᴴ - (ε : ℂ) • P) * U = A - (ε : ℂ) • Q := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc
        _ = (Uᴴ * U) * A * (Uᴴ * U) := by noncomm_ring
        _ = _ := by rw [hleft, Matrix.one_mul, Matrix.mul_one]
    rw [he] at hc
    exact hA.2.2.2 ε Q hε hQ hQne hc

end FourBFour
