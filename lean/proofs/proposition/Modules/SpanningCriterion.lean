import Mathlib

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace FourBFour

variable {ι τ : Type*} [Fintype ι]

/-- A positive semidefinite matrix annihilates every vector whose
quadratic expectation is zero. -/
theorem mulVec_eq_zero_of_posSemidef_quadratic_re_eq_zero
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) {v : ι → ℂ}
    (hv : (star v ⬝ᵥ (P *ᵥ v)).re = 0) :
    P *ᵥ v = 0 := by
  classical
  obtain ⟨Q, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have hinner : star v ⬝ᵥ ((star Q * Q) *ᵥ v) = star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
      Matrix.star_eq_conjTranspose]
  rw [hinner] at hv
  have hsum : (∑ i, Complex.normSq ((Q *ᵥ v) i)) = 0 := by
    simpa only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re] using hv
  have hzero : Q *ᵥ v = 0 := by
    funext i
    apply Complex.normSq_eq_zero.mp
    have h := Finset.single_le_sum
      (f := fun j => Complex.normSq ((Q *ᵥ v) j))
      (fun j _ => Complex.normSq_nonneg ((Q *ᵥ v) j)) (Finset.mem_univ i)
    rw [hsum] at h
    exact le_antisymm h (Complex.normSq_nonneg _)
  rw [← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]

/-- If the product vectors with zero expectation span the space, subtracting
a nonzero positive semidefinite term destroys block positivity. -/
theorem subtraction_obstruction_of_product_zeros
    (W : Matrix ι ι ℂ) (product : τ → ι → ℂ)
    (hspan : ∀ P : Matrix ι ι ℂ,
      (∀ t, (star (product t) ⬝ᵥ (W *ᵥ product t)).re = 0 → P *ᵥ product t = 0) →
      P = 0)
    (ε : ℝ) (hε : 0 < ε) (P : Matrix ι ι ℂ) (hP : P.PosSemidef) (hP0 : P ≠ 0) :
    ¬ ∀ t, 0 ≤ (star (product t) ⬝ᵥ ((W - (ε : ℂ) • P) *ᵥ product t)).re := by
  intro hsub
  apply hP0
  apply hspan
  intro t ht
  apply mulVec_eq_zero_of_posSemidef_quadratic_re_eq_zero hP
  have h := hsub t
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, Complex.sub_re, ht, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_sub] at h
  have hn := (Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg (product t))).1
  have hle : (star (product t) ⬝ᵥ (P *ᵥ product t)).re ≤ 0 := by
    by_contra! hp
    exact (not_le_of_gt (mul_pos hε hp)) (neg_nonneg.mp h)
  exact le_antisymm hle hn

end FourBFour
