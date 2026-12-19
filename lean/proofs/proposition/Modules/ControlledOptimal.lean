import Mathlib

open Matrix Set
open scoped ComplexOrder

namespace FourBFour

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

private def evalQuadratic (A : Matrix ι ι ℂ) (v : ι → ℂ) : ℂ :=
  star v ⬝ᵥ (A *ᵥ v)

def blockPositiveOn (vectors : Set (ι → ℂ)) (A : Matrix ι ι ℂ) : Prop :=
  ∀ v ∈ vectors, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re

def optimalOn (vectors : Set (ι → ℂ)) (A : Matrix ι ι ℂ) : Prop :=
  A.IsHermitian ∧ blockPositiveOn vectors A ∧
    (∃ ρ : Matrix ι ι ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧ (A * ρ).trace.re < 0) ∧
    ∀ (ε : ℝ) (P : Matrix ι ι ℂ),
      0 < ε → P.PosSemidef → P ≠ 0 → ¬ blockPositiveOn vectors (A - (ε : ℂ) • P)

def flagProduct (q : σ → ℂ) (v : ι → ℂ) : σ × ι → ℂ :=
  fun x => q x.1 * v x.2

def flagProducts (vectors : Set (ι → ℂ)) : Set (σ × ι → ℂ) :=
  {x | ∃ (q : σ → ℂ) (v : ι → ℂ), v ∈ vectors ∧ x = flagProduct q v}

variable [DecidableEq σ]

def controlled (A : σ → Matrix ι ι ℂ) : Matrix (σ × ι) (σ × ι) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then A x.1 x.2 y.2 else 0

def flagBlock (B : Matrix (σ × ι) (σ × ι) ℂ) (s : σ) : Matrix ι ι ℂ :=
  B.submatrix (fun i => (s, i)) (fun j => (s, j))

omit [Fintype ι] [Fintype σ] in
@[simp] theorem flagBlock_controlled (A : σ → Matrix ι ι ℂ) (s : σ) :
    flagBlock (controlled A) s = A s := by
  ext i j
  simp [flagBlock, controlled]

omit [Fintype ι] [Fintype σ] in
theorem controlled_isHermitian (A : σ → Matrix ι ι ℂ) (hA : ∀ s, (A s).IsHermitian) :
    (controlled A).IsHermitian := by
  apply Matrix.IsHermitian.ext
  rintro ⟨s,i⟩ ⟨t,j⟩
  by_cases h : s = t
  · subst t
    simpa [controlled] using (hA s).apply i j
  · simp [controlled, h, Ne.symm h]

private theorem sum_at_flag (s : σ) (f : σ → ι → ℂ) :
    (∑ t, ∑ j, if t = s then f t j else 0) = ∑ j, f s j := by
  rw [Finset.sum_comm]
  simp

theorem controlled_mul (A B : σ → Matrix ι ι ℂ) :
    controlled A * controlled B = controlled (fun s => A s * B s) := by
  ext ⟨s,i⟩ ⟨t,j⟩
  change ((∑ x : σ × ι, (if s = x.1 then A s i x.2 else 0) *
    (if x.1 = t then B x.1 x.2 j else 0)) : ℂ) =
      if s = t then (A s * B s) i j else 0
  rw [Fintype.sum_prod_type]
  simp_rw [show ∀ u : σ, (s = u) = (u = s) from fun u => propext eq_comm, ite_mul, zero_mul]
  rw [sum_at_flag]
  by_cases h : s = t
  · simp only [h, ite_true, Matrix.mul_apply]
  · simp only [h, Ne.symm h, ite_false, mul_zero, Finset.sum_const_zero]

theorem trace_controlled (A : σ → Matrix ι ι ℂ) :
    (controlled A).trace = ∑ s, (A s).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, controlled, Matrix.of_apply,
    ite_true]

private theorem quadratic_controlled (A : σ → Matrix ι ι ℂ) (v : σ × ι → ℂ) :
    evalQuadratic (controlled A) v =
      ∑ s, evalQuadratic (A s) (fun i => v (s,i)) := by
  have hv (s : σ) (i : ι) : (controlled A *ᵥ v) (s,i) =
      (A s *ᵥ (fun j => v (s,j))) i := by
    change (∑ x : σ × ι, (if s = x.1 then A s i x.2 else 0) * v x) =
      ∑ j, A s i j * v (s,j)
    rw [Fintype.sum_prod_type]
    simp_rw [show ∀ u : σ, (s = u) = (u = s) from fun u => propext eq_comm, ite_mul, zero_mul]
    exact sum_at_flag s (fun t j => A s i j * v (t,j))
  simp only [evalQuadratic, dotProduct, Fintype.sum_prod_type, hv, Pi.star_apply]

theorem controlled_posSemidef (A : σ → Matrix ι ι ℂ) (hA : ∀ s, (A s).PosSemidef) :
    (controlled A).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨controlled_isHermitian A
    (fun s => (hA s).isHermitian), fun v => ?_⟩
  change 0 ≤ evalQuadratic (controlled A) v
  rw [quadratic_controlled]
  exact Finset.sum_nonneg fun s _ => (hA s).dotProduct_mulVec_nonneg _

private theorem quadratic_smul_vector (A : Matrix ι ι ℂ) (v : ι → ℂ) (q : ℂ) :
    (evalQuadratic A (fun i => q * v i)).re =
      Complex.normSq q * (evalQuadratic A v).re := by
  have hsmul : (fun i => q * v i) = q • v := rfl
  rw [hsmul]
  have hstar : star (q • v) = (star q) • star v := by
    ext i
    simp [Pi.smul_apply, smul_eq_mul]
  unfold evalQuadratic
  rw [hstar, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  simp [Complex.mul_re]

theorem controlled_blockPositive (vectors : Set (ι → ℂ)) (A : σ → Matrix ι ι ℂ)
    (hA : ∀ s, blockPositiveOn vectors (A s)) :
    blockPositiveOn (flagProducts vectors) (controlled A) := by
  rintro _ ⟨q,v,hv,rfl⟩
  change 0 ≤ (evalQuadratic (controlled A) (flagProduct q v)).re
  rw [quadratic_controlled]
  simp only [Complex.re_sum, flagProduct, quadratic_smul_vector]
  exact Finset.sum_nonneg fun s _ => mul_nonneg (Complex.normSq_nonneg _) (hA s v hv)

theorem flagBlock_blockPositive (vectors : Set (ι → ℂ))
    (A : Matrix (σ × ι) (σ × ι) ℂ) (hA : blockPositiveOn (flagProducts vectors) A)
    (s : σ) : blockPositiveOn vectors (flagBlock A s) := by
  intro v hv
  let q : σ → ℂ := fun t => if t = s then 1 else 0
  have h := hA (flagProduct q v) ⟨q,v,hv,rfl⟩
  change 0 ≤ (evalQuadratic A (flagProduct q v)).re at h
  have hq : evalQuadratic A (flagProduct q v) = evalQuadratic (flagBlock A s) v := by
    have hm (x : σ × ι) : (A *ᵥ flagProduct q v) x = ∑ j, A x (s,j) * v j := by
      change (∑ y : σ × ι, A x y * ((if y.1 = s then 1 else 0) * v y.2)) = _
      rw [Fintype.sum_prod_type]
      simp_rw [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
      exact sum_at_flag s (fun t j => A x (t,j) * v j)
    have hstar (t : σ) (i : ι) : star (flagProduct q v (t,i)) =
        if t = s then star (v i) else 0 := by
      by_cases hh : t = s <;> simp [flagProduct, q, hh]
    simp only [evalQuadratic, dotProduct, Fintype.sum_prod_type, Pi.star_apply, hstar, hm,
      ite_mul, zero_mul]
    exact sum_at_flag s (fun t i => star (v i) * ∑ j, A (t,i) (s,j) * v j)
  rwa [hq] at h

omit [DecidableEq σ] in
private theorem exists_nonzero_flagBlock [DecidableEq ι]
    {P : Matrix (σ × ι) (σ × ι) ℂ} (hP : P.PosSemidef) (hne : P ≠ 0) :
    ∃ s, flagBlock P s ≠ 0 := by
  by_contra! h
  apply hne ((hP.trace_eq_zero_iff).mp ?_)
  have he (s : σ) (i : ι) : P (s,i) (s,i) = 0 := by
    have he' := congrArg (fun M : Matrix ι ι ℂ => M i i) (h s)
    exact he'
  simp only [Matrix.trace, Matrix.diag_apply, he, Finset.sum_const_zero]

theorem controlled_optimal [Nonempty σ] [DecidableEq ι]
    {vectors : Set (ι → ℂ)} (A : σ → Matrix ι ι ℂ)
    (hA : ∀ s, optimalOn vectors (A s)) :
    optimalOn (flagProducts vectors) (controlled A) := by
  classical
  refine ⟨controlled_isHermitian A (fun s => (hA s).1),
     controlled_blockPositive vectors A (fun s => (hA s).2.1), ?_, ?_⟩
  · let s : σ := Classical.choice inferInstance
    obtain ⟨ρ,hρ,htrace,hneg⟩ := (hA s).2.2.1
    let B (t : σ) : Matrix ι ι ℂ := if t = s then ρ else 0
    refine ⟨controlled B, controlled_posSemidef B (fun t => ?_), ?_, ?_⟩
    · by_cases e : t = s
      · simpa [B, e] using hρ
      · simpa [B, e] using (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)
    · rw [trace_controlled]
      simp [B, apply_ite Matrix.trace, htrace]
    · rw [controlled_mul, trace_controlled]
      simpa [B, mul_ite, Matrix.mul_zero, apply_ite Matrix.trace] using hneg
  · intro ε P hε hP hne hsub
    obtain ⟨s,hs⟩ := exists_nonzero_flagBlock hP hne
    have hPs : (flagBlock P s).PosSemidef :=
      hP.submatrix (fun i => (s,i))
    have hsub' := flagBlock_blockPositive vectors _ hsub s
    have he : flagBlock (controlled A - (ε : ℂ) • P) s = A s - (ε : ℂ) • flagBlock P s := by
      ext i j
      simp [flagBlock, controlled]
    rw [he] at hsub'
    exact (hA s).2.2.2 ε (flagBlock P s) hε hPs hs hsub'

end FourBFour
