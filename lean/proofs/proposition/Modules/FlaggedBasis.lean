import ControlledTensor

open Matrix Set
open scoped ComplexOrder

namespace FourBFour

def flaggedDim (n : ℕ) : Fin 4 → ℕ := Fin.cases n (fun _ => 2)

abbrev FlaggedBasis (n : ℕ) := (i : Fin 4) → Fin (flaggedDim n i)

/-- The frozen dependent basis, written as a control index and three qubit indices. -/
def flaggedBasisEquiv (n : ℕ) : FlaggedBasis n ≃ Fin n × BaseIndex where
  toFun a := (a 0, a 1, a 2, a 3)
  invFun p := Fin.cases p.1
    (Fin.cases p.2.1 (Fin.cases p.2.2.1 (fun _ => p.2.2.2)))
  left_inv a := by
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl

def flaggedReindex {n : ℕ} (A : Matrix (Fin n × BaseIndex) (Fin n × BaseIndex) ℂ) :
    Matrix (FlaggedBasis n) (FlaggedBasis n) ℂ :=
  A.submatrix (flaggedBasisEquiv n) (flaggedBasisEquiv n)

theorem flaggedReindex_mul {n : ℕ}
    (A B : Matrix (Fin n × BaseIndex) (Fin n × BaseIndex) ℂ) :
    flaggedReindex (A * B) = flaggedReindex A * flaggedReindex B :=
  (Matrix.submatrix_mul_equiv A B _ (flaggedBasisEquiv n) _).symm

theorem flaggedReindex_adjoint {n : ℕ}
    (A : Matrix (Fin n × BaseIndex) (Fin n × BaseIndex) ℂ) :
    flaggedReindex Aᴴ = (flaggedReindex A)ᴴ :=
  (Matrix.conjTranspose_submatrix A _ _).symm

private theorem quadratic_submatrix {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix β β ℂ) (v : α → ℂ) :
    quadratic (A.submatrix e e) v = quadratic A (v ∘ e.symm) := by
  unfold quadratic
  rw [Matrix.submatrix_mulVec_equiv]
  change (∑ i, star (v i) * (A *ᵥ (v ∘ e.symm)) (e i)) = _
  let g (j : β) := star ((v ∘ e.symm) j) * (A *ᵥ (v ∘ e.symm)) j
  have hh : (fun i : α => star (v i) * (A *ᵥ (v ∘ e.symm)) (e i)) = g ∘ e := by
    funext i
    simp [g]
  rw [hh]
  exact e.sum_comp g

private theorem trace_submatrix {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix β β ℂ) :
    (A.submatrix e e).trace = A.trace :=
  e.sum_comp (fun i => A i i)

private theorem submatrix_inverse {α β : Type*} (e : α ≃ β) (A : Matrix β β ℂ) :
    (A.submatrix e e).submatrix e.symm e.symm = A := by
  ext i j
  simp

theorem optimalOn_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {vectors : Set (β → ℂ)} {A : Matrix β β ℂ}
    (hA : optimalOn vectors A) :
    optimalOn ((fun v : β → ℂ => v ∘ e) '' vectors) (A.submatrix e e) := by
  refine ⟨hA.1.submatrix _, ?_, ?_, ?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    change 0 ≤ (quadratic (A.submatrix e e) (v ∘ e)).re
    rw [quadratic_submatrix]
    have he : (v ∘ e) ∘ e.symm = v := by ext i; simp
    rw [he]
    exact hA.2.1 _ hv
  · obtain ⟨ρ,hρ,htr,hn⟩ := hA.2.2.1
    refine ⟨ρ.submatrix e e, hρ.submatrix e, (trace_submatrix e ρ).trans htr, ?_⟩
    rwa [Matrix.submatrix_mul_equiv _ _ _ e _, trace_submatrix]
  · intro ε P hε hP hne hb
    let P' := P.submatrix e.symm e.symm
    have hP' : P'.PosSemidef := hP.submatrix e.symm
    have hne' : P' ≠ 0 := by
      intro hp
      apply hne
      have he := submatrix_inverse e.symm P
      change P'.submatrix e e = P at he
      rw [hp, Matrix.submatrix_zero] at he
      exact he.symm
    apply hA.2.2.2 ε P' hε hP' hne'
    intro v hv
    have he : v ∘ e ∈ (fun u : β → ℂ => u ∘ e) '' vectors := ⟨v,hv,rfl⟩
    have h := hb _ he
    change 0 ≤ (quadratic (A.submatrix e e - (ε : ℂ) • P) (v ∘ e)).re at h
    have hP'' : P'.submatrix e e = P := submatrix_inverse e.symm P
    have hsub : A.submatrix e e - (ε : ℂ) • P =
        (A - (ε : ℂ) • P').submatrix e e := by
      ext i j
      have he' : P' (e i) (e j) = P i j :=
        congrArg (fun B : Matrix α α ℂ => B i j) hP''
      simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, he']
    rw [hsub, quadratic_submatrix] at h
    have hv' : (v ∘ e) ∘ e.symm = v := by ext i; simp
    rw [hv'] at h
    exact h

def flaggedProductVectors (n : ℕ) : Set (FlaggedBasis n → ℂ) :=
  {v | ∃ x : (i : Fin 4) → Fin (flaggedDim n i) → ℂ,
    v = fun a => ∏ i : Fin 4, x i (a i)}

theorem flaggedProductVectors_eq (n : ℕ) :
    flaggedProductVectors n =
      (fun v : Fin n × BaseIndex → ℂ => v ∘ flaggedBasisEquiv n) ''
        flagProducts baseProducts := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨flagProduct (x 0) (prod3 (x 1) (x 2) (x 3)),
      ⟨x 0, _, ⟨x 1,x 2,x 3,rfl⟩,rfl⟩, ?_⟩
    funext a
    rw [Fin.prod_univ_four]
    change x 0 (a 0) * (x 1 (a 1) * x 2 (a 2) * x 3 (a 3)) = _
    ring
  · rintro ⟨_,⟨q,_,⟨a,b,c,rfl⟩,rfl⟩,rfl⟩
    let x : (i : Fin 4) → Fin (flaggedDim n i) → ℂ :=
      Fin.cases q (Fin.cases a (Fin.cases b (fun _ => c)))
    refine ⟨x, ?_⟩
    funext i
    rw [Fin.prod_univ_four]
    change q (i 0) * (a (i 1) * b (i 2) * c (i 3)) =
      q (i 0) * a (i 1) * b (i 2) * c (i 3)
    ring

theorem flaggedReindex_controlled_optimal {n : ℕ} [Nonempty (Fin n)]
    (A : Fin n → BaseMatrix) (hA : ∀ s, optimalOn baseProducts (A s)) :
    optimalOn (flaggedProductVectors n) (flaggedReindex (controlled A)) := by
  rw [flaggedProductVectors_eq]
  exact optimalOn_reindex (flaggedBasisEquiv n) (controlled_optimal A hA)

/-- A tensor product in the frozen dependent-index representation agrees
with the ordinary product of the control matrix and three-qubit tensor. -/
theorem flaggedTensor_entries {n : ℕ}
    (U : (i : Fin 4) → Matrix (Fin (flaggedDim n i)) (Fin (flaggedDim n i)) ℂ) :
    (fun a b : FlaggedBasis n => ∏ i : Fin 4, U i (a i) (b i)) =
      flaggedReindex (fun s t => U 0 s.1 t.1 *
        kron3 (U 1) (U 2) (U 3) s.2 t.2) := by
  ext a b
  rw [Fin.prod_univ_four]
  change U 0 (a 0) (b 0) * U 1 (a 1) (b 1) * U 2 (a 2) (b 2) * U 3 (a 3) (b 3) =
    U 0 (a 0) (b 0) * (U 1 (a 1) (b 1) * U 2 (a 2) (b 2) * U 3 (a 3) (b 3))
  ring

end FourBFour
