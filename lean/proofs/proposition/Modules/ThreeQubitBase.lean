import Mathlib

open Matrix
open scoped BigOperators

namespace FourBFour

abbrev Qubit := Fin 2 → ℂ
abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev BaseIndex := Fin 2 × Fin 2 × Fin 2
abbrev BaseMatrix := Matrix BaseIndex BaseIndex ℂ

def pauliX : QubitMatrix := !![0, 1; 1, 0]
def pauliY : QubitMatrix := !![0, -Complex.I; Complex.I, 0]
def pauliZ : QubitMatrix := !![1, 0; 0, -1]

def kron3 (A B C : QubitMatrix) : BaseMatrix :=
  fun i j => A i.1 j.1 * B i.2.1 j.2.1 * C i.2.2 j.2.2

def prod3 (a b c : Qubit) : BaseIndex → ℂ :=
  fun i => a i.1 * b i.2.1 * c i.2.2

def quadratic {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) : ℂ :=
  star v ⬝ᵥ (A *ᵥ v)

def G : BaseMatrix := kron3 pauliZ pauliZ pauliZ
def C : BaseMatrix :=
  kron3 pauliX pauliX pauliX + kron3 pauliX pauliY pauliY +
    kron3 pauliY pauliX pauliY - kron3 pauliY pauliY pauliX

def O : BaseMatrix := G + C
def W : BaseMatrix := 1 - O
def M : BaseMatrix := 1 + O

private theorem pauliX_isHermitian : pauliX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]

private theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.conjTranspose_apply]

private theorem pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

theorem kron3_isHermitian {A B C : QubitMatrix}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    (kron3 A B C).IsHermitian := by
  ext i j
  have ha := congrArg (fun M : QubitMatrix => M i.1 j.1) hA.eq
  have hb := congrArg (fun M : QubitMatrix => M i.2.1 j.2.1) hB.eq
  have hc := congrArg (fun M : QubitMatrix => M i.2.2 j.2.2) hC.eq
  simp only [Matrix.conjTranspose_apply] at ha hb hc
  simp only [Matrix.conjTranspose_apply, kron3, star_mul', ha, hb, hc]

theorem G_isHermitian : G.IsHermitian :=
  kron3_isHermitian pauliZ_isHermitian pauliZ_isHermitian pauliZ_isHermitian

theorem C_isHermitian : C.IsHermitian := by
  unfold C
  apply Matrix.IsHermitian.sub
  · apply Matrix.IsHermitian.add
    · exact (kron3_isHermitian pauliX_isHermitian pauliX_isHermitian pauliX_isHermitian).add
        (kron3_isHermitian pauliX_isHermitian pauliY_isHermitian pauliY_isHermitian)
    · exact kron3_isHermitian pauliY_isHermitian pauliX_isHermitian pauliY_isHermitian
  · exact kron3_isHermitian pauliY_isHermitian pauliY_isHermitian pauliX_isHermitian

theorem O_isHermitian : O.IsHermitian := G_isHermitian.add C_isHermitian
theorem W_isHermitian : W.IsHermitian := Matrix.isHermitian_one.sub O_isHermitian

theorem quadratic_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : ι → ℂ) :
    quadratic (A + B) v = quadratic A v + quadratic B v := by
  simp [quadratic, Matrix.add_mulVec, dotProduct_add]

theorem quadratic_sub {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : ι → ℂ) :
    quadratic (A - B) v = quadratic A v - quadratic B v := by
  simp [quadratic, Matrix.sub_mulVec, dotProduct_sub]

private theorem sum_prod_components (f g h : Fin 2 → ℂ) :
    (∑ i : BaseIndex, f i.1 * g i.2.1 * h i.2.2) =
      (∑ i, f i) * (∑ j, g j) * (∑ k, h k) := by
  simp only [Fintype.sum_prod_type]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

theorem kron3_mulVec_prod3 (A B C : QubitMatrix) (a b c : Qubit) :
    kron3 A B C *ᵥ prod3 a b c = prod3 (A *ᵥ a) (B *ᵥ b) (C *ᵥ c) := by
  funext i
  change (∑ j : BaseIndex,
    (A i.1 j.1 * B i.2.1 j.2.1 * C i.2.2 j.2.2) * (a j.1 * b j.2.1 * c j.2.2)) =
    (∑ j, A i.1 j * a j) * (∑ j, B i.2.1 j * b j) * (∑ j, C i.2.2 j * c j)
  rw [← sum_prod_components (fun j => A i.1 j * a j) (fun j => B i.2.1 j * b j)
    (fun j => C i.2.2 j * c j)]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem quadratic_kron3_prod3 (A B C : QubitMatrix) (a b c : Qubit) :
    quadratic (kron3 A B C) (prod3 a b c) =
      quadratic A a * quadratic B b * quadratic C c := by
  unfold quadratic
  rw [kron3_mulVec_prod3]
  change (∑ i : BaseIndex, star (prod3 a b c i) *
    prod3 (A *ᵥ a) (B *ᵥ b) (C *ᵥ c) i) =
    (∑ i, star (a i) * (A *ᵥ a) i) * (∑ j, star (b j) * (B *ᵥ b) j) *
      (∑ k, star (c k) * (C *ᵥ c) k)
  rw [← sum_prod_components (fun i => star (a i) * (A *ᵥ a) i)
    (fun j => star (b j) * (B *ᵥ b) j) (fun k => star (c k) * (C *ᵥ c) k)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [prod3, star_mul']
  ring

theorem kron3_one : kron3 1 1 1 = (1 : BaseMatrix) := by
  ext ⟨i, j, k⟩ ⟨p, q, r⟩
  by_cases hi : i = p <;> by_cases hj : j = q <;> by_cases hk : k = r <;>
    simp [kron3, Matrix.one_apply, hi, hj, hk]

def qubitNormSq (a : Qubit) : ℝ := Complex.normSq (a 0) + Complex.normSq (a 1)
def blochX (a : Qubit) : ℝ := 2 * ((a 0).re * (a 1).re + (a 0).im * (a 1).im)
def blochY (a : Qubit) : ℝ := 2 * ((a 0).re * (a 1).im - (a 0).im * (a 1).re)
def blochZ (a : Qubit) : ℝ := Complex.normSq (a 0) - Complex.normSq (a 1)

theorem qubitNormSq_nonneg (a : Qubit) : 0 ≤ qubitNormSq a :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem bloch_length_sq (a : Qubit) :
    blochX a ^ 2 + blochY a ^ 2 + blochZ a ^ 2 = qubitNormSq a ^ 2 := by
  simp only [blochX, blochY, blochZ, qubitNormSq, Complex.normSq_apply]
  ring

theorem quadratic_pauliX (a : Qubit) : quadratic pauliX a = (blochX a : ℂ) := by
  apply Complex.ext <;>
    simp [quadratic, pauliX, blochX, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem quadratic_pauliY (a : Qubit) : quadratic pauliY a = (blochY a : ℂ) := by
  apply Complex.ext <;>
    simp [quadratic, pauliY, blochY, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem quadratic_pauliZ (a : Qubit) : quadratic pauliZ a = (blochZ a : ℂ) := by
  apply Complex.ext <;>
    simp [quadratic, pauliZ, blochZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

theorem quadratic_qubit_one (a : Qubit) :
    quadratic (1 : QubitMatrix) a = (qubitNormSq a : ℂ) := by
  apply Complex.ext <;>
    simp [quadratic, qubitNormSq, dotProduct, Fin.sum_univ_two,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem quadratic_one_prod3 (a b c : Qubit) :
    quadratic (1 : BaseMatrix) (prod3 a b c) =
      ((qubitNormSq a * qubitNormSq b * qubitNormSq c : ℝ) : ℂ) := by
  rw [← kron3_one, quadratic_kron3_prod3]
  simp [quadratic_qubit_one]

/-- Evaluation on arbitrary product vectors, with the Bloch coordinates of the third
qubit appearing as a symmetric matrix on the first two Bloch vectors. -/
theorem quadratic_O_prod3 (a b c : Qubit) :
    quadratic O (prod3 a b c) =
      ((blochX a * (blochX c * blochX b + blochY c * blochY b) +
        blochY a * (blochY c * blochX b - blochX c * blochY b) +
        blochZ a * (blochZ c * blochZ b) : ℝ) : ℂ) := by
  simp only [O, G, C, quadratic_add, quadratic_sub, quadratic_kron3_prod3,
    quadratic_pauliX, quadratic_pauliY, quadratic_pauliZ,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

private theorem sq_inner_three_le (a b c d e f : ℝ) :
    (a * d + b * e + c * f) ^ 2 ≤
      (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + e ^ 2 + f ^ 2) := by
  nlinarith [sq_nonneg (a * e - b * d), sq_nonneg (a * f - c * d), sq_nonneg (b * f - c * e)]

private theorem sq_cross_block_le (x y z u v w t : ℝ) (ht : x ^ 2 + y ^ 2 + z ^ 2 = t ^ 2) :
    (x * u + y * v) ^ 2 + (y * u - x * v) ^ 2 + (z * w) ^ 2 ≤
      t ^ 2 * (u ^ 2 + v ^ 2 + w ^ 2) := by
  have hxy : x ^ 2 + y ^ 2 ≤ t ^ 2 := by linarith [sq_nonneg z]
  have hz : z ^ 2 ≤ t ^ 2 := by linarith [sq_nonneg x, sq_nonneg y]
  calc
    _ = (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) + z ^ 2 * w ^ 2 := by ring
    _ ≤ t ^ 2 * (u ^ 2 + v ^ 2) + t ^ 2 * w ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right hxy (by positivity))
        (mul_le_mul_of_nonneg_right hz (sq_nonneg _))
    _ = _ := by ring

theorem abs_quadratic_O_prod3_le (a b c : Qubit) :
    |(quadratic O (prod3 a b c)).re| ≤ qubitNormSq a * qubitNormSq b * qubitNormSq c := by
  rw [quadratic_O_prod3, Complex.ofReal_re]
  apply abs_le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (qubitNormSq_nonneg a)
    (qubitNormSq_nonneg b)) (qubitNormSq_nonneg c))
  have h₁ := sq_inner_three_le (blochX a) (blochY a) (blochZ a)
    (blochX c * blochX b + blochY c * blochY b)
    (blochY c * blochX b - blochX c * blochY b) (blochZ c * blochZ b)
  have h₂ := sq_cross_block_le (blochX c) (blochY c) (blochZ c)
    (blochX b) (blochY b) (blochZ b) (qubitNormSq c) (bloch_length_sq c)
  rw [bloch_length_sq a] at h₁
  rw [bloch_length_sq b] at h₂
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (sq_nonneg (qubitNormSq a))).trans_eq (by ring))

theorem W_prod_nonneg (a b c : Qubit) : 0 ≤ (quadratic W (prod3 a b c)).re := by
  rw [W, quadratic_sub, Complex.sub_re, quadratic_one_prod3, Complex.ofReal_re]
  exact sub_nonneg.mpr (abs_le.mp (abs_quadratic_O_prod3_le a b c)).2

end FourBFour
