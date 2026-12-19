import Mathlib

open Matrix
open scoped Kronecker

namespace FourBFour

def flagType : Fin 6 → Fin 3 := ![0, 1, 1, 2, 2, 2]

private def flagPick : Fin 3 → Fin 6 := ![0, 1, 3]

private theorem flag_pick (i : Fin 3) : flagType (flagPick i) = i := by
  fin_cases i <;> decide

private def flagProj (i : Fin 3) : Matrix (Fin 6) (Fin 6) ℂ :=
  diagonal (fun a => if flagType a = i then 1 else 0)

private theorem flag_proj_trace (i : Fin 3) :
    (flagProj i).trace = (i.val + 1 : ℕ) := by
  simp only [flagProj, trace_diagonal, Fin.sum_univ_succ]
  fin_cases i <;> norm_num [flagType]

private theorem col_nonzero {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : Uᴴ * U = 1) (a : Fin 6) : ∃ b, U b a ≠ 0 := by
  by_contra! h
  have hd := congrArg (fun A : Matrix (Fin 6) (Fin 6) ℂ => A a a) hU
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at hd

private theorem cancel_right_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V X Y : Matrix ι ι ℂ} (hV : V * Vᴴ = 1) (h : X * V = Y * V) :
    X = Y := by
  have h' := congrArg (fun A => A * Vᴴ) h
  simpa only [Matrix.mul_assoc, hV, Matrix.mul_one] using h'

private theorem cancel_left_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V X Y : Matrix ι ι ℂ} (hV : Vᴴ * V = 1) (h : V * X = V * Y) :
    X = Y := by
  have h' := congrArg (fun A => Vᴴ * A) h
  simpa only [← Matrix.mul_assoc, hV, Matrix.one_mul] using h'

/-- The three block dimensions force any flag transport to preserve the block labels. -/
theorem same_label_anticommute {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Fin 3 → Matrix ι ι ℂ) (hO : Function.Injective O)
    (U : Matrix (Fin 6) (Fin 6) ℂ) (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1)
    (V : Matrix ι ι ℂ) (hVL : Vᴴ * V = 1) (hVR : V * Vᴴ = 1)
    (h : ∀ b a, U b a ≠ 0 → O (flagType b) * V = -(V * O (flagType a))) :
    ∀ i, O i * V = -(V * O i) := by
  choose a ha using fun i => col_nonzero hUL (flagPick i)
  let g : Fin 3 → Fin 3 := fun i => flagType (a i)
  have hg (i : Fin 3) : O (g i) * V = -(V * O i) := by
    simpa only [g, flag_pick] using h (a i) (flagPick i) (ha i)
  have hgi : Function.Injective g := by
    intro i j hij
    apply hO
    apply cancel_left_unitary hVL
    apply neg_injective
    rw [← hg i, ← hg j, hij]
  have hentry (b a : Fin 6) (hn : U b a ≠ 0) : flagType b = g (flagType a) := by
    apply hO
    apply cancel_right_unitary hVR
    rw [h b a hn, hg]
  have hproj (i : Fin 3) : flagProj (g i) * U = U * flagProj i := by
    ext b a
    rw [flagProj, flagProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hn : U b a = 0
    · simp only [hn, mul_zero, zero_mul]
    rw [hentry b a hn]
    simp only [hgi.eq_iff]
    split <;> simp
  have htrace (i : Fin 3) : (flagProj (g i)).trace = (flagProj i).trace := by
    have hconj := congrArg (fun A => A * Uᴴ) (hproj i)
    rw [Matrix.mul_assoc (flagProj (g i)), hUR, Matrix.mul_one] at hconj
    rw [hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUL, Matrix.one_mul]
  have hgid (i : Fin 3) : g i = i := by
    apply Fin.ext
    have ht := htrace i
    rw [flag_proj_trace, flag_proj_trace] at ht
    exact Nat.add_right_cancel (by exact_mod_cast ht)
  intro i
  simpa only [hgid i] using hg i

/-- Three operators that change sign under one conjugation have zero ordered triple trace. -/
theorem triple_trace_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C V : Matrix ι ι ℂ) (hVL : Vᴴ * V = 1) (hVR : V * Vᴴ = 1)
    (hA : A * V = -(V * A)) (hB : B * V = -(V * B)) (hC : C * V = -(V * C)) :
    (A * B * C).trace = 0 := by
  have hm : (A * B * C) * V = -(V * (A * B * C)) := by
    rw [Matrix.mul_assoc _ C V, hC, Matrix.mul_neg,
      Matrix.mul_assoc A B (V * C), ← Matrix.mul_assoc B V C, hB,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc A (V * B) C,
      ← Matrix.mul_assoc A V B, hA, Matrix.neg_mul, Matrix.neg_mul]
    simp only [Matrix.mul_assoc]
  have ht := congrArg (fun M : Matrix ι ι ℂ => (M * Vᴴ).trace) hm
  rw [Matrix.mul_assoc (A * B * C), hVR, Matrix.mul_one, Matrix.neg_mul,
    Matrix.trace_neg, Matrix.trace_mul_comm (V * _), ← Matrix.mul_assoc Vᴴ V,
    hVL, Matrix.one_mul] at ht
  exact self_eq_neg.mp ht

end FourBFour
