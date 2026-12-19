import Target
import MirrorInequivalence

open Matrix FourBFour
open scoped ComplexOrder

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨4, flaggedDim 6, by decide, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  let Lo := flaggedReindex (controlled (fun a => 1 - flagObs (flagType a)))
  let Hi := flaggedReindex (controlled (fun a => 1 + flagObs (flagType a)))
  refine ⟨Lo, Hi, 2, ?_, ?_, by norm_num, ?_, ?_⟩
  · have h := flagged_pair_optimal.1
    refine ⟨h.1, ?_, h.2.2.1, ?_⟩
    · exact fun x => h.2.1 _ ⟨x, rfl⟩
    · intro ε P hε hP hn hb
      refine h.2.2.2 ε P hε hP hn ?_
      rintro _ ⟨x, rfl⟩
      exact hb x
  · have h := flagged_pair_optimal.2
    refine ⟨h.1, ?_, h.2.2.1, ?_⟩
    · exact fun x => h.2.1 _ ⟨x, rfl⟩
    · intro ε P hε hP hn hb
      refine h.2.2.2 ε P hε hP hn ?_
      rintro _ ⟨x, rfl⟩
      exact hb x
  · ext a b
    have h := congrArg (fun A : Matrix (FlaggedBasis 6) (FlaggedBasis 6) ℂ => A a b)
      flagged_pair_sum
    by_cases hab : a = b <;> simpa [Lo, Hi, Matrix.one_apply, hab] using h
  · rintro ⟨U, hU, he⟩
    exact flagged_mirrors_inequivalent U hU he
