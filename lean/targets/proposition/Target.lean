import Mathlib

open Matrix
open scoped BigOperators ComplexOrder

def wishpool_target_prop : Prop :=
  ∃ (parties : ℕ) (dim : Fin parties → ℕ),
    2 ≤ parties ∧ (∀ i, 0 < dim i) ∧
    let Basis := (i : Fin parties) → Fin (dim i)
    let Operator := Matrix Basis Basis ℂ
    letI : DecidableEq Basis := Classical.decEq Basis
    let blockPositive (W : Operator) : Prop :=
      ∀ x : (i : Fin parties) → Fin (dim i) → ℂ,
        let v : Basis → ℂ := fun a => ∏ i : Fin parties, x i (a i)
        0 ≤ (star v ⬝ᵥ (W *ᵥ v)).re
    let optimalWitness (W : Operator) : Prop :=
      W.IsHermitian ∧ blockPositive W ∧
        (∃ ρ : Operator, ρ.PosSemidef ∧ ρ.trace = 1 ∧ (W * ρ).trace.re < 0) ∧
        ∀ (ε : ℝ) (P : Operator),
          0 < ε → P.PosSemidef → P ≠ 0 → ¬ blockPositive (W - (ε : ℂ) • P)
    ∃ (W M : Operator) (μ : ℝ),
      optimalWitness W ∧ optimalWitness M ∧ 0 ≤ μ ∧ W + M = (μ : ℂ) • (1 : Operator) ∧
        ¬ (∃ U : (i : Fin parties) → Matrix (Fin (dim i)) (Fin (dim i)) ℂ,
          (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
            let tensorUnitary : Operator := fun a b => ∏ i : Fin parties, U i (a i) (b i)
            M = tensorUnitary * W * tensorUnitaryᴴ)
