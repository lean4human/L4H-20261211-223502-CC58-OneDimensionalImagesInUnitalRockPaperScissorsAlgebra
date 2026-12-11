import Mathlib

open scoped BigOperators

private inductive RpsImageMonomial (arity : ℕ) where
  | var (index : Fin arity)
  | mul (left right : RpsImageMonomial arity)

def wishpool_target_prop : Prop :=
  ∀ (F : Type*) [Field F] (omega : F),
    omega ^ 2 + omega + 1 = 0 →
    -- Coordinates in the basis one, paper, rock, scissors.
    let product : (Fin 4 → F) → (Fin 4 → F) → (Fin 4 → F) :=
      fun x y =>
        ![x 0 * y 0,
          x 0 * y 1 + x 1 * y 0 + x 1 * y 1 + x 1 * y 2 + x 2 * y 1,
          x 0 * y 2 + x 2 * y 0 + x 2 * y 2 + x 2 * y 3 + x 3 * y 2,
          x 0 * y 3 + x 3 * y 0 + x 3 * y 3 + x 1 * y 3 + x 3 * y 1]
    let direction : Fin 4 → F := ![0, 1, omega, omega ^ 2]
    ∃ (arity termCount : ℕ) (coeff : Fin termCount → F)
      (monomial : Fin termCount → RpsImageMonomial arity),
      let multiplicity : Fin arity → RpsImageMonomial arity → ℕ :=
        fun index =>
          RpsImageMonomial.rec (motive := fun _ => ℕ)
            (fun leaf => if leaf = index then 1 else 0)
            (fun _ _ left right => left + right)
      let evaluateMonomial : (Fin arity → Fin 4 → F) → RpsImageMonomial arity → Fin 4 → F :=
        fun values =>
          RpsImageMonomial.rec (motive := fun _ => Fin 4 → F)
            values (fun _ _ left right => product left right)
      let evaluate : (Fin arity → Fin 4 → F) → Fin 4 → F :=
        fun values => ∑ i : Fin termCount, coeff i • evaluateMonomial values (monomial i)
      0 < arity ∧
        (∀ (i : Fin termCount) (j : Fin arity), multiplicity j (monomial i) = 1) ∧
        Set.range evaluate = Set.range (fun c : F => c • direction)
