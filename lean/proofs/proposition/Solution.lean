import Mathlib
import Target

private def rpsPhi {F : Type*} [Field F] (x : Fin 4 → F) : Fin 4 → F :=
  ![x 0 + x 1 + x 2 + x 3, -x 1, -x 3, -x 2]

private lemma rpsPhi_add {F : Type*} [Field F] (x y : Fin 4 → F) :
    rpsPhi (x + y) = rpsPhi x + rpsPhi y := by
  ext i
  fin_cases i <;> simp [rpsPhi] <;> ring

private lemma rpsPhi_zero {F : Type*} [Field F] : rpsPhi (0 : Fin 4 → F) = 0 := by
  ext i
  fin_cases i <;> simp [rpsPhi]

private lemma rpsPhi_smul {F : Type*} [Field F] (c : F) (x : Fin 4 → F) :
    rpsPhi (c • x) = c • rpsPhi x := by
  ext i
  fin_cases i <;> simp [rpsPhi, mul_add]

private lemma rpsPhi_sum {F : Type*} [Field F] {ι : Type*} (s : Finset ι) (f : ι → Fin 4 → F) :
    rpsPhi (∑ i ∈ s, f i) = ∑ i ∈ s, rpsPhi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rpsPhi_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, rpsPhi_add, ih]

private lemma rpsPhi_prod {F : Type*} [Field F] (x y : Fin 4 → F) :
    rpsPhi ![x 0 * y 0,
      x 0 * y 1 + x 1 * y 0 + x 1 * y 1 + x 1 * y 2 + x 2 * y 1,
      x 0 * y 2 + x 2 * y 0 + x 2 * y 2 + x 2 * y 3 + x 3 * y 2,
      x 0 * y 3 + x 3 * y 0 + x 3 * y 3 + x 1 * y 3 + x 3 * y 1] =
    ![rpsPhi x 0 * rpsPhi y 0,
      rpsPhi x 0 * rpsPhi y 1 + rpsPhi x 1 * rpsPhi y 0 + rpsPhi x 1 * rpsPhi y 1 +
        rpsPhi x 1 * rpsPhi y 2 + rpsPhi x 2 * rpsPhi y 1,
      rpsPhi x 0 * rpsPhi y 2 + rpsPhi x 2 * rpsPhi y 0 + rpsPhi x 2 * rpsPhi y 2 +
        rpsPhi x 2 * rpsPhi y 3 + rpsPhi x 3 * rpsPhi y 2,
      rpsPhi x 0 * rpsPhi y 3 + rpsPhi x 3 * rpsPhi y 0 + rpsPhi x 3 * rpsPhi y 3 +
        rpsPhi x 1 * rpsPhi y 3 + rpsPhi x 3 * rpsPhi y 1] := by
  ext i
  fin_cases i <;> simp [rpsPhi] <;> ring

private lemma zmod7_omega : (2 : ZMod 7) ^ 2 + (2 : ZMod 7) + 1 = 0 := by decide

private lemma zmod7_ne : -(1 : ZMod 7) * (2 : ZMod 7) ≠ -((2 : ZMod 7) ^ 2) := by decide

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hprop
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let F := ULift (ZMod 7)
  let : Field F := Equiv.ulift.field
  let w : F := ULift.up (2 : ZMod 7)
  have homega : w ^ 2 + w + 1 = 0 := by
    apply Equiv.ulift.injective
    exact zmod7_omega
  obtain ⟨arity, termCount, coeff, monomial, _, _, hrange⟩ := hprop F w homega
  have hmem := (Set.ext_iff.mp hrange (![0, 1, w, w ^ 2] : Fin 4 → F)).mpr ⟨1, one_smul F _⟩
  obtain ⟨vals, hvals⟩ := hmem
  have hphi_mem : rpsPhi (![0, 1, w, w ^ 2] : Fin 4 → F) ∈
      Set.range (fun c : F => c • (![0, 1, w, w ^ 2] : Fin 4 → F)) := by
    apply (Set.ext_iff.mp hrange (rpsPhi (![0, 1, w, w ^ 2] : Fin 4 → F))).mp
    refine ⟨fun j => rpsPhi (vals j), Eq.trans ?_ (congr_arg rpsPhi hvals)⟩
    symm
    dsimp only
    rw [rpsPhi_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [rpsPhi_smul]
    congr 1
    generalize monomial i = m
    induction m
    · rfl
    · rename_i l r ihl ihr
      dsimp only
      rw [rpsPhi_prod, ihl, ihr]
  obtain ⟨c, hc⟩ := hphi_mem
  have h1 := congr_arg ULift.down (congr_fun hc 1)
  have h2 := congr_arg ULift.down (congr_fun hc 2)
  change c.down * 1 = -(1 : ZMod 7) at h1
  change c.down * (2 : ZMod 7) = -((2 : ZMod 7) ^ 2) at h2
  rw [mul_one] at h1
  rw [h1] at h2
  exact zmod7_ne h2
