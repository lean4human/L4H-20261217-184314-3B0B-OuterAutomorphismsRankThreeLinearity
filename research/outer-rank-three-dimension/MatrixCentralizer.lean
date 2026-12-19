import Mathlib

namespace OuterRankThree

private theorem scalar_commutes {K : Type*} [Field K] (s : K)
    (A : Matrix (Fin 2) (Fin 2) K) : Commute (Matrix.scalar (Fin 2) s) A :=
  Matrix.scalar_comm s (Commute.all s) A

private theorem commute_of_left_entry_ne_zero {K : Type*} [Field K]
    {A B C : Matrix (Fin 2) (Fin 2) K} (entry : A 0 1 ≠ 0)
    (hB : Commute A B) (hC : Commute A C) : Commute B C := by
  have representation (X : Matrix (Fin 2) (Fin 2) K) (commutes : Commute A X) :
      ∃ a b : K, X = Matrix.scalar (Fin 2) a + b • A := by
    let b := X 0 1 / A 0 1
    have cancel : b * A 0 1 = X 0 1 := div_mul_cancel₀ _ entry
    have upperLeft := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) commutes.eq
    have upperRight := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) commutes.eq
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at upperLeft upperRight
    have lowerLeft : X 1 0 = b * A 1 0 := by
      apply (mul_left_cancel₀ entry)
      linear_combination upperLeft - A 1 0 * cancel
    have lowerRight : X 1 1 = X 0 0 - b * A 0 0 + b * A 1 1 := by
      apply (mul_left_cancel₀ entry)
      linear_combination upperRight + (A 0 0 - A 1 1) * cancel
    refine ⟨X 0 0 - b * A 0 0, b, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [Matrix.scalar_apply]
    · exact cancel.symm
    · exact lowerLeft
    · exact lowerRight
  obtain ⟨a, b, rfl⟩ := representation B hB
  obtain ⟨c, d, rfl⟩ := representation C hC
  apply (scalar_commutes a _).add_left
  apply (Commute.add_right ((scalar_commutes c _).symm) _)
  exact ((Commute.refl A).smul_left b).smul_right d

/-- Two matrices commuting with a nonscalar two-by-two matrix commute with each other. -/
theorem commute_of_nonscalar_centralizer {K : Type*} [Field K]
    {A B C : Matrix (Fin 2) (Fin 2) K}
    (hA : ¬ ∃ s, A = Matrix.scalar (Fin 2) s)
    (hB : Commute A B) (hC : Commute A C) : Commute B C := by
  by_cases upper : A 0 1 = 0
  · by_cases lower : A 1 0 = 0
    · have distinct : A 0 0 ≠ A 1 1 := by
        intro eq
        apply hA
        refine ⟨A 0 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, upper, lower, eq]
      have diagonalize (X : Matrix (Fin 2) (Fin 2) K) (hx : Commute A X) :
          ∃ diag : Fin 2 → K, X = Matrix.diagonal diag := by
        refine ⟨fun i => X i i, ?_⟩
        have upperX := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) hx.eq
        have lowerX := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 0) hx.eq
        simp only [Matrix.mul_apply, Fin.sum_univ_two, upper, lower, zero_mul, mul_zero,
          zero_add, add_zero] at upperX lowerX
        have offUpper : X 0 1 = 0 := by
          by_contra hn
          exact distinct (mul_right_cancel₀ hn (by simpa [mul_comm] using upperX))
        have offLower : X 1 0 = 0 := by
          by_contra hn
          exact distinct (mul_right_cancel₀ hn (by simpa [mul_comm] using lowerX.symm))
        ext i j
        fin_cases i <;> fin_cases j <;> simp [offUpper, offLower]
      obtain ⟨diagB, rfl⟩ := diagonalize B hB
      obtain ⟨diagC, rfl⟩ := diagonalize C hC
      change _ * _ = _ * _
      simp only [Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (funext fun i => mul_comm (diagB i) (diagC i))
    · have hBT : Commute A.transpose B.transpose := by
        change _ * _ = _ * _
        simpa only [Matrix.transpose_mul] using (congrArg Matrix.transpose hB.eq).symm
      have hCT : Commute A.transpose C.transpose := by
        change _ * _ = _ * _
        simpa only [Matrix.transpose_mul] using (congrArg Matrix.transpose hC.eq).symm
      have hT := commute_of_left_entry_ne_zero (A := A.transpose) lower hBT hCT
      change _ * _ = _ * _
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
        (congrArg Matrix.transpose hT.eq).symm
  · exact commute_of_left_entry_ne_zero upper hB hC

end OuterRankThree
