import MatrixCentralizer
import Target

namespace OuterRankThree

private def generator (i : Fin 3) : FreeRankThree := FreeGroup.of i

private def inversionMap (i : Fin 3) : FreeRankThree →* FreeRankThree :=
  FreeGroup.lift fun j => if j = i then (generator j)⁻¹ else generator j

private theorem inversionMap_generator (i j : Fin 3) :
    inversionMap i (generator j) = if j = i then (generator j)⁻¹ else generator j := by
  simp [inversionMap, generator]

private theorem inversionMap_involutive (i : Fin 3) : Function.Involutive (inversionMap i) := by
  have composed : (inversionMap i).comp (inversionMap i) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro j
    change inversionMap i (inversionMap i (generator j)) = generator j
    by_cases equal : j = i <;> simp [inversionMap_generator, equal]
  exact DFunLike.congr_fun composed

private def invertGenerator (i : Fin 3) : MulAut FreeRankThree where
  toFun := inversionMap i
  invFun := inversionMap i
  left_inv := inversionMap_involutive i
  right_inv := inversionMap_involutive i
  map_mul' := (inversionMap i).map_mul

private def swapGenerators (i j : Fin 3) : MulAut FreeRankThree :=
  FreeGroup.freeGroupCongr (Equiv.swap i j)

private theorem invertGenerator_apply (i j : Fin 3) :
    invertGenerator i (generator j) = if j = i then (generator j)⁻¹ else generator j :=
  inversionMap_generator i j

private theorem swapGenerators_apply (i j k : Fin 3) :
    swapGenerators i j (generator k) = generator (Equiv.swap i j k) := by
  simp [swapGenerators, generator, FreeGroup.freeGroupCongr]

private theorem inversion_commutes_with_inversion :
    Commute (invertGenerator 0) (invertGenerator 1) := by
  apply MulEquiv.toMonoidHom_injective
  apply FreeGroup.ext_hom
  intro k
  change (invertGenerator 0 * invertGenerator 1) (generator k) =
    (invertGenerator 1 * invertGenerator 0) (generator k)
  fin_cases k <;> simp [MulAut.mul_apply, invertGenerator_apply]

private theorem inversion_commutes_with_swap :
    Commute (invertGenerator 0) (swapGenerators 1 2) := by
  apply MulEquiv.toMonoidHom_injective
  apply FreeGroup.ext_hom
  intro k
  change (invertGenerator 0 * swapGenerators 1 2) (generator k) =
    (swapGenerators 1 2 * invertGenerator 0) (generator k)
  fin_cases k <;> simp [MulAut.mul_apply, invertGenerator_apply, swapGenerators_apply, Equiv.swap_apply_def]

private theorem swap_inversion :
    swapGenerators 0 1 * invertGenerator 0 = invertGenerator 1 * swapGenerators 0 1 := by
  apply MulEquiv.toMonoidHom_injective
  apply FreeGroup.ext_hom
  intro k
  change (swapGenerators 0 1 * invertGenerator 0) (generator k) =
    (invertGenerator 1 * swapGenerators 0 1) (generator k)
  fin_cases k <;> simp [MulAut.mul_apply, invertGenerator_apply, swapGenerators_apply, Equiv.swap_apply_def]

private def exponent (i : Fin 3) : FreeRankThree →* Multiplicative ℤ :=
  FreeGroup.lift fun j => Multiplicative.ofAdd (if j = i then 1 else 0)

private theorem exponent_generator (i j : Fin 3) :
    exponent i (generator j) = Multiplicative.ofAdd (if j = i then 1 else 0) := by
  simp [exponent, generator]

private theorem equal_images_preserve_exponent {H : Type*} [Group H]
    (ρ : MulAut FreeRankThree →* H)
    (kernel : ∀ σ : MulAut FreeRankThree, ρ σ = 1 ↔ ∃ g : FreeRankThree, σ = MulAut.conj g)
    {σ τ : MulAut FreeRankThree} (same : ρ σ = ρ τ) (i : Fin 3) (x : FreeRankThree) :
    exponent i (σ x) = exponent i (τ x) := by
  obtain ⟨g, hg⟩ := (kernel (σ * τ⁻¹)).mp (by simp [same])
  have atWord := DFunLike.congr_fun hg (τ x)
  rw [MulAut.mul_apply, MulAut.inv_apply_self, MulAut.conj_apply] at atWord
  rw [atWord]
  simp [mul_comm, mul_left_comm]

private theorem noncommuting_images {H : Type*} [Group H]
    (ρ : MulAut FreeRankThree →* H)
    (kernel : ∀ σ : MulAut FreeRankThree, ρ σ = 1 ↔ ∃ g : FreeRankThree, σ = MulAut.conj g) :
    ρ (invertGenerator 1 * swapGenerators 1 2) ≠
      ρ (swapGenerators 1 2 * invertGenerator 1) := by
  intro same
  have power := equal_images_preserve_exponent ρ kernel same 2 (generator 1)
  simp [MulAut.mul_apply, invertGenerator_apply, swapGenerators_apply, exponent_generator] at power
  change (1 : ℤ) = -1 at power
  omega

/-- The kernel condition of the frozen statement is impossible in dimension one. -/
theorem no_exact_inner_kernel_dimension_one {K : Type*} [Field K]
    (ρ : MulAut FreeRankThree →* Matrix.GeneralLinearGroup (Fin 1) K) :
    ¬ ∀ σ : MulAut FreeRankThree, ρ σ = 1 ↔ ∃ g : FreeRankThree, σ = MulAut.conj g := by
  intro kernel
  apply noncommuting_images ρ kernel
  rw [map_mul, map_mul]
  apply Units.ext
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, mul_comm]

/-- Over every field, a two-dimensional representation kills more than the inner automorphisms. -/
theorem no_exact_inner_kernel_dimension_two {K : Type*} [Field K]
    (ρ : MulAut FreeRankThree →* Matrix.GeneralLinearGroup (Fin 2) K) :
    ¬ ∀ σ : MulAut FreeRankThree, ρ σ = 1 ↔ ∃ g : FreeRankThree, σ = MulAut.conj g := by
  intro kernel
  have different := noncommuting_images ρ kernel
  have commutator :
      ¬ Commute ((ρ (invertGenerator 1)).val) ((ρ (swapGenerators 1 2)).val) := by
    intro commute
    apply different
    rw [map_mul, map_mul]
    exact Units.ext commute.eq
  have scalar : ∃ a, (ρ (invertGenerator 0)).val = Matrix.scalar (Fin 2) a := by
    by_contra! nonscalar
    have commutes1 := congrArg Units.val (inversion_commutes_with_inversion.map ρ).eq
    have commutes2 := congrArg Units.val (inversion_commutes_with_swap.map ρ).eq
    exact commutator (commute_of_nonscalar_centralizer (fun ⟨a, ha⟩ => nonscalar a ha) commutes1 commutes2)
  obtain ⟨a, scalar⟩ := scalar
  have central : Commute (ρ (swapGenerators 0 1)) (ρ (invertGenerator 0)) := by
    apply Units.ext
    change Commute (ρ (swapGenerators 0 1)).val (ρ (invertGenerator 0)).val
    rw [scalar]
    exact (Matrix.scalar_comm a (Commute.all a) _).symm
  have same : ρ (invertGenerator 0) = ρ (invertGenerator 1) := by
    have swaps := congrArg ρ swap_inversion
    rw [map_mul, map_mul, central.eq] at swaps
    exact mul_right_cancel swaps
  have power := equal_images_preserve_exponent ρ kernel same 0 (generator 0)
  simp [invertGenerator_apply, exponent_generator] at power
  change (-1 : ℤ) = 1 at power
  omega

/-- Any representation satisfying the frozen kernel condition has dimension at least three. -/
theorem exact_inner_kernel_dimension_at_least_three {K : Type*} [Field K] {d : ℕ}
    (positive : 0 < d) (ρ : MulAut FreeRankThree →* Matrix.GeneralLinearGroup (Fin d) K)
    (kernel : ∀ σ : MulAut FreeRankThree, ρ σ = 1 ↔ ∃ g : FreeRankThree, σ = MulAut.conj g) :
    3 ≤ d := by
  by_contra! small
  interval_cases d
  · exact no_exact_inner_kernel_dimension_one ρ kernel
  · exact no_exact_inner_kernel_dimension_two ρ kernel

end OuterRankThree

#print axioms OuterRankThree.no_exact_inner_kernel_dimension_one
#print axioms OuterRankThree.no_exact_inner_kernel_dimension_two
#print axioms OuterRankThree.exact_inner_kernel_dimension_at_least_three
