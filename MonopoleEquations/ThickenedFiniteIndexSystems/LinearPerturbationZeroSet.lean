import MonopoleEquations.ThickenedFiniteIndexSystems.EquivariantKernelSection
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearPerturbationZeroCount
open ParametrizedGaugeSystem EquivariantKernelBundle

theorem isInvertible_prod_zero_iff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    (T.prod (0 : E →L[ℝ] RealCoordinateSpace 0)).IsInvertible ↔ T.IsInvertible := by
  let e : F ≃L[ℝ] F × RealCoordinateSpace 0 := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.id ℝ F).prod 0) (ContinuousLinearMap.fst ℝ F (RealCoordinateSpace 0)) (fun x => rfl)
    (fun p => Prod.ext rfl (Subsingleton.elim _ _))
  have : T.prod (0 : E →L[ℝ] RealCoordinateSpace 0) = (e : F →L[ℝ] F × RealCoordinateSpace 0) ∘L T :=
    ContinuousLinearMap.ext fun x => Prod.ext rfl (Subsingleton.elim _ _)
  rw [this, ContinuousLinearMap.isInvertible_equiv_comp]

theorem relativeSign_eq_one_or_neg_one {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (S T : E →L[ℝ] F) : relativeSign S T = 1 ∨ relativeSign S T = -1 := by
  unfold relativeSign compactPerturbationSign; split_ifs <;> simp

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H]
  {𝒢 : ParametrizedGaugeSystem X Y L L' G} {Θ : EquivariantKernelBundle X Y G Λ H} {r : ℕ} {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0}
  {D : Set (ℝ × X × Λ)} {W : ℝ × X × Λ → Set (ℝ × X × Λ)} {K : FibredBundleSection r (Θ.toGaugeSystem 𝒢).orbitZeroSet}
  {cen : K.chartIndexType → ℝ × X × Λ} {ψ : K.chartIndexType → ℝ × RealCoordinateSpace r → X × Λ} {fr : K.chartIndexType → ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ}

theorem linearPerturbationAt_deformationOperator_one (O : Set (ℝ × X)) (τ : ℝ → X → Λ) (a : ℝ) (O' : Set X) (x : X) :
    (𝒢.linearPerturbationAt a (fun x => -Θ.perturbation a x (τ a x)) O').deformationOperator 1 x = (Θ.perturbBySection 𝒢 O τ).deformationOperator a x := by
  simp only [ParametrizedGaugeSystem.deformationOperator, ParametrizedGaugeSystem.linearizedEquation, ParametrizedGaugeSystem.linearPerturbationAt, EquivariantKernelBundle.perturbBySection, ParametrizedGaugeSystem.withFieldEquation, one_smul]

theorem mem_zeroSet_linearPerturbationAt_one_iff (τ : ℝ → X → Λ) (a : ℝ) (O' : Set X) (x : X) :
    ((1 : ℝ), x) ∈ (𝒢.linearPerturbationAt a (fun x => -Θ.perturbation a x (τ a x)) O').zeroSet ↔
      x ∈ O' ∧ 𝒢.fieldEquation a x = Θ.perturbation a x (τ a x) := by
  simp only [ParametrizedGaugeSystem.zeroSet, ParametrizedGaugeSystem.linearPerturbationAt, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, one_smul,
    add_neg_eq_zero]

theorem mem_toGaugeSystem_zeroSet_iff {t : ℝ} {x : X} {ξ : Λ} : (t, x, ξ) ∈ (Θ.toGaugeSystem 𝒢).zeroSet ↔
    (t, x, ξ) ∈ (Θ.toGaugeSystem 𝒢).domain ∧ 𝒢.fieldEquation t x = Θ.perturbation t x ξ ∧ Θ.kernelOperator t x ξ = 0 := by
  simp only [ParametrizedGaugeSystem.zeroSet, EquivariantKernelBundle.toGaugeSystem, EquivariantKernelBundle.fieldEquation, Set.mem_ofPred_eq, Prod.mk_eq_zero, sub_eq_zero]

theorem linearPerturbationAt_isOrientedIndexZero [Fact OperationsPreserveAdmissibility] [Fact KernelSectionCalculus] (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hR : 𝒢.InvariantOrientation 0 R)
    (hA : 𝒢.AdmitsCutoffPerturbation) {O : Set (ℝ × X)} {τ : ℝ → X → Λ} (hτ : Θ.IsEquivariantKernelSection 𝒢 O τ) {a : ℝ} {O' : Set X}
    (ho : IsOpen O') (hinv : ∀ x g, x ∈ O' → 𝒢.action a g x ∈ O') (hOO : ∀ x ∈ O', (a, x) ∈ O) :
    (𝒢.linearPerturbationAt a (fun x => -Θ.perturbation a x (τ a x)) O').IsOrientedIndexZero (fun _ => R a) := by
  have hP := (((Fact.out : KernelSectionCalculus) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ O).1 τ hτ).2.1
  have hΩ : ∀ x ∈ O', (a, x) ∈ 𝒢.domain := fun x hx => hΘ.domain_subset (hτ.subset_domain (hOO x hx))
  have hsm : ContDiffOn ℝ ∞ (fun x => -Θ.perturbation a x (τ a x)) O' :=
    hP.contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx => hOO x hx)
  have hS := ((Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢 h𝒢).2.2.2.2 a _ O' ho hinv hΩ hsm
    (fun x g hx => hP.apply_action_eq a x g (hOO x hx)) (fun x hx => hP.isFiniteRankLimit_fderiv a x (hOO x hx))
  exact ⟨hS.1, hS.2.1 hA, hS.2.2.1 0 R hR⟩

end LinearPerturbationZeroCount
end MonopoleEquations
