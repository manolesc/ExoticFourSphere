import MonopoleEquations.ThickenedFiniteIndexSystems.ProdShuffleReferenceOperator
open scoped Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace CompactPerturbationInvertibility
open ContinuousLinearMap

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  (Θ : EquivariantKernelBundle X Y G Λ H) (𝒢 : ParametrizedGaugeSystem X Y L L' G)

lemma hasFDerivAt_uncurry_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : X → Λ →L[ℝ] F)
    (x : X) (ξ : Λ) (hA : DifferentiableAt ℝ A x) :
    HasFDerivAt (fun z : X × Λ => A z.1 z.2)
      (fderiv ℝ (fun y => A y ξ) x ∘L fst ℝ X Λ + A x ∘L snd ℝ X Λ) (x, ξ) := by
  have hc : HasFDerivAt (fun z : X × Λ => A z.1) (fderiv ℝ A x ∘L fst ℝ X Λ) (x, ξ) :=
    hA.hasFDerivAt.comp (x, ξ) (hasFDerivAt_fst)
  have h := hc.clm_apply (hasFDerivAt_snd (p := (x, ξ)))
  have h1 : HasFDerivAt (fun y => A y ξ) ((A x).comp 0 + (fderiv ℝ A x).flip ξ) x :=
    hA.hasFDerivAt.clm_apply (hasFDerivAt_const ξ x)
  rw [h1.fderiv]
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun p => ?_
  simp [add_comm]

lemma hasFDerivAt_fieldEquation {ξ : Λ} {t : ℝ} {x : X} (hF : DifferentiableAt ℝ (𝒢.fieldEquation t) x)
    (hev : DifferentiableAt ℝ (fun y => Θ.perturbation t y) x) (hP : DifferentiableAt ℝ (fun y => Θ.kernelOperator t y) x) :
    HasFDerivAt (Θ.fieldEquation 𝒢 t)
      ((𝒢.linearizedEquation t x ∘L fst ℝ X Λ - (fderiv ℝ (fun y => Θ.perturbation t y ξ) x ∘L fst ℝ X Λ +
          Θ.perturbation t x ∘L snd ℝ X Λ)).prod
        (fderiv ℝ (fun y => Θ.kernelOperator t y ξ) x ∘L fst ℝ X Λ + Θ.kernelOperator t x ∘L snd ℝ X Λ)) (x, ξ) := by
  have h1 : HasFDerivAt (fun z : X × Λ => 𝒢.fieldEquation t z.1) (𝒢.linearizedEquation t x ∘L fst ℝ X Λ) (x, ξ) :=
    hF.hasFDerivAt.comp (x, ξ) (hasFDerivAt_fst)
  exact (h1.sub (hasFDerivAt_uncurry_apply (fun y => Θ.perturbation t y) x ξ hev)).prodMk
    (hasFDerivAt_uncurry_apply (fun y => Θ.kernelOperator t y) x ξ hP)

lemma isFiniteRankLimit_deformationOperator_sub_referenceOperator [Fact ApproximableIsClosedIdeal] {r : ℕ} (R : X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (t : ℝ) (x : X)
    (φ : RealCoordinateSpace r →L[ℝ] Λ) (ξ : Λ) (hF : DifferentiableAt ℝ (𝒢.fieldEquation t) x)
    (hev : DifferentiableAt ℝ (fun y => Θ.perturbation t y) x) (hP : DifferentiableAt ℝ (fun y => Θ.kernelOperator t y) x)
    (hC : IsFiniteRankLimit ((𝒢.deformationOperator t x).prod 0 - R)) (hc1 : IsFiniteRankLimit (Θ.perturbation t x))
    (hc2 : IsFiniteRankLimit (fderiv ℝ (fun y => Θ.perturbation t y ξ) x)) (hc3 : IsFiniteRankLimit (fderiv ℝ (fun y => Θ.kernelOperator t y ξ) x)) :
    IsFiniteRankLimit (((Θ.toGaugeSystem 𝒢).deformationOperator t (x, ξ)).prod (0 : (X × Λ) →L[ℝ] RealCoordinateSpace r) - Θ.referenceOperator R t x φ) := by
  have hD : (Θ.toGaugeSystem 𝒢).linearizedEquation t (x, ξ) =
      (𝒢.linearizedEquation t x ∘L fst ℝ X Λ - (fderiv ℝ (fun y => Θ.perturbation t y ξ) x ∘L fst ℝ X Λ +
          Θ.perturbation t x ∘L snd ℝ X Λ)).prod
        (fderiv ℝ (fun y => Θ.kernelOperator t y ξ) x ∘L fst ℝ X Λ + Θ.kernelOperator t x ∘L snd ℝ X Λ) :=
    (hasFDerivAt_fieldEquation Θ 𝒢 hF hev hP).fderiv
  set K : (X × Λ) →L[ℝ] ((Y × H) × L') × RealCoordinateSpace r :=
    (((-(fderiv ℝ (fun y => Θ.perturbation t y ξ) x ∘L fst ℝ X Λ + Θ.perturbation t x ∘L snd ℝ X Λ)).prod
      (fderiv ℝ (fun y => Θ.kernelOperator t y ξ) x ∘L fst ℝ X Λ)).prod 0).prod (-(Θ.frameCoordinates t φ ∘L snd ℝ X Λ))
  have hK : IsFiniteRankLimit K :=
    isFiniteRankLimit_prod (isFiniteRankLimit_prod (isFiniteRankLimit_prod (isFiniteRankLimit_neg (isFiniteRankLimit_add (isFiniteRankLimit_comp_right _ hc2) (isFiniteRankLimit_comp_right _ hc1)))
      (isFiniteRankLimit_comp_right _ hc3)) isFiniteRankLimit_zero) (isFiniteRankLimit_of_finiteDimensional _)
  have e : ((Θ.toGaugeSystem 𝒢).deformationOperator t (x, ξ)).prod (0 : (X × Λ) →L[ℝ] RealCoordinateSpace r) - Θ.referenceOperator R t x φ =
      (prodShuffleMap Y H L' r ∘L inl ℝ _ (H × RealCoordinateSpace r)) ∘L (((𝒢.deformationOperator t x).prod 0 - R) ∘L fst ℝ X Λ) + K := by
    have hT : (Θ.toGaugeSystem 𝒢).deformationOperator t (x, ξ) = ((Θ.toGaugeSystem 𝒢).linearizedEquation t (x, ξ)).prod (𝒢.gaugeFixing t x ∘L fst ℝ X Λ) := rfl
    rw [hT, hD]
    refine ContinuousLinearMap.ext fun p => ?_
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_ <;>
      (simp [K, EquivariantKernelBundle.referenceOperator, prodShuffleMap_apply, ParametrizedGaugeSystem.deformationOperator]; try abel)
  rw [e]
  exact isFiniteRankLimit_add (isFiniteRankLimit_comp_left _ (isFiniteRankLimit_comp_right _ hC)) hK

end CompactPerturbationInvertibility
end MonopoleEquations
