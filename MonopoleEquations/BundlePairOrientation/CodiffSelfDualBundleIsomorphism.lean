import MonopoleEquations.BundlePairOrientation.CodiffSelfDualSymbolComponents
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace CodiffSelfDualFunctoriality

section
variable {W W₁ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]

def oneFormMapLinearMap : (W →L[ℝ] W₁) →ₗ[ℝ] (CotangentTensor W →L[ℝ] CotangentTensor W₁) where
  toFun := oneFormMap
  map_add' L L' := ContinuousLinearMap.ext fun w => PiLp.ext fun i => by simp
  map_smul' c L := ContinuousLinearMap.ext fun w => PiLp.ext fun i => by simp
def scalarSelfDualMapLinearMap : (W →L[ℝ] W₁) →ₗ[ℝ] (OrthogonalSum W (SelfDualTensor W) →L[ℝ] OrthogonalSum W₁ (SelfDualTensor W₁)) where
  toFun := scalarSelfDualMap
  map_add' L L' := ContinuousLinearMap.ext fun w => orthogonalSum_ext (by simp) (PiLp.ext fun i => by simp)
  map_smul' c L := ContinuousLinearMap.ext fun w => orthogonalSum_ext (by simp) (PiLp.ext fun i => by simp)

theorem contDiffOn_oneFormMap [FiniteDimensional ℝ W] [FiniteDimensional ℝ W₁] {f : RealFourSpace → W →L[ℝ] W₁} {S : Set RealFourSpace}
    (hf : ContDiffOn ℝ ∞ f S) : ContDiffOn ℝ ∞ (fun x => oneFormMap (f x)) S :=
  (LinearMap.toContinuousLinearMap (oneFormMapLinearMap (W := W) (W₁ := W₁))).contDiff.comp_contDiffOn hf
theorem contDiffOn_scalarSelfDualMap [FiniteDimensional ℝ W] [FiniteDimensional ℝ W₁] {f : RealFourSpace → W →L[ℝ] W₁} {S : Set RealFourSpace}
    (hf : ContDiffOn ℝ ∞ f S) : ContDiffOn ℝ ∞ (fun x => scalarSelfDualMap (f x)) S :=
  (LinearMap.toContinuousLinearMap (scalarSelfDualMapLinearMap (W := W) (W₁ := W₁))).contDiff.comp_contDiffOn hf

theorem oneFormMap_isInvertible {L : W →L[ℝ] W₁} (h : L.IsInvertible) : (oneFormMap L).IsInvertible := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨ContinuousLinearEquiv.equivOfInverse (oneFormMap (e : W →L[ℝ] W₁)) (oneFormMap (e.symm : W₁ →L[ℝ] W)) ?_ ?_, rfl⟩
  · intro v; exact PiLp.ext fun i => by simp
  · intro v; exact PiLp.ext fun i => by simp
theorem scalarSelfDualMap_isInvertible {L : W →L[ℝ] W₁} (h : L.IsInvertible) : (scalarSelfDualMap L).IsInvertible := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨ContinuousLinearEquiv.equivOfInverse (scalarSelfDualMap (e : W →L[ℝ] W₁)) (scalarSelfDualMap (e.symm : W₁ →L[ℝ] W)) ?_ ?_, rfl⟩
  · intro v; exact orthogonalSum_ext (by simp) (PiLp.ext fun i => by simp)
  · intro v; exact orthogonalSum_ext (by simp) (PiLp.ext fun i => by simp)

theorem scalarSelfDualMap_comp_codiffSelfDualSymbol (L : W →L[ℝ] W₁) (i : Fin 4) : scalarSelfDualMap L ∘L codiffSelfDualSymbol W i = codiffSelfDualSymbol W₁ i ∘L oneFormMap L := by
  refine ContinuousLinearMap.ext fun w => orthogonalSum_ext ?_ (PiLp.ext fun a => ?_)
  · simp [codiffSelfDualSymbol_fst]
  · simp [codiffSelfDualSymbol_snd_apply, map_sum, map_smul]
theorem oneFormMap_comp_codiffSelfDualSymbolAdjoint (L : W →L[ℝ] W₁) (i : Fin 4) : oneFormMap L ∘L codiffSelfDualSymbolAdjoint W i = codiffSelfDualSymbolAdjoint W₁ i ∘L scalarSelfDualMap L := by
  refine ContinuousLinearMap.ext fun w => PiLp.ext fun j => ?_
  simp only [ContinuousLinearMap.comp_apply, oneFormMap_apply, codiffSelfDualSymbolAdjoint_apply]
  split_ifs <;> simp [map_sum, map_smul]
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V}
  {W W₁ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁]

theorem codiffSelfDualPair_isIso_of_isBundleIsomorphism (B : LiftedPrincipalBundle P 𝒜) (κ : TransitionCocycle 𝒜 W) (κ₁ : TransitionCocycle 𝒜 W₁) (L : 𝒜.LocalFamily (W →L[ℝ] W₁))
    (h : κ.IsBundleIsomorphism κ₁ L) :
    (B.codiffSelfDualPair κ).IsIso (B.codiffSelfDualPair κ₁) (fun a x => oneFormMap (L a x)) (fun a x => scalarSelfDualMap (L a x)) := by
  refine ⟨⟨fun a => contDiffOn_oneFormMap (h.1.isSmooth a), fun a b x hx => ?_⟩,
    ⟨fun a => contDiffOn_scalarSelfDualMap (h.1.isSmooth a), fun a b x hx => ?_⟩,
    fun a x hx => ⟨oneFormMap_isInvertible (h.2 a x hx), scalarSelfDualMap_isInvertible (h.2 a x hx)⟩, fun a x hx i => scalarSelfDualMap_comp_codiffSelfDualSymbol _ i⟩
  · have hc := fun v => DFunLike.congr_fun (h.1.comp_transition_eq a b x hx) v
    simp only [ContinuousLinearMap.comp_apply] at hc
    refine ContinuousLinearMap.ext fun w => PiLp.ext fun i => ?_
    simp [LiftedPrincipalBundle.codiffSelfDualPair, LiftedPrincipalBundle.cotangentTensor, cotangentTensorMap_apply, map_sum, map_smul, hc]
  · have hc := fun v => DFunLike.congr_fun (h.1.comp_transition_eq a b x hx) v
    simp only [ContinuousLinearMap.comp_apply] at hc
    refine ContinuousLinearMap.ext fun w => orthogonalSum_ext ?_ (PiLp.ext fun i => ?_)
    · simp [LiftedPrincipalBundle.codiffSelfDualPair, TransitionCocycle.orthogonalSum, hc]
    · simp [LiftedPrincipalBundle.codiffSelfDualPair, TransitionCocycle.orthogonalSum, LiftedPrincipalBundle.selfDualCocycle, selfDualTensorMap_apply, map_sum, map_smul, hc]

theorem codiffSelfDualPair_adjoint_isIso_of_isBundleIsomorphism (B : LiftedPrincipalBundle P 𝒜) (κ : TransitionCocycle 𝒜 W) (κ₁ : TransitionCocycle 𝒜 W₁) (L : 𝒜.LocalFamily (W →L[ℝ] W₁))
    (h : κ.IsBundleIsomorphism κ₁ L) :
    (B.codiffSelfDualPair κ).adjoint.IsIso (B.codiffSelfDualPair κ₁).adjoint (fun a x => scalarSelfDualMap (L a x)) (fun a x => oneFormMap (L a x)) := by
  have I := codiffSelfDualPair_isIso_of_isBundleIsomorphism B κ κ₁ L h
  exact ⟨I.isBundleMap_target, I.isBundleMap_source, fun a x hx => (I.isInvertible_apply a x hx).symm, fun a x hx i => oneFormMap_comp_codiffSelfDualSymbolAdjoint _ i⟩
end
end CodiffSelfDualFunctoriality
end MonopoleEquations
