import MonopoleEquations.LinearizationLimits.DirectSumFormalAdjoint
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ExtendedLinearizationAssembly

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def mkContinuousBilinear (f : E → F → G) (h1 : ∀ x x' y, f (x + x') y = f x y + f x' y)
    (h2 : ∀ (c : ℝ) x y, f (c • x) y = c • f x y) (h3 : ∀ x y y', f x (y + y') = f x y + f x y')
    (h4 : ∀ (c : ℝ) x y, f x (c • y) = c • f x y) : E →L[ℝ] F →L[ℝ] G :=
  (LinearMap.mk₂ ℝ f h1 h2 h3 h4).toContinuousBilinearMap

theorem mkContinuousBilinear_apply (f : E → F → G) (h1 h2 h3 h4) (x : E) (y : F) :
    mkContinuousBilinear f h1 h2 h3 h4 x y = f x y := rfl
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem scaledMomentMap_add_left (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (v v' w : V) :
    P.scaledMomentMap c (v + v') w = P.scaledMomentMap c v w + P.scaledMomentMap c v' w := by
  ext a; simp [QuaternionicRepresentation.scaledMomentMap]

theorem scaledMomentMap_smul_left (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (k : ℝ) (v w : V) :
    P.scaledMomentMap c (k • v) w = k • P.scaledMomentMap c v w := by
  ext a; simp [QuaternionicRepresentation.scaledMomentMap]

theorem scaledMomentMap_add_right (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (v w w' : V) :
    P.scaledMomentMap c v (w + w') = P.scaledMomentMap c v w + P.scaledMomentMap c v w' := by
  ext a; simp [QuaternionicRepresentation.scaledMomentMap]

theorem scaledMomentMap_smul_right (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (k : ℝ) (v w : V) :
    P.scaledMomentMap c v (k • w) = k • P.scaledMomentMap c v w := by
  ext a; simp [QuaternionicRepresentation.scaledMomentMap]

def scaledMomentMapBilinear (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) : V →L[ℝ] V →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s) :=
  mkContinuousBilinear (G := SelfDualTensor (InfinitesimalGaugeAlgebra r s)) (P.scaledMomentMap c) (scaledMomentMap_add_left P c) (scaledMomentMap_smul_left P c) (scaledMomentMap_add_right P c) (scaledMomentMap_smul_right P c)

theorem continuousScaledMomentMap_apply (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (v w : V) : scaledMomentMapBilinear P c v w = P.scaledMomentMap c v w := rfl

theorem adjointOperatorPerturbation_mk_zero_fst (P : QuaternionicRepresentation r s V) (α : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (v : V) :
    (P.adjointOperatorPerturbation α (orthogonalSumMk v 0)).fst = -∑ i, P.adjointSymbol i (P.infinitesimalAction (α i) v) := by
  simp [QuaternionicRepresentation.adjointOperatorPerturbation, QuaternionicRepresentation.adjointDeformationSymbol, QuaternionicRepresentation.infinitesimalActionTarget, orthogonalSumProd_apply, fst_sum, orthogonalSumMk_fst, orthogonalSumFst_apply, orthogonalSumSnd_apply]

theorem deformationOperatorPerturbation_mk_zero_fst (P : QuaternionicRepresentation r s V) (α : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (v : V) :
    (P.deformationOperatorPerturbation α (orthogonalSumMk v 0)).fst = ∑ i, P.symbol i (P.infinitesimalAction (α i) v) := by
  simp [QuaternionicRepresentation.deformationOperatorPerturbation, QuaternionicRepresentation.deformationSymbol, QuaternionicRepresentation.infinitesimalActionDomain, orthogonalSumProd_apply, fst_sum, orthogonalSumMk_fst, orthogonalSumFst_apply, orthogonalSumSnd_apply]
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem isConstantBundleMap_of_isBlock {π : V →L[ℝ] V} (hπ : P.IsEquivariantProjection π) : B.positiveActionCocycle.IsConstantBundleMap B.positiveActionCocycle π := by
  intro a b x _
  show P.positiveAction (B.liftedTransition a b x) * π = π * P.positiveAction (B.liftedTransition a b x)
  unfold QuaternionicRepresentation.positiveAction
  rw [mul_assoc, ← hπ.2.2.2, ← mul_assoc, ← hπ.2.2.1, mul_assoc]

theorem isConstantBundleMap_weightOperator (E : BlockWeightedExtension V) (hE : E.IsAdmissible P) (n : Fin E.numBlocks → ℝ) : B.positiveActionCocycle.IsConstantBundleMap B.positiveActionCocycle (E.weightOperator n) := by
  intro a b x hx
  ext v
  have h := fun β => DFunLike.congr_fun (isConstantBundleMap_of_isBlock (B := B) (hE.blocks.isEquivariantProjection β) a b x hx) v
  simp only [ContinuousLinearMap.comp_apply] at h ⊢
  simp only [BlockWeightedExtension.weightOperator, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, map_sum, map_smul, h]

theorem isOrthogonalCocycle_fieldBundles (hDG : DeformationOperatorGlobalProperties) (hCA : HasSmoothSectionCalculus) (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) :
    B.positiveFieldCocycle.IsOrthogonalCocycle ∧ B.negativeFieldCocycle.IsOrthogonalCocycle ∧ B.cotangentAdjointCocycle.IsOrthogonalCocycle ∧ B.positiveActionCocycle.IsOrthogonalCocycle ∧ B.negativeActionCocycle.IsOrthogonalCocycle ∧ B.adjointCocycle.IsOrthogonalCocycle ∧
      (B.selfDualCocycle B.adjointCocycle).IsOrthogonalCocycle ∧ B.configCocycle.IsOrthogonalCocycle ∧ B.equationCocycle.IsOrthogonalCocycle ∧ (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).IsOrthogonalCocycle ∧
      (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).IsOrthogonalCocycle := by
  obtain ⟨hWp, hneg, hTg, -⟩ := hDG r s V X P 𝒜 B M hP
  have hP' : B.positiveActionCocycle.IsOrthogonalCocycle := isOrthogonalCocycle_left_of_orthogonalSum hWp
  have h2 : (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).IsOrthogonalCocycle := isOrthogonalCocycle_right_of_orthogonalSum hWp
  have hM : B.negativeActionCocycle.IsOrthogonalCocycle := isOrthogonalCocycle_left_of_orthogonalSum hneg
  refine ⟨hWp, hneg, hTg, hP', hM, isOrthogonalCocycle_left_of_orthogonalSum h2, isOrthogonalCocycle_right_of_orthogonalSum h2, ?_, ?_, ?_, ?_⟩
  · exact (hCA M.frameGeometry (B.cotangentTensorCocycle B.adjointCocycle) B.positiveActionCocycle).orthogonalSum_isOrthogonalCocycle hTg hP'
  · exact (hCA M.frameGeometry (B.selfDualCocycle B.adjointCocycle) B.negativeActionCocycle).orthogonalSum_isOrthogonalCocycle (isOrthogonalCocycle_right_of_orthogonalSum h2) hM
  · exact (hCA M.frameGeometry B.negativeFieldCocycle B.positiveFieldCocycle).orthogonalSum_isOrthogonalCocycle hneg hWp
  · exact (hCA M.frameGeometry B.positiveFieldCocycle B.negativeFieldCocycle).orthogonalSum_isOrthogonalCocycle hWp hneg
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

def localLinearizationFibreMap (P : QuaternionicRepresentation r s V) (Cp : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationTargetFiber r s V)
    (Cm : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] DeformationTargetFiber r s V →L[ℝ] DeformationDomainFiber r s V) (wt : V →L[ℝ] V) (τ : GaugeFactor r s → ℝ)
    (Φ dΦ : 𝒜.LocalFamily V) : 𝒜.LocalFamily (OrthogonalSum (DeformationTargetFiber r s V) (DeformationDomainFiber r s V) →L[ℝ] OrthogonalSum (DeformationDomainFiber r s V) (DeformationTargetFiber r s V)) := fun a x =>
  orthogonalSumProd (orthogonalSumProd (orthogonalSumFst V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) ∘L (Cm.flip (orthogonalSumMk (dΦ a x) 0)) ∘L
      (orthogonalSumSnd V (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ∘L orthogonalSumFst (DeformationTargetFiber r s V) (DeformationDomainFiber r s V)))
    (orthogonalSumProd 0 (-((scaledMomentMapBilinear P τ).flip (Φ a x) ∘L wt ∘L (orthogonalSumFst V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) ∘L
        orthogonalSumSnd (DeformationTargetFiber r s V) (DeformationDomainFiber r s V))) -
      scaledMomentMapBilinear P τ (wt (Φ a x)) ∘L (orthogonalSumFst V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) ∘L orthogonalSumSnd (DeformationTargetFiber r s V) (DeformationDomainFiber r s V)))))
  (orthogonalSumProd (orthogonalSumFst V (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ∘L (Cp.flip (orthogonalSumMk (Φ a x) 0)) ∘L
      (orthogonalSumSnd V (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ∘L orthogonalSumFst (DeformationTargetFiber r s V) (DeformationDomainFiber r s V)) -
    orthogonalSumFst V (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ∘L orthogonalSumFst (DeformationTargetFiber r s V) (DeformationDomainFiber r s V)) 0)

theorem localLinearizationFibreMap_apply (P : QuaternionicRepresentation r s V) {Cp : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationTargetFiber r s V}
    {Cm : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] DeformationTargetFiber r s V →L[ℝ] DeformationDomainFiber r s V} (hC : ∀ α, Cp α = P.deformationOperatorPerturbation α ∧ Cm α = P.adjointOperatorPerturbation α)
    (wt : V →L[ℝ] V) (τ : GaugeFactor r s → ℝ) (Φ dΦ : 𝒜.LocalFamily V) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (w : OrthogonalSum (DeformationTargetFiber r s V) (DeformationDomainFiber r s V)) :
    localLinearizationFibreMap P Cp Cm wt τ Φ dΦ a x w =
      orthogonalSumMk (orthogonalSumMk (-∑ i, P.adjointSymbol i (P.infinitesimalAction (w.fst.snd i) (dΦ a x)))
          (orthogonalSumMk 0 (-P.scaledMomentMap τ (wt w.snd.fst) (Φ a x) - P.scaledMomentMap τ (wt (Φ a x)) w.snd.fst)))
        (orthogonalSumMk (∑ i, P.symbol i (P.infinitesimalAction (w.fst.snd i) (Φ a x)) - w.fst.fst) 0) := by
  show orthogonalSumMk (orthogonalSumMk ((Cm w.fst.snd (orthogonalSumMk (dΦ a x) 0)).fst)
      (orthogonalSumMk 0 (-(scaledMomentMapBilinear P τ (wt w.snd.fst) (Φ a x)) - scaledMomentMapBilinear P τ (wt (Φ a x)) w.snd.fst)))
    (orthogonalSumMk ((Cp w.fst.snd (orthogonalSumMk (Φ a x) 0)).fst - w.fst.fst) 0) = _
  rw [(hC _).1, (hC _).2, adjointOperatorPerturbation_mk_zero_fst, deformationOperatorPerturbation_mk_zero_fst, continuousScaledMomentMap_apply, continuousScaledMomentMap_apply]
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

set_option maxHeartbeats 1600000 in
theorem exists_localLinearization_isOrderZero (hD : BundleMapOrderZeroWithAdjoint) (hCA : HasSmoothSectionCalculus) (hDG : DeformationOperatorGlobalProperties) (hDA : DeformationOperatorLocalCalculus) (hMet : HasSmoothOperations) (hP : P.IsQuaternionicUnitary)
    (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (hc : M.IsSmoothConfigurationSection c) (E : BlockWeightedExtension V) (hE : E.IsAdmissible P) (τ : GaugeFactor r s → ℝ) :
    ∃ (K : (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections →ₗ[ℝ] (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections)
      (Ks : (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections →ₗ[ℝ] (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections), IsOrderZeroOnCoordinateScales M.frameGeometry K Ks ∧
      ∀ u a x, (K u).1 a x =
        orthogonalSumMk (orthogonalSumMk (-∑ i, P.adjointSymbol i (P.infinitesimalAction ((u.1 a x).fst.snd i) (P.chiralOperator (M.frame a) (c.potential a) (c.matterField a) x)))
            (orthogonalSumMk 0 (-P.scaledMomentMap τ (E.weightOperator (E.blockSqNorms M c) (u.1 a x).snd.fst) (c.matterField a x) -
              P.scaledMomentMap τ (E.weightOperator (E.blockSqNorms M c) (c.matterField a x)) (u.1 a x).snd.fst)))
          (orthogonalSumMk (∑ i, P.symbol i (P.infinitesimalAction ((u.1 a x).fst.snd i) (c.matterField a x)) - (u.1 a x).fst.fst) 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hSV, hS'V⟩ := isOrthogonalCocycle_fieldBundles hDG hCA hP M
  obtain ⟨-, -, -, hcpm, -⟩ := hDG r s V X P 𝒜 B M hP
  obtain ⟨-, -, -, -, ⟨-, -, Cp, Cm, -, hC⟩, -⟩ := hDA r s V P (fun _ => 0) hP
  have hMA := hMet M τ hP
  set dΦ : 𝒜.LocalFamily V := fun a => P.chiralOperator (M.frame a) (c.potential a) (c.matterField a) with hdΦdef
  have hdΦ : B.negativeActionCocycle.IsSmoothSection dΦ := hMA.isSmoothSection_chiralOperator hc.1.isConnection hc.1.isSmoothSection
  have hΦ : B.positiveActionCocycle.IsSmoothSection c.matterField := hc.1.isSmoothSection
  set wt := E.weightOperator (E.blockSqNorms M c) with hwtdef
  have hwt : B.positiveActionCocycle.IsConstantBundleMap B.positiveActionCocycle wt := isConstantBundleMap_weightOperator E hE _
  have hχ : ∀ a, ContDiffOn ℝ ∞ (fun x => (orthogonalSumMk (dΦ a x) 0 : DeformationTargetFiber r s V)) (𝒜.chartTarget a) := fun a =>
    (orthogonalSumProd (ContinuousLinearMap.id ℝ V) (0 : V →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s))).contDiff.comp_contDiffOn (hdΦ.1 a)
  have hχ' : ∀ a, ContDiffOn ℝ ∞ (fun x => (orthogonalSumMk (c.matterField a x) 0 : DeformationDomainFiber r s V)) (𝒜.chartTarget a) := fun a =>
    (orthogonalSumProd (ContinuousLinearMap.id ℝ V) (0 : V →L[ℝ] OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))).contDiff.comp_contDiffOn
      (hΦ.1 a)
  obtain ⟨K, Ks, hK, -, hO⟩ := exists_isOrderZeroOnCoordinateScales_of_bundleMap hD M.frameGeometry hSV hS'V (localLinearizationFibreMap P Cp Cm wt τ c.matterField dΦ) (fun a => by
      apply contDiffOn_orthogonalSumProd
      · apply contDiffOn_orthogonalSumProd
        · exact contDiffOn_const.clm_comp ((Cm.flip.contDiff.comp_contDiffOn (hχ a)).clm_comp
            contDiffOn_const)
        · apply contDiffOn_orthogonalSumProd contDiffOn_const
          exact (((scaledMomentMapBilinear P τ).flip.contDiff.comp_contDiffOn (hΦ.1 a)).clm_comp contDiffOn_const).neg.sub
            (((scaledMomentMapBilinear P τ).contDiff.comp_contDiffOn (wt.contDiff.comp_contDiffOn (hΦ.1 a))).clm_comp
              contDiffOn_const)
      · apply contDiffOn_orthogonalSumProd _ contDiffOn_const
        exact (contDiffOn_const.clm_comp ((Cp.flip.contDiff.comp_contDiffOn (hχ' a)).clm_comp
          contDiffOn_const)).sub contDiffOn_const) (fun u hu => by
      have hα : B.cotangentAdjointCocycle.IsSmoothSection fun a x => (u a x).fst.snd := isSmoothSection_snd hCA M.frameGeometry (isSmoothSection_fst hCA M.frameGeometry hu)
      have hφ : B.positiveActionCocycle.IsSmoothSection fun a x => (u a x).snd.fst := isSmoothSection_fst hCA M.frameGeometry (isSmoothSection_snd hCA M.frameGeometry hu)
      have hη : B.negativeActionCocycle.IsSmoothSection fun a x => (u a x).fst.fst := isSmoothSection_fst hCA M.frameGeometry (isSmoothSection_fst hCA M.frameGeometry hu)
      have h1 : B.positiveActionCocycle.IsSmoothSection fun a x => (P.adjointOperatorPerturbation ((u a x).fst.snd) (orthogonalSumMk (dΦ a x) 0)).fst :=
        isSmoothSection_fst hCA M.frameGeometry ((hcpm _ hα).2 _ (isSmoothSection_orthogonalSumMk hCA M.frameGeometry hdΦ (isSmoothSection_zero hCA M.frameGeometry)))
      have h2 : (B.selfDualCocycle B.adjointCocycle).IsSmoothSection fun a x =>
          -P.scaledMomentMap τ (wt (u a x).snd.fst) (c.matterField a x) - P.scaledMomentMap τ (wt (c.matterField a x)) (u a x).snd.fst :=
        isSmoothSection_sub hCA M.frameGeometry (isSmoothSection_neg hCA M.frameGeometry (hMA.isSmoothSection_scaledMomentMap (isSmoothSection_comp_of_isConstantBundleMap hCA M.frameGeometry hwt hφ) hΦ))
          (hMA.isSmoothSection_scaledMomentMap (isSmoothSection_comp_of_isConstantBundleMap hCA M.frameGeometry hwt hΦ) hφ)
      have h3 : B.negativeActionCocycle.IsSmoothSection fun a x => (P.deformationOperatorPerturbation ((u a x).fst.snd) (orthogonalSumMk (c.matterField a x) 0)).fst - (u a x).fst.fst :=
        isSmoothSection_sub hCA M.frameGeometry (isSmoothSection_fst hCA M.frameGeometry ((hcpm _ hα).1 _
          (isSmoothSection_orthogonalSumMk hCA M.frameGeometry hΦ (isSmoothSection_zero hCA M.frameGeometry)))) hη
      have h := isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_orthogonalSumMk hCA M.frameGeometry h1 (isSmoothSection_orthogonalSumMk hCA M.frameGeometry
        (isSmoothSection_zero hCA M.frameGeometry (κ := B.adjointCocycle)) h2)) (isSmoothSection_orthogonalSumMk hCA M.frameGeometry h3 (isSmoothSection_zero hCA M.frameGeometry (κ := B.cotangentAdjointCocycle)))
      exact isSmoothSection_congr hCA M.frameGeometry h (fun a x _ => by rw [localLinearizationFibreMap_apply P hC, adjointOperatorPerturbation_mk_zero_fst, deformationOperatorPerturbation_mk_zero_fst]))
  exact ⟨K, Ks, hO, fun u a x => by rw [hK, localLinearizationFibreMap_apply P hC]⟩
end

end ExtendedLinearizationAssembly
end MonopoleEquations
