import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeActionTriviality
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GroupSystemTransport

section
variable {X Y L L' X₂ Y₂ L₂ L₂' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [NormedAddCommGroup L₂'] [NormedSpace ℝ L₂'] [Group G]

theorem transport_d (𝒢 : ParametrizedGaugeSystem X Y L L' G) (a : X ≃L[ℝ] X₂) (b : Y ≃L[ℝ] Y₂) (l : L ≃L[ℝ] L₂) (c : L' ≃L[ℝ] L₂')
    (t : ℝ) (x : X₂) :
    (𝒢.transport a b l c).infinitesimalAction t x = (a : X →L[ℝ] X₂) ∘L 𝒢.infinitesimalAction t (a.symm x) ∘L (l.symm : L₂ →L[ℝ] L) := by
  have h : (fun ξ => (𝒢.transport a b l c).action t ((𝒢.transport a b l c).expMap ξ) x) =
      a ∘ (fun ξ => 𝒢.action t (𝒢.expMap ξ) (a.symm x)) ∘ l.symm := rfl
  show fderiv ℝ (fun ξ => (𝒢.transport a b l c).action t ((𝒢.transport a b l c).expMap ξ) x) 0 = _
  rw [h, a.comp_fderiv, l.symm.comp_right_fderiv, map_zero]
  rfl

theorem injective_comp_of_transport (𝒢 : ParametrizedGaugeSystem X Y L L' G) (a : X ≃L[ℝ] X₂) (b : Y ≃L[ℝ] Y₂) (l : L ≃L[ℝ] L₂)
    (c : L' ≃L[ℝ] L₂') (t : ℝ) (x : X₂)
    (h : Function.Injective ((𝒢.transport a b l c).gaugeFixing t x ∘L (𝒢.transport a b l c).infinitesimalAction t x)) :
    Function.Injective (𝒢.gaugeFixing t (a.symm x) ∘L 𝒢.infinitesimalAction t (a.symm x)) := by
  have key : ∀ u, ((𝒢.transport a b l c).gaugeFixing t x ∘L (𝒢.transport a b l c).infinitesimalAction t x) (l u) =
      c ((𝒢.gaugeFixing t (a.symm x) ∘L 𝒢.infinitesimalAction t (a.symm x)) u) := fun u => by
    rw [ContinuousLinearMap.comp_apply, transport_d]
    show c (𝒢.gaugeFixing t (a.symm x) (a.symm (a (𝒢.infinitesimalAction t (a.symm x) (l.symm (l u)))))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  intro u v huv
  exact l.injective (h (by rw [key, key, huv]))

theorem act_eq_self_of_transport_free (𝒢 : ParametrizedGaugeSystem X Y L L' G) (a : X ≃L[ℝ] X₂) (b : Y ≃L[ℝ] Y₂) (l : L ≃L[ℝ] L₂)
    (c : L' ≃L[ℝ] L₂') (t : ℝ) (x : X₂) (g : G)
    (hf : ∀ g, (𝒢.transport a b l c).action t g x = x → ∀ z', (𝒢.transport a b l c).action t g z' = z')
    (hg : 𝒢.action t g (a.symm x) = a.symm x) : ∀ y, 𝒢.action t g y = y := by
  intro y
  have h1 : (𝒢.transport a b l c).action t g x = x := by
    show a (𝒢.action t g (a.symm x)) = x
    rw [hg, a.apply_symm_apply]
  have h2 := hf g h1 (a y)
  change a (𝒢.action t g (a.symm (a y))) = a y at h2
  rw [a.symm_apply_apply] at h2
  exact a.injective h2
end

theorem mem_dom_of_norms_mem_open {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (m : ℕ) (O : Set (ℝ × S))
    (n : ℝ × σ.CompletedLevel m → Fin 3 → ℝ) (hn : Continuous n) (Ω : Set (ℝ × (Fin 3 → ℝ))) (hΩ : IsOpen Ω)
    (N : ℝ × S → Fin 3 → ℝ) (hnN : ∀ t u, n (t, σ.toCompletedLevel m u) = N (t, u))
    (hO : ∀ z, (z.1, N z) ∈ Ω → z ∈ O) (z : ℝ × σ.CompletedLevel m) (hz : (z.1, n z) ∈ Ω) : z ∈ σ.completedDomain m O := by
  have hU : IsOpen {p : ℝ × σ.CompletedLevel m | (p.1, n p) ∈ Ω} := hΩ.preimage (continuous_fst.prodMk hn)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU z hz
  refine ⟨ε, hε, fun z' hz' => hO z' ?_⟩
  have h := hball (Metric.mem_ball.2 hz')
  change (z'.1, n (z'.1, σ.toCompletedLevel m z'.2)) ∈ Ω at h
  rw [hnN] at h
  exact h

end GroupSystemTransport

set_option maxHeartbeats 1600000 in
theorem gaugeDomainOpenProperties_holds [Fact ScaledSystemValid] [Fact BundleCocyclesOrthogonal] [Fact FibreAlgebraOperationsContinuousLinear] [Fact LevelCompletionGaugeRegularity] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionFiniteIndex]
    [Fact ContinuousExtensionProperties] [Fact HasSmoothSectionCalculus] [Fact UnitaryCentreAndAdjointKernel] [Fact ExistsContinuousBlockNorms] : ForallCurvatureCondition := by
  intro X _ _ _ _ _ _ _ 𝒜 hconn r s s₁ V _ _ _ V₁ _ _ _ W _ _ _ S hS Y hY D hD z hz1 hinj hfree
  have hP : S.jointRepresentation.IsQuaternionicUnitary := hS.isSplitWithCircleFactor.isQuaternionicUnitary.1
  have hV : S.realization.scaledSystem.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V S.jointRepresentation hP S.bundle S.path S.realization.scaledSystem S.realization.isGeometric
  show (S.time, Y.configEquiv.symm z) ∈ S.realization.gaugeSystem.domain ∩ S.configScale.completedDomain (7 + 1) (S.path.extensionDomain S.extension)
  refine ⟨?_, ?_⟩
  · rw [S.realization.isLevelCompletion.domain_eq, mem_ofPred_eq]
    refine ⟨hS.param_mem.1, ?_, fun γ hγ => ?_⟩
    · have hF := ((Fact.out : LevelCompletionFiniteIndex) _ _ _ _ _ S.realization.scaledSystem hV 7 le_rfl S.timeSet S.realization.gaugeGroup S.realization.gaugeSystem S.realization.groupToAlgebra S.realization.isLevelCompletion).2.2.1
      exact (hF _ _).2 (GroupSystemTransport.injective_comp_of_transport (CoupledTheoryData.CompletedSpaceSplitting.jointGaugeSystem S) Y.configEquiv (Y.equationEquiv.prodCongr (.refl ℝ (RealCoordinateSpace 1))) Y.infinitesimalEquiv Y.infinitesimalEquivLower S.time z hinj)
    · have hall : ∀ y, S.realization.gaugeSystem.action S.time γ y = y :=
        GroupSystemTransport.act_eq_self_of_transport_free (CoupledTheoryData.CompletedSpaceSplitting.jointGaugeSystem S) Y.configEquiv (Y.equationEquiv.prodCongr (.refl ℝ (RealCoordinateSpace 1))) Y.infinitesimalEquiv Y.infinitesimalEquivLower S.time z γ hfree hγ
      have hE : ContinuousExtensionProperties := Fact.out
      obtain ⟨kX, -, -, -, -, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V S.jointRepresentation hP S.bundle
      obtain ⟨-, -, -, -, -, -, -, ⟨Lg, hLg⟩, -, -, -, -, -, -, hpr, -, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V S.jointRepresentation hP
      obtain ⟨hgau, -⟩ := (Fact.out : LevelCompletionGaugeRegularity) _ _ _ _ _ S.realization.scaledSystem hV 7 le_rfl S.timeSet S.realization.gaugeGroup S.realization.gaugeSystem S.realization.groupToAlgebra S.realization.isLevelCompletion
      obtain ⟨g, hg, hval, -⟩ := hgau S.time γ 0 0 (by rw [hall])
      obtain ⟨-, hsv, -⟩ := (Fact.out : LevelCompletionExtendsSmoothData) _ _ _ _ _ S.realization.scaledSystem hV 7 le_rfl S.timeSet S.realization.gaugeGroup S.realization.gaugeSystem S.realization.groupToAlgebra S.realization.isLevelCompletion
      obtain ⟨-, hact, -, -, -, htriv⟩ := hsv g γ hval
      refine htriv.2 (GaugeActionRealization.isTrivial_of_forall_gaugeAction_eq_self (Fact.out (p := HasSmoothSectionCalculus)) (Fact.out : UnitaryCentreAndAdjointKernel) hpr hLg kX S.realization.isGeometric
        S.time g hg fun u => ?_)
      have h1 := hact S.time u
      rw [hall] at h1
      exact ((hE _ S.realization.scaledSystem.configScale _ S.realization.scaledSystem.configScale (7 + 1) (7 + 1)).2.2.2.1 h1).symm
  · obtain ⟨n, hn, hnv, hnO⟩ := (Fact.out : ExistsContinuousBlockNorms) X 𝒜 hconn r s s₁ V V₁ W S hS Y hY D hD
    have h1 : S.profile.saturationPoint < n (S.time, Y.configEquiv.symm z) 1 := (hnO _).1.1 (by rw [Y.configEquiv.apply_symm_apply]; exact hz1)
    exact GroupSystemTransport.mem_dom_of_norms_mem_open S.configScale (7 + 1) (S.path.extensionDomain S.extension) n hn S.normDomain hS.extension_isAdmissible.isOpen_domain
      (fun p => S.extension.blockSqNorms (S.path.metric p.1) (S.path.configuration p.1 p.2.1)) (fun t u => hnv t u) (fun _ h => h)
      (S.time, Y.configEquiv.symm z) (hS.mem_domain_of_saturationPoint_lt _ h1)

instance instFactForallCurvatureCondition
    [Fact ScaledSystemValid] [Fact BundleCocyclesOrthogonal] [Fact FibreAlgebraOperationsContinuousLinear] [Fact LevelCompletionGaugeRegularity] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionFiniteIndex]
    [Fact ContinuousExtensionProperties] [Fact HasSmoothSectionCalculus] [Fact UnitaryCentreAndAdjointKernel] [Fact ExistsContinuousBlockNorms] : Fact ForallCurvatureCondition := ⟨gaugeDomainOpenProperties_holds⟩
end MonopoleEquations
