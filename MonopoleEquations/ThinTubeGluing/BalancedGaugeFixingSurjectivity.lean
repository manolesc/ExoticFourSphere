import MonopoleEquations.ThinTubeGluing.BalancedGaugeFixingIntegralEstimate
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.BalancedGaugeFixing
open PlanarFieldEquations DeckPeriodicTubeSolutions
section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem smoothSections_ext_exists_and_exists_linearMap (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) {W W' : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    (κ : TransitionCocycle 𝒜 W) (hκ : κ.IsOrthogonalCocycle) (κ' : TransitionCocycle 𝒜 W') (hκ' : κ'.IsOrthogonalCocycle) :
    (∀ u v : κ.smoothSections, 𝒜.EqOnTargets u.1 v.1 → u = v) ∧
    (∀ f, κ.IsSmoothSection f → ∃ u : κ.smoothSections, 𝒜.EqOnTargets u.1 f) ∧
    (∀ f : 𝒜.LocalFamily W → 𝒜.LocalFamily W', (∀ u : κ.smoothSections, κ'.IsSmoothSection (f u.1)) →
      (∀ u v : κ.smoothSections, 𝒜.EqOnTargets (f (u + v).1) (f u.1 + f v.1)) →
      (∀ (c : ℝ) (u : κ.smoothSections), 𝒜.EqOnTargets (f (c • u).1) (c • f u.1)) →
      ∃ T : κ.smoothSections →ₗ[ℝ] κ'.smoothSections, ∀ u, 𝒜.EqOnTargets (T u).1 (f u.1)) := by
  obtain ⟨h1, h2, h3, -⟩ := (@Fact.out LocalOperatorsExist _) X 𝒜 W κ hκ W' κ' hκ'
  exact ⟨h1, h2, h3⟩

theorem exists_linearMap_eq_scaledMomentMap (M : CompatibleMetric B) {z : Configuration 𝒜 2 2 RepresentationSpace} (hz : M.IsSmoothConfiguration z) :
    ∃ T : B.configCocycle.smoothSections →ₗ[ℝ] B.adjointCocycle.smoothSections, ∀ w a, ∀ x ∈ 𝒜.chartTarget a, (T w).1 a x = zeroOrderGaugeFixing (z.matterField a x) (w.1 a x) := by
  obtain ⟨-, -, h3⟩ := smoothSections_ext_exists_and_exists_linearMap X 𝒜 B.configCocycle (configCocycle_isOrthogonalCocycle B) B.adjointCocycle (adjointCocycle_isOrthogonalCocycle B)
  obtain ⟨T, hT⟩ := h3 (fun w a x => zeroOrderGaugeFixing (z.matterField a x) (w a x)) (fun w => by
      have e : (fun a x => zeroOrderGaugeFixing (z.matterField a x) (w.1 a x)) = fun a x => oneSubTwoCouplingScale (bifundamentalDoubletFirstRep.infinitesimalActionDual (z.matterField a x) (w.1 a x).snd) := by
        funext a x; simp [zeroOrderGaugeFixing]
      show B.adjointCocycle.IsSmoothSection (fun a x => zeroOrderGaugeFixing (z.matterField a x) (w.1 a x))
      rw [e]
      exact (transitionCocycle_smoothSectionCalculus M.frameGeometry B.adjointCocycle B.adjointCocycle).isSmoothSection_map (adjointCocycle_isConstantBundleMap_oneSubTwoCouplingScale B) ((hasSmoothGaugeOperations_firstRepCouplings M).isSmoothSection_infinitesimalActionDual hz.isSmoothSection (isSmoothSection_snd M w.2.1)))
    (fun u v a x _ => by simp [map_add])
    (fun c u a x _ => by simp [map_smul])
  exact ⟨T, fun w a x hx => hT w a hx⟩

end
end MonopoleEquations.BalancedGaugeFixing

namespace MonopoleEquations.BalancedGaugeFixing
open PlanarFieldEquations DeckPeriodicTubeSolutions
section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem exists_deformationComplex_hasEllipticRegularity (M : CompatibleMetric B) {z : Configuration 𝒜 2 2 RepresentationSpace} (hz : M.IsSmoothConfiguration z) :
    ∃ (σL : InnerProductScale B.adjointCocycle.smoothSections) (d : B.adjointCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections) (δ : B.configCocycle.smoothSections →ₗ[ℝ] B.adjointCocycle.smoothSections),
      σL.IsAdmissible ∧ IsEquivalentToCoordinateNorm σL ∧ InnerProductScale.HasEllipticRegularity σL σL 2 (δ ∘ₗ d) ∧ InnerProductScale.algebraicIndex (δ ∘ₗ d) = 0 ∧
      (∀ ξ a, ∀ x ∈ 𝒜.chartTarget a, (d ξ).1 a x = infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ.1 a) x) ∧
      (∀ w a, ∀ x ∈ 𝒜.chartTarget a, (δ w).1 a x =
        -divergence (M.frame a) (adjointConnection (z.potential a)) (fun y => (w.1 a y).fst) x - bifundamentalDoubletFirstRep.infinitesimalActionDual (z.matterField a x) (w.1 a x).snd) := by
  have hsm : CompatibleMetric.IsSmoothFamily (fun _ : ℝ => M) := fun a =>
    (M.frame_isSmoothOn a).contDiffOn.comp contDiff_snd.contDiffOn (fun p hp => hp.2)
  obtain ⟨𝒟, hM, -, -⟩ := (@Fact.out ExistsDeformationPathOfSmooth _) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary B (fun _ => M) (fun _ => firstRepCouplings) hsm
    contDiff_const
  obtain ⟨𝒮, hgeo⟩ := (@Fact.out GeometricSystemExists _) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary B 𝒟
  have hd := (@Fact.out GeometricSystemCorrespondence _) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary B 𝒟 𝒮 hgeo 0
  have hval := (@Fact.out ScaledSystemValid _) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary B 𝒟 𝒮 hgeo
  have hM0 : 𝒟.metric 0 = M := by rw [hM]
  obtain ⟨u, hA, hΦ⟩ := hd.2.1 z (by rw [hM0]; exact hz)
  have hlap := (@Fact.out SliceActionHypoelliptic _) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary B 𝒟 𝒮 hgeo 0 u
  refine ⟨𝒮.infinitesimalScale, 𝒮.infinitesimalAction 0 u, 𝒮.sliceOperator 0 u, hval.infinitesimalGauge_isAdmissible, hgeo.infinitesimalScale_isEquivalent, hlap.1, hlap.2.1, ?_, ?_⟩
  · intro ξ a x hx
    rw [(hd.2.2.2.2.2.2 u a x hx).2.2 ξ, hM0]
    exact infinitesimalGaugeAction_apply_congr (hA a hx) (hΦ a hx) EventuallyEq.rfl
  · intro w a x hx
    have h := congrArg (fun y => y.fst.fst) ((hd.2.2.2.2.2.2 u a x hx).2.1 w)
    simp only [WithLp.toLp_fst] at h
    rw [← h, deformationOperator_fst_fst, hM0]
    congr 2
    · exact divergence_apply_congr (adjointConnection_apply_congr (hA a hx)) EventuallyEq.rfl
    · rw [hΦ a hx]

end
end MonopoleEquations.BalancedGaugeFixing

namespace MonopoleEquations.BalancedGaugeFixing
open PlanarFieldEquations DeckPeriodicTubeSolutions
section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem surjective_of_injective_of_algebraicIndex_eq_zero {S : Type} [AddCommGroup S] [Module ℝ S] (P : S →ₗ[ℝ] S) (hP : Function.Injective P)
    (hfin : FiniteDimensional ℝ (S ⧸ LinearMap.range P)) (hind : InnerProductScale.algebraicIndex P = 0) : Function.Surjective P := by
  have hk : LinearMap.ker P = ⊥ := LinearMap.ker_eq_bot.mpr hP
  unfold InnerProductScale.algebraicIndex at hind
  rw [hk, finrank_bot] at hind
  have h0 : Module.finrank ℝ (S ⧸ LinearMap.range P) = 0 := by omega
  have hs : Subsingleton (S ⧸ LinearMap.range P) := Module.finrank_zero_iff.mp h0
  exact LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp hs)

theorem exists_gaugeAction_gaugeCondition_comp_surjective (M : CompatibleMetric B) {z : Configuration 𝒜 2 2 RepresentationSpace} (hz : M.IsSmoothConfiguration z) (hirr : M.HasTrivialStabilizer z) :
    ∃ (d : B.adjointCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections) (g : B.configCocycle.smoothSections →ₗ[ℝ] B.adjointCocycle.smoothSections),
      (∀ ξ a, ∀ x ∈ 𝒜.chartTarget a, (d ξ).1 a x = infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ.1 a) x) ∧
      (∀ w a, ∀ x ∈ 𝒜.chartTarget a, (g w).1 a x = balancedGaugeCondition (M.frame a) (z.toFields a) (w.1 a) x) ∧
      Function.Surjective (g ∘ₗ d) := by
  obtain ⟨σL, d, δ, hG, hco, hhyp, hind, hd, hδ⟩ := exists_deformationComplex_hasEllipticRegularity M hz
  obtain ⟨K, hK⟩ := exists_linearMap_eq_scaledMomentMap M hz
  have hg : ∀ w a, ∀ x ∈ 𝒜.chartTarget a, ((δ + K) w).1 a x = balancedGaugeCondition (M.frame a) (z.toFields a) (w.1 a) x := by
    intro w a x hx
    rw [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, Pi.add_apply, hδ w a x hx, hK w a x hx,
      balancedGaugeCondition_apply, zeroOrderGaugeFixing_apply]
    have e1 : potentialPart (z.toFields a) = z.potential a := rfl
    have e2 : potentialPart (w.1 a) = fun y => (w.1 a y).fst := rfl
    have e3 : (z.toFields a x).snd = z.matterField a x := rfl
    rw [e1, e2, e3]
    abel
  have hopen := (finiteAtlas_isAdmissible 𝒜).isOpen_chartTarget
  have hev : ∀ ξ : B.adjointCocycle.smoothSections, ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      (d ξ).1 a =ᶠ[𝓝 x] infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ.1 a) := fun ξ a x hx =>
    Filter.eventuallyEq_of_mem ((hopen a).mem_nhds hx) fun y hy => hd ξ a y hy
  have hinj : Function.Injective ((δ + K) ∘ₗ d) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ξ h0
    have h1 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, balancedGaugeCondition (M.frame a) (z.toFields a) (infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ.1 a)) x = 0 := by
      intro a x hx
      rw [← balancedGaugeCondition_apply_congr rfl (hev ξ a x hx), ← hg _ a x hx]
      simp only [LinearMap.comp_apply] at h0
      rw [h0]; rfl
    have h2 := infinitesimalGaugeAction_eq_zero_of_gaugeCondition M hz ξ.2.1 h1
    have h3 : ξ.1 = 0 := hirr.1 ξ.1 ξ.2 h2
    exact Subtype.ext h3
  have hKd : ∀ k, σL.IsBoundedLinear σL (k + 1) k (K ∘ₗ d) := by
    intro k
    have hdiff : IsZerothOrderDiffOp (K ∘ₗ d) := ⟨fun a x => zeroOrderGaugeFixingOrbit (z.matterField a x), fun a => contDiffOn_zeroOrderGaugeFixingOrbit (hz.isSmoothSection.1 a),
      fun ξ a x hx => by
        rw [LinearMap.comp_apply, hK _ a x hx, hd ξ a x hx, zeroOrderGaugeFixingOrbit_apply, zeroOrderGaugeFixing_apply, zeroOrderGaugeFixing_apply]; rfl⟩
    obtain ⟨C, hC⟩ := ((@Fact.out CoordinateScaleDifferentialBounds _) X 𝒜 GaugeAlgebra B.adjointCocycle (adjointCocycle_isOrthogonalCocycle B) GaugeAlgebra B.adjointCocycle (adjointCocycle_isOrthogonalCocycle B) σL σL hco hco
      (K ∘ₗ d) k).2.1 hdiff
    have hE := (@Fact.out ContinuousExtensionProperties _) B.adjointCocycle.smoothSections σL B.adjointCocycle.smoothSections σL (k + 1) k
    refine ⟨max C 0, fun w => ?_⟩
    have hn : 0 ≤ σL.levelNorm k w := by rw [← hE.1 w]; exact norm_nonneg _
    have hm : σL.levelNorm k w ≤ σL.levelNorm (k + 1) w := hE.2.2.2.2.1 w (Nat.le_succ k)
    calc σL.levelNorm k ((K ∘ₗ d) w) ≤ C * σL.levelNorm k w := hC w
      _ ≤ max C 0 * σL.levelNorm k w := mul_le_mul_of_nonneg_right (le_max_left _ _) hn
      _ ≤ max C 0 * σL.levelNorm (k + 1) w := mul_le_mul_of_nonneg_left hm (le_max_right _ _)
  obtain ⟨hyp', hind', -⟩ := (@Fact.out HypoellipticLowerOrderPerturbation _) B.adjointCocycle.smoothSections σL B.adjointCocycle.smoothSections σL 1 (δ ∘ₗ d) (K ∘ₗ d) hG hG hhyp hKd
  have hfin := ((@Fact.out HypoellipticConsequences _) B.adjointCocycle.smoothSections σL B.adjointCocycle.smoothSections σL (1 + 1) _ hG hG hyp').2.2.1
  have heq : (δ + K) ∘ₗ d = δ ∘ₗ d + K ∘ₗ d := LinearMap.add_comp _ _ _
  refine ⟨d, δ + K, hd, hg, ?_⟩
  rw [heq] at hinj ⊢
  exact surjective_of_injective_of_algebraicIndex_eq_zero _ hinj hfin (by rw [hind', hind])

end
end MonopoleEquations.BalancedGaugeFixing
