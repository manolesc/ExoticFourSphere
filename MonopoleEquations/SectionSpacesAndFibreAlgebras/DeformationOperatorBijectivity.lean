import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
import MonopoleEquations.SectionSpacesAndFibreAlgebras.CompletedLevelRelativeSign
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PerturbationFibreDerivative
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Set
noncomputable section
namespace MonopoleEquations
namespace LinearizationBundleIndex
open InnerProductScale

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜}

theorem bijective_of_algebraicIndex_eq_zero_of_injective {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    (T : S →ₗ[ℝ] S') (hfin : FiniteDimensional ℝ (S' ⧸ LinearMap.range T)) (h0 : algebraicIndex T = 0)
    (hinj : Function.Injective T) : Function.Bijective T := by
  refine ⟨hinj, ?_⟩
  have hk : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hq : Module.finrank ℝ (S' ⧸ LinearMap.range T) = 0 := by
    unfold algebraicIndex at h0; rw [hk, finrank_bot] at h0; omega
  have : Subsingleton (S' ⧸ LinearMap.range T) := Module.finrank_zero_iff.mp hq
  exact LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp this)

theorem algebraicIndex_eq_zero_of_bijective {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    (T : S →ₗ[ℝ] S') (hb : Function.Bijective T) : algebraicIndex T = 0 := by
  have hk : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.mpr hb.1
  have : Subsingleton (S' ⧸ LinearMap.range T) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hb.2)
  unfold algebraicIndex; rw [hk, finrank_bot, Module.finrank_zero_of_subsingleton]; simp

theorem deformationOperator_spec (hMk : LocalOperatorsExist) (hDR : ExistsOperatorsWithSymbols) (hCE : OperatorsWithSymbolElliptic) (hCP : BundlePairAxioms) (hCo : ExistsCoordinateScale) (hHS : HypoellipticConsequences)
    (hE : ContinuousExtensionProperties) (hR : RelativeSignCalculus) (hHA : HypoellipticLowerOrderPerturbation) (hCD : CoordinateScaleDifferentialBounds) (hKV : BundleCocyclesOrthogonal)
    (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (c : GaugeFactor r s → ℝ) (N : 𝒜.LocalFamily (V → EquationFibre r s V)) (hN : IsEquivariantPointwisePerturbation B (fun _ => N)) :
    ∀ cf, M.IsSmoothConfiguration cf → (∃ T, M.IsDeformationOperator c N cf T) ∧ (∀ T T', M.IsDeformationOperator c N cf T → M.IsDeformationOperator c N cf T' → T = T') ∧
    (∀ T, M.IsDeformationOperator c N cf T → IsFirstOrderWithSymbol M.frameGeometry B.deformationPair.symbol (κ := B.deformationPair.sourceCocycle) (κ' := B.deformationPair.targetCocycle) T ∧
      InnerProductScale.algebraicIndex T = B.deformationPair.index M.frameGeometry ∧
      (B.deformationPair.index M.frameGeometry = 0 → Function.Injective T → Function.Bijective T)) ∧
    (M.IsRegular c N cf → B.deformationPair.index M.frameGeometry = 0) ∧
    ∀ cf', M.IsSmoothConfiguration cf' → M.IsRegular c N cf → M.IsRegular c N cf' →
      ∀ (σ : InnerProductScale B.configCocycle.smoothSections) (σ' : InnerProductScale B.gaugeFixedEquationCocycle.smoothSections) (T T' : B.configCocycle.smoothSections →ₗ[ℝ] B.gaugeFixedEquationCocycle.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' →
        M.IsDeformationOperator c N cf T → M.IsDeformationOperator c N cf' T' →
        M.configurationRelativeSign c N cf cf' = relativeSign (σ.continuousExtension σ' (7 + 1) 7 T) (σ.continuousExtension σ' (7 + 1) 7 T') := by
  have hX : B.configCocycle.IsOrthogonalCocycle := (hKV X 𝒜 r s V P hP B).1
  have hDef : B.deformationPair.IsAnticommutingSymbol M.frameGeometry := (hCP X 𝒜 r s V P B M hP).2.1
  have hW : B.gaugeFixedEquationCocycle.IsOrthogonalCocycle := hDef.isOrthogonalCocycle_target
  have hex : ∀ cf, M.IsSmoothConfiguration cf → ∃ T, M.IsDeformationOperator c N cf T := by
    intro cf hcf
    obtain ⟨T0, hT0⟩ := ((hDR X 𝒜 r s V P B M hP).1 c cf hcf).1
    obtain ⟨K, hK⟩ := exists_linearMap_fibreDerivBundleMap_apply hMk hX hW hN hcf.isSmoothSection
    let T1 : B.configCocycle.smoothSections →ₗ[ℝ] B.gaugeFixedEquationCocycle.smoothSections := T0
    refine ⟨T1 - K, fun v a x hx => ?_⟩
    rw [LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply, Pi.sub_apply, hK v a x hx]
    exact congrArg (· - _) (hT0 v a x hx)
  have huniq : ∀ cf T T', M.IsDeformationOperator c N cf T → M.IsDeformationOperator c N cf T' → T = T' := by
    intro cf T T' h h'
    obtain ⟨h1, -⟩ := hMk X 𝒜 _ B.gaugeFixedEquationCocycle hW _ B.gaugeFixedEquationCocycle hW
    exact LinearMap.ext fun v => h1 _ _ fun a x hx => by rw [h v a x hx, h' v a x hx]
  have hrepd : ∀ cf, M.IsSmoothConfiguration cf → ∀ T, M.IsDeformationOperator c N cf T → ∃ B' : 𝒜.LocalFamily (ConfigurationFibre r s V →L[ℝ] GaugeFixedEquationFibre r s V),
      𝒜.IsSmooth B' ∧ ∀ u a, ∀ x ∈ 𝒜.chartTarget a,
        (T u).1 a x = ∑ i, B.deformationPair.symbol i ((M.frameGeometry.frame a).directionalDeriv i (u.1 a) x) + B' a x (u.1 a x) := by
    intro cf hcf T hT
    obtain ⟨T0, hT0⟩ := ((hDR X 𝒜 r s V P B M hP).1 c cf hcf).1
    obtain ⟨B0, hB0, hrep⟩ := ((hDR X 𝒜 r s V P B M hP).1 c cf hcf).2 T0 hT0
    refine ⟨fun a x => B0 a x - fibreDerivBundleMap N cf.matterField a x, fun a => (hB0 a).sub (isSmooth_fibreDerivBundleMap hN hcf.isSmoothSection a),
      fun u a x hx => ?_⟩
    rw [hT u a x hx, ← hT0 u a x hx, hrep u a x hx, ContinuousLinearMap.sub_apply, fibreDerivBundleMap_apply,
      add_sub_assoc]
  have hell : ∀ cf, M.IsSmoothConfiguration cf → ∀ T, M.IsDeformationOperator c N cf T →
      algebraicIndex T = B.deformationPair.index M.frameGeometry ∧ ∀ σ σ', IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → IsEllipticOrderOne σ σ' T := by
    intro cf hcf T hT
    obtain ⟨B', hB', hr⟩ := hrepd cf hcf T hT
    obtain ⟨h1, h2, -⟩ := (hCE X 𝒜 M.frameGeometry _ _ B.deformationPair hDef).2 T ⟨B', hB', hr⟩
    exact ⟨h1, h2⟩
  obtain ⟨σ0, hσ0, -⟩ := (hCo X 𝒜 _ B.configCocycle hX).1 M.frameGeometry
  obtain ⟨σ0', hσ0', -⟩ := (hCo X 𝒜 _ B.gaugeFixedEquationCocycle hW).1 M.frameGeometry
  intro cf hcf
  refine ⟨hex cf hcf, huniq cf, fun T hT => ?_, ?_, ?_⟩
  · obtain ⟨B', hB', hr⟩ := hrepd cf hcf T hT
    obtain ⟨hi, he⟩ := hell cf hcf T hT
    refine ⟨⟨B', hB', hr⟩, hi, fun h0 hinj => ?_⟩
    have hE0 := he σ0 σ0' hσ0 hσ0'
    exact bijective_of_algebraicIndex_eq_zero_of_injective T (hHS _ σ0 _ σ0' 1 T hE0.isAdmissible_left hE0.isAdmissible_right hE0.hasEllipticRegularity).2.2.1 (hi.trans h0) hinj
  · rintro ⟨T, hT, hb⟩
    rw [← (hell cf hcf T hT).1]; exact algebraicIndex_eq_zero_of_bijective T hb
  · intro cf' hcf' hreg hreg' σ σ' T T' hσ hσ' hT hT'
    have hbT : Function.Bijective T := by
      obtain ⟨T2, hT2, hb⟩ := hreg; rwa [huniq cf T T2 hT hT2]
    have hbT' : Function.Bijective T' := by
      obtain ⟨T2, hT2, hb⟩ := hreg'; rwa [huniq cf' T' T2 hT' hT2]
    have key : ∀ (τ : InnerProductScale B.configCocycle.smoothSections) (τ' : InnerProductScale B.gaugeFixedEquationCocycle.smoothSections), IsEquivalentToCoordinateNorm τ → IsEquivalentToCoordinateNorm τ' →
        relativeSign (τ.continuousExtension τ' (7 + 1) 7 T) (τ.continuousExtension τ' (7 + 1) 7 T') =
          relativeSign (σ.continuousExtension σ' (7 + 1) 7 T) (σ.continuousExtension σ' (7 + 1) 7 T') := by
      intro τ τ' hτ hτ'
      have e1 := (hell cf hcf T hT).2 σ σ' hσ hσ'
      have e2 := (hell cf' hcf' T' hT').2 σ σ' hσ hσ'
      obtain ⟨B1, hB1, hr1⟩ := hrepd cf hcf T hT
      obtain ⟨B2, hB2, hr2⟩ := hrepd cf' hcf' T' hT'
      have hd0 : IsZerothOrderDiffOp (T' - T) := ⟨fun a x => B2 a x - B1 a x, fun a => (hB2 a).sub (hB1 a),
        fun u a x hx => by
          rw [LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply, Pi.sub_apply, hr1 u a x hx,
            hr2 u a x hx, ContinuousLinearMap.sub_apply]
          abel⟩
      exact relativeSign_continuousExtension_eq_of_isEquivalent hE hR hHA hHS σ τ σ' τ' ((hCo X 𝒜 _ B.configCocycle hX).2 σ τ hσ hτ)
        ((hCo X 𝒜 _ B.gaugeFixedEquationCocycle hW).2 σ' τ' hσ' hτ') e1.isAdmissible_left e1.isAdmissible_right T T' e1.hasEllipticRegularity e2.hasEllipticRegularity
        (fun k => (hCD X 𝒜 _ B.configCocycle hX _ B.gaugeFixedEquationCocycle hW σ σ' hσ hσ' (T' - T) k).2.1 hd0) hbT hbT'
    unfold CompatibleMetric.configurationRelativeSign
    split_ifs with h
    · exact (h σ σ' T T' hσ hσ' hT hT').symm
    · push Not at h
      obtain ⟨τ, τ', T1, T1', hτ, hτ', hT1, hT1', hne⟩ := h
      rw [huniq cf T1 T hT1 hT, huniq cf' T1' T' hT1' hT', key τ τ' hτ hτ'] at hne
      revert hne; unfold relativeSign compactPerturbationSign; split_ifs <;> simp

end
end LinearizationBundleIndex

theorem deformationOperatorProperties_holds [Fact LocalOperatorsExist] [Fact ExistsOperatorsWithSymbols] [Fact OperatorsWithSymbolElliptic] [Fact BundlePairAxioms] [Fact ExistsCoordinateScale]
    [Fact HypoellipticConsequences] [Fact ContinuousExtensionProperties] [Fact RelativeSignCalculus] [Fact HypoellipticLowerOrderPerturbation] [Fact CoordinateScaleDifferentialBounds] [Fact BundleCocyclesOrthogonal] :
    DeformationOperatorProperties := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B M c N hN
  exact LinearizationBundleIndex.deformationOperator_spec (Fact.out : LocalOperatorsExist) (Fact.out : ExistsOperatorsWithSymbols) (Fact.out : OperatorsWithSymbolElliptic)
    (Fact.out : BundlePairAxioms) (Fact.out : ExistsCoordinateScale) (Fact.out : HypoellipticConsequences) (Fact.out : ContinuousExtensionProperties)
    (Fact.out : RelativeSignCalculus) (Fact.out : HypoellipticLowerOrderPerturbation) (Fact.out : CoordinateScaleDifferentialBounds) (Fact.out : BundleCocyclesOrthogonal) hP M c N hN

instance instFactThickenedRepresentationProperties
    [Fact LocalOperatorsExist] [Fact ExistsOperatorsWithSymbols] [Fact OperatorsWithSymbolElliptic] [Fact BundlePairAxioms] [Fact ExistsCoordinateScale] [Fact HypoellipticConsequences]
    [Fact ContinuousExtensionProperties] [Fact RelativeSignCalculus] [Fact HypoellipticLowerOrderPerturbation] [Fact CoordinateScaleDifferentialBounds] [Fact BundleCocyclesOrthogonal] : Fact DeformationOperatorProperties :=
  ⟨deformationOperatorProperties_holds⟩
end MonopoleEquations
