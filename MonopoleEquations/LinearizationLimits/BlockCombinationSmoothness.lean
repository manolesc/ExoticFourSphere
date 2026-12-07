import MonopoleEquations.LinearizationLimits.LinearizationDecomposition
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearizationConvergence

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem blockCombination_commute_quaternionMul_groupAction {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (k : Fin E.numBlocks → ℝ) :
    (∀ h, (∑ β, k β • E.blockProjection β) * P.quaternionMul h = P.quaternionMul h * ∑ β, k β • E.blockProjection β) ∧
    ∀ g, (∑ β, k β • E.blockProjection β) * P.groupAction g = P.groupAction g * ∑ β, k β • E.blockProjection β := by
  constructor
  · intro h
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, (hE.blocks.isEquivariantProjection β).2.2.1 h]
  · intro g
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, (hE.blocks.isEquivariantProjection β).2.2.2 g]

theorem spinGaugeAction_blockCombination_apply_comm {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (k : Fin E.numBlocks → ℝ) (t : SpinGaugeMonoid r s) (v : V) :
    P.positiveAction t ((∑ β, k β • E.blockProjection β) v) = (∑ β, k β • E.blockProjection β) (P.positiveAction t v) := by
  have h := blockCombination_commute_quaternionMul_groupAction hE k
  simp only [QuaternionicRepresentation.positiveAction]
  rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, mul_assoc, ← h.2, ← mul_assoc,
    ← h.1, mul_assoc]

theorem groupAction_blockCombination_apply_comm {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (k : Fin E.numBlocks → ℝ) (g : GaugeAmbientAlgebra r s) (v : V) :
    P.groupAction g ((∑ β, k β • E.blockProjection β) v) = (∑ β, k β • E.blockProjection β) (P.groupAction g v) := by
  rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, (blockCombination_commute_quaternionMul_groupAction hE k).2]

theorem blockProjection_eq_sum_single_smul {E : BlockWeightedExtension V} (β : Fin E.numBlocks) : E.blockProjection β = ∑ β', (Pi.single β 1 : Fin E.numBlocks → ℝ) β' • E.blockProjection β' := by
  simp [Pi.single_apply]
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem linearBundleMap_isAdmissible_of_hasSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') (o : LinearBundleMap 𝒜 r s V) (ho : o.IsAdmissible B) : o.IsAdmissible B' := by
  have key : ∀ ϖ : 𝒜.LocalFamily (SelfDualTensor ℝ), (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsSmoothSection ϖ → (B'.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsSmoothSection ϖ :=
    fun ϖ hs => ⟨hs.1, fun a b x hx => by rw [hs.2 a b x hx]; simp only [LiftedPrincipalBundle.selfDualCocycle, (h a b x hx).1]⟩
  cases o with
  | smulByFunction f => exact ho
  | imaginaryQuaternionMul ϖ => exact key ϖ ho
  | selfDualToScalar ϖ => exact key ϖ ho
  | scalarToSelfDual ϖ => exact key ϖ ho
  | couplingScale c => exact ho
  | blockProjection π => exact ho

theorem operatorWord_isAdmissible_of_hasSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') (w : OperatorWord 𝒜 r s V) (hw : w.IsAdmissible B) : w.IsAdmissible B' := by
  induction w with
  | field => exact hw
  | constant b => exact hw
  | applyMap o w ih => exact ⟨linearBundleMap_isAdmissible_of_hasSameSpinTransitions h o hw.1, ih hw.2⟩
  | momentMap w w' ih ih' => exact ⟨ih hw.1, ih' hw.2⟩
  | action w w' ih ih' => exact ⟨ih hw.1, ih' hw.2⟩

theorem thickening_isAdmissible_of_hasSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) : p.IsAdmissible B' :=
  ⟨hp.1, fun i => operatorWord_isAdmissible_of_hasSameSpinTransitions h _ (hp.2.1 i), hp.2.2⟩

theorem isConstantBundleMap_blockCombination {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (k : Fin E.numBlocks → ℝ) : B.positiveActionCocycle.IsConstantBundleMap B.positiveActionCocycle (∑ β, k β • E.blockProjection β) := by
  intro a b x _
  ext v
  simp only [ContinuousLinearMap.comp_apply, LiftedPrincipalBundle.positiveActionCocycle]
  exact spinGaugeAction_blockCombination_apply_comm hE k _ v

theorem associatedCocycles_valid [Fact StandardRepresentationsCompatible] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) : B.positiveActionCocycle.IsOrthogonalCocycle ∧ B.negativeActionCocycle.IsOrthogonalCocycle ∧
    (B.selfDualCocycle B.adjointCocycle).IsOrthogonalCocycle ∧ B.configCocycle.IsOrthogonalCocycle ∧ B.equationCocycle.IsOrthogonalCocycle ∧ B.positiveFieldCocycle.IsOrthogonalCocycle ∧ B.negativeFieldCocycle.IsOrthogonalCocycle ∧
    ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle).IsOrthogonalCocycle := by
  obtain ⟨hok, heq, -, hv⟩ := (@Fact.out StandardRepresentationsCompatible _) r s V X P 𝒜 B M hP
  obtain ⟨_, hSD, _, hP', hM', hWp, hWneg, hX, hY, hZ⟩ := hok
  obtain ⟨_, eSD, _, eP, eM, eWp, eWneg, eX, eY, eZ⟩ := heq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← eP]; exact hv V _ hP'
  · rw [← eM]; exact hv V _ hM'
  · rw [← eSD]; exact hv _ _ hSD
  · rw [← eX]; exact hv _ _ hX
  · rw [← eY]; exact hv _ _ hY
  · rw [← eWp]; exact hv _ _ hWp
  · rw [← eWneg]; exact hv _ _ hWneg
  · rw [← eZ]; exact hv _ _ hZ

variable [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus]

theorem isSmoothSection_blockCombination (M : CompatibleMetric B) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (k : Fin E.numBlocks → ℝ) {Φ : 𝒜.LocalFamily V}
    (hΦ : B.positiveActionCocycle.IsSmoothSection Φ) : B.positiveActionCocycle.IsSmoothSection fun a x => (∑ β, k β • E.blockProjection β) (Φ a x) :=
  ((@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle).isSmoothSection_map (isConstantBundleMap_blockCombination hE k) hΦ

theorem isSmoothSection_components_of_configCocycle (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {u : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu : B.configCocycle.IsSmoothSection u) :
    B.cotangentAdjointCocycle.IsSmoothSection (fun a x => (u a x).fst) ∧ B.positiveActionCocycle.IsSmoothSection fun a x => (u a x).snd :=
  (((@Fact.out DeformationOperatorGlobalProperties _) r s V X P 𝒜 B M hP).2.2.2.2.2.2.1 u).1 hu

theorem isSmoothSection_components_of_positiveFieldCocycle (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {u : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hu : B.positiveFieldCocycle.IsSmoothSection u) :
    B.positiveActionCocycle.IsSmoothSection (fun a x => (u a x).fst) ∧ B.adjointCocycle.IsSmoothSection (fun a x => (u a x).snd.fst) ∧
      (B.selfDualCocycle B.adjointCocycle).IsSmoothSection fun a x => (u a x).snd.snd :=
  (((@Fact.out DeformationOperatorGlobalProperties _) r s V X P 𝒜 B M hP).2.2.2.2.1 u).1 hu

theorem isSmoothSection_equationCocycle_of_components (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {u : 𝒜.LocalFamily (EquationFibre r s V)}
    (h1 : (B.selfDualCocycle B.adjointCocycle).IsSmoothSection (fun a x => (u a x).fst)) (h2 : B.negativeActionCocycle.IsSmoothSection fun a x => (u a x).snd) :
    B.equationCocycle.IsSmoothSection u :=
  (((@Fact.out DeformationOperatorGlobalProperties _) r s V X P 𝒜 B M hP).2.2.2.2.2.2.2.1 u).2 ⟨h1, h2⟩

theorem isSmoothSection_equationLinearizationLocal (hP : P.IsQuaternionicUnitary) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (M : CompatibleMetric B) {c : Configuration 𝒜 r s V} (τ : GaugeFactor r s → ℝ)
    (hc : M.IsSmoothConfiguration c) {u : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu : B.configCocycle.IsSmoothSection u) {ξ1 : 𝒜.LocalFamily V} (hξ : B.negativeActionCocycle.IsSmoothSection ξ1) :
    B.equationCocycle.IsSmoothSection (equationLinearizationLocal E M c τ u ξ1) := by
  have hA := (@Fact.out HasSmoothOperations _) M (0 : GaugeFactor r s → ℝ) hP
  have hA' := (@Fact.out HasSmoothOperations _) M τ hP
  have hdef := hA.isSmoothSection_deformationOperator hc hu
  have hC1 := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)) B.negativeActionCocycle
  have hC2 := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.adjointCocycle (B.selfDualCocycle B.adjointCocycle)
  have hCS := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (B.selfDualCocycle B.adjointCocycle) (B.selfDualCocycle B.adjointCocycle)
  have hCM := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.negativeActionCocycle B.negativeActionCocycle
  have hZ1 := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle) (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle))
  have hZ2 := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle) B.negativeActionCocycle
  have hZ3 := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)) (B.selfDualCocycle B.adjointCocycle)
  have hfs := hZ3.isSmoothSection_map hC2.hom_orthogonalSumSnd (hZ1.isSmoothSection_map hC1.hom_orthogonalSumFst hdef)
  have hsn := hZ2.isSmoothSection_map hC1.hom_orthogonalSumSnd hdef
  have hv := (isSmoothSection_components_of_configCocycle hP M hu).2
  have hwv := isSmoothSection_blockCombination M hE (E.blockWeight (E.blockSqNorms M c)) hv
  have hwΦ := isSmoothSection_blockCombination M hE (E.blockWeight (E.blockSqNorms M c)) hc.isSmoothSection
  have ht1 := hCS.isSmoothSection_add (hA'.isSmoothSection_scaledMomentMap hwv hc.isSmoothSection) (hA'.isSmoothSection_scaledMomentMap hwΦ hv)
  refine isSmoothSection_equationCocycle_of_components hP M (hCS.isSmoothSection_congr (hCS.isSmoothSection_sub hfs ht1) fun a x _ => ?_) (hCM.isSmoothSection_congr (hCM.isSmoothSection_sub hsn hξ) fun a x _ => ?_)
  · simp only [equationLinearizationLocal, symmScaledMomentMap, BlockWeightedExtension.weightOperator, orthogonalSumMk_fst]; rfl
  · simp only [equationLinearizationLocal, orthogonalSumMk_snd]; rfl

theorem isSmoothSection_equationWeightTerm [Fact WordValuesAreSections] (hP : P.IsQuaternionicUnitary) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) (hE : p.extension.IsAdmissible P) (M : CompatibleMetric B)
    {c : Configuration 𝒜 r s V} (τ : GaugeFactor r s → ℝ) (hc : M.IsSmoothConfigurationSection c) (u : 𝒜.LocalFamily (ConfigurationFibre r s V)) (γ2 : StandardInnerSpace p.numWords) :
    B.equationCocycle.IsSmoothSection (equationLinearizationWeightWord p M c τ u γ2) := by
  have hA' := (@Fact.out HasSmoothOperations _) M τ hP
  have hCS := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (B.selfDualCocycle B.adjointCocycle) (B.selfDualCocycle B.adjointCocycle)
  have hCM := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.negativeActionCocycle B.negativeActionCocycle
  have hU := ((@Fact.out WordValuesAreSections _) r s V X P 𝒜 B M hP p.shift c hp.1 hc).2 p rfl hp γ2
  have hUs := (isSmoothSection_components_of_positiveFieldCocycle hP M hU.1).2.2
  have hw := isSmoothSection_blockCombination M hE (fun β => fderiv ℝ p.extension.blockWeight (p.extension.blockSqNorms M c) (p.extension.blockSqNormsDeriv M c u) β) hc.1.isSmoothSection
  refine isSmoothSection_equationCocycle_of_components hP M (hCS.isSmoothSection_congr (hCS.isSmoothSection_add (hA'.isSmoothSection_scaledMomentMap hw hc.1.isSmoothSection) hUs) fun a x _ => ?_)
    (hCM.isSmoothSection_congr hCM.isSmoothSection_zero fun a x _ => ?_)
  · simp only [equationLinearizationWeightWord, BlockWeightedExtension.weightDeriv, orthogonalSumMk_fst]
  · simp only [equationLinearizationWeightWord, orthogonalSumMk_snd]; rfl

theorem isSmoothSection_equationRemainder [Fact LinearizationMapsSections] (hP : P.IsQuaternionicUnitary) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) (hE : p.extension.IsAdmissible P) (M : CompatibleMetric B)
    (z : StabilizedConfiguration 𝒜 r s V p.numWords) (τ : GaugeFactor r s → ℝ) (hc : M.IsSmoothConfigurationSection z.configuration) {u : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu : u ∈ B.configCocycle.smoothSections)
    (γ : StandardInnerSpace p.numWords) : B.equationCocycle.IsSmoothSection (equationLinearizationRemainder p M z.configuration γ u) := by
  have hCS := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (B.selfDualCocycle B.adjointCocycle) (B.selfDualCocycle B.adjointCocycle)
  have hCM := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.negativeActionCocycle B.negativeActionCocycle
  have hL := ((@Fact.out LinearizationMapsSections _) r s V X P 𝒜 B M hP p z τ hp hE hc).2 u hu (0, 0, 0) B.negativeActionCocycle.smoothSections.zero_mem
  have hUs := (isSmoothSection_components_of_positiveFieldCocycle hP M (hL.2.2.1 γ).1).2.2
  refine isSmoothSection_equationCocycle_of_components hP M (hCS.isSmoothSection_congr hUs fun a x _ => ?_) (hCM.isSmoothSection_congr hCM.isSmoothSection_zero fun a x _ => ?_)
  · simp only [equationLinearizationRemainder, orthogonalSumMk_fst]
  · simp only [equationLinearizationRemainder, orthogonalSumMk_snd]; rfl

theorem isSmoothSection_spinorLinearizationPrincipal [Fact WordValuesAreSections] (hP : P.IsQuaternionicUnitary) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) (M : CompatibleMetric B)
    {c : Configuration 𝒜 r s V} (hc : M.IsSmoothConfigurationSection c) {ξ : ThickenedTargetSpace 𝒜 V p.numWords} (hξ : B.negativeActionCocycle.IsSmoothSection ξ.1) : B.positiveActionCocycle.IsSmoothSection (spinorLinearizationPrincipal p M c ξ) := by
  have hA := (@Fact.out HasSmoothOperations _) M (0 : GaugeFactor r s → ℝ) hP
  have hCP := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle
  have hU := ((@Fact.out WordValuesAreSections _) r s V X P 𝒜 B M hP p.shift c hp.1 hc).2 p rfl hp ξ.2.1
  exact hCP.isSmoothSection_congr (hCP.isSmoothSection_sub (hA.isSmoothSection_chiralSpinorDeriv hc.1.isConnection hξ) (isSmoothSection_components_of_positiveFieldCocycle hP M hU.1).1) fun a x _ => rfl

end

end LinearizationConvergence
end MonopoleEquations
