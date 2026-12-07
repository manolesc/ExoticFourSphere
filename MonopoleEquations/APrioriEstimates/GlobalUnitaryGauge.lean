import MonopoleEquations.APrioriEstimates.CutoffGluedConfiguration
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace GlobalUnitaryGauge

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem isSmoothConfiguration_cutoffGluedConfiguration (hUG : LocalUnitaryGaugeExistsUnique) (hTC : ConnectionTransitionCovariance) (hTCo : TransitionGroupoidLaws) (hTE : FieldEquationTransitionCovariance) (hLP : InterpolatedPotentialIsConnection)
    (hSB : SeedAndUnitaryGaugeReduction) (hMA : HasSmoothOperations) (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) (hA : 𝒜.IsAdmissible) {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2}
    (hT : OrbitTubularNeighborhood δ₀ n) (S : ConformalStructureData B) {Ω : Set X} (hok : S.Admissible Ω) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c)
    {O : Set X} (hO : IsOpen O) (hOΩ : O ⊆ Ω) {α : Fin 𝒜.numCharts → GaugePotential 2 2} {φ : 𝒜.LocalFamily RepresentationSpace}
    (h : IsUnitaryGaugeOnCharts S c O δ₀ α φ) {χ : X → ℝ} (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport (fun p => 1 - χ p) ⊆ O) : S.metric.IsSmoothConfiguration (cutoffGluedConfiguration S c O α φ χ) := by
  have hsm := contDiffOn_gaugeTransformed S c O hV hT h
  refine ⟨(hMA S.metric firstRepCouplings hV).isConnection_add_of_isSmoothSection hc.isConnection ⟨fun a => contDiffOn_cutoffCorrection hA hO hχ hs (hsm a).2,
    fun a b => cutoffCorrection_eq_cocycle_apply _ χ fun x hx => (gaugeTransformed_eq_inChart hUG hTC hTCo hTE hLP hSB hV hA hT S hok hc hO hOΩ
      h a b hx).2⟩, fun a => (hc.isSmoothSection.1 a).add (contDiffOn_cutoffCorrection hA hO hχ hs (hsm a).1), ?_⟩
  intro a b x hx
  show c.matterField a x + cutoffCorrection O χ (gaugeTransformedMatterField S c O α φ) a x =
    B.positiveActionCocycle a b x (c.matterField b (𝒜.transition a b x) + cutoffCorrection O χ (gaugeTransformedMatterField S c O α φ) b (𝒜.transition a b x))
  rw [map_add, ← hc.isSmoothSection.2 a b x hx, ← cutoffCorrection_eq_cocycle_apply B.positiveActionCocycle χ (fun y hy => (gaugeTransformed_eq_inChart hUG hTC hTCo hTE hLP hSB
    hV hA hT S hok hc hO hOΩ h a b hy).1) x hx]

end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem isLocallyGaugeEquivalent_restrict_cutoffGluedConfiguration (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) (S : ConformalStructureData B)
    (c : Configuration 𝒜 2 2 RepresentationSpace) (O : Set X) {α : Fin 𝒜.numCharts → GaugePotential 2 2} {φ : 𝒜.LocalFamily RepresentationSpace}
    (h : IsUnitaryGaugeOnCharts S c O δ₀ α φ) (χ : X → ℝ) (a : Fin 𝒜.numCharts) :
    ((S.metric.localConfiguration (cutoffGluedConfiguration S c O α φ χ) a).restrict (𝒜.chartTargetOver O a)).IsLocallyGaugeEquivalent
      (fun y => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y + 𝒜.localize χ a y • α a y)
      fun y => firstRepBasePointAtOne + 𝒜.localize χ a y • φ a y := by
  intro y hy
  obtain ⟨r, hr, hsub, hU, heq⟩ := isUnitarySliceGaugeAt_localUnitaryGauge S c O h hy
  have hvg := isUnitarySliceGaugeAt_of_ball hsub hU heq
  refine ⟨r, hr, localUnitaryGauge S c O α φ a y, hsub, hU, fun z hz => ⟨?_, ?_⟩⟩
  · obtain ⟨-, e2⟩ := gaugeTransformed_eq_of_isUnitarySliceGaugeAt S c O hV hT h (hvg z hz)
    have hzU := hsub hz
    have hgu := hU.mem_unitary z hz
    have hd := gaugeTransform_sub (S.metric.frame a) (localUnitaryGauge S c O α φ a y)
      (fun x => c.potential a x + cutoffCorrection O χ (gaugeTransformedPotential S c O α φ) a x) (c.potential a) z
    rw [sub_eq_iff_eq_add] at hd
    show gaugeTransform (S.metric.frame a) (localUnitaryGauge S c O α φ a y) (fun x => c.potential a x + cutoffCorrection O χ (gaugeTransformedPotential S c O α φ) a x) z =
      seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) z + 𝒜.localize χ a z • α a z
    have hk : pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (localUnitaryGauge S c O α φ a y z)) (cutoffCorrection O χ (gaugeTransformedPotential S c O α φ) a z) =
        -((1 - 𝒜.localize χ a z) • α a z) := by
      rw [cutoffCorrection_of_mem hzU, map_neg, map_smul, e2, cotangentTensorMap_one_cotangentTensorMap,
        show InfinitesimalGaugeAlgebra.adjointAction (localUnitaryGauge S c O α φ a y z) ∘L InfinitesimalGaugeAlgebra.adjointAction (star (localUnitaryGauge S c O α φ a y z)) = 1 from
          adjointAction_mul_star_self hgu, cotangentTensorMap_one_one]
    rw [hd, (heq z hz).1, add_sub_cancel_left, hk, sub_smul, one_smul]
    abel
  · obtain ⟨e1, -⟩ := gaugeTransformed_eq_of_isUnitarySliceGaugeAt S c O hV hT h (hvg z hz)
    have hzU := hsub hz
    have hgu := hU.mem_unitary z hz
    show bifundamentalDoubletFirstRep.groupAction (localUnitaryGauge S c O α φ a y z) (c.matterField a z + cutoffCorrection O χ (gaugeTransformedMatterField S c O α φ) a z) =
      firstRepBasePointAtOne + 𝒜.localize χ a z • φ a z
    rw [map_add, (heq z hz).2, cutoffCorrection_of_mem hzU, map_neg, map_smul, e1, groupAction_groupAction_star hV hgu, sub_smul,
      one_smul]
    abel

end

end GlobalUnitaryGauge

open GlobalUnitaryGauge in
theorem globalUnitaryGauge_of_localUnitaryGauge [Fact LocalUnitaryGaugeExistsUnique] [Fact SeedAndUnitaryGaugeReduction] [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact FieldEquationTransitionCovariance]
    [Fact InterpolatedPotentialIsConnection] [Fact HasSmoothOperations] [Fact AtlasPropertiesHold] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : GlobalUnitaryGaugePatching := by
  have hAt := @Fact.out AtlasPropertiesHold _
  have hLP := @Fact.out InterpolatedPotentialIsConnection _
  have hMA := @Fact.out HasSmoothOperations _
  have hTC := @Fact.out ConnectionTransitionCovariance _
  have hTCo := @Fact.out TransitionGroupoidLaws _
  have hTE := @Fact.out FieldEquationTransitionCovariance _
  intro δ₀ n hT X _ _ _ _ _ _ _ 𝒜 B S Ω hok c O hc hO hOΩ hN
  have hA : 𝒜.IsAdmissible := hAt 𝒜
  have hUG : LocalUnitaryGaugeExistsUnique := Fact.out
  have hSB : SeedAndUnitaryGaugeReduction := Fact.out
  have hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary := Fact.out
  obtain ⟨α, φ, h⟩ := exists_isUnitaryGaugeOnCharts hUG hA hT S hok hc hO hN
  have hD : ∀ a, (restrictedLocalData S c (𝒜.chartTargetOver O a) a).IsSmooth := fun a => localData_wellFormed S hc (hA.isOpen_chartImage O hO a) inter_subset_left
  have hf : ∀ a, ContDiffOn ℝ ∞ (𝒜.localize S.conformalFactor a) (𝒜.chartTargetOver O a) := fun a =>
    ((hA.isSmooth_localize hok.contMDiff_conformalFactor) a).mono inter_subset_left
  refine ⟨α, φ, ⟨fun a => (h a).1, fun a x hx => ⟨(h a).2.1 x hx, ?_⟩, fun a => (h a).2.2,
    fun a b x hx => ?_⟩, ?_, ?_⟩
  · have hinv := (((hUG δ₀ n hT _ _ (hD a) (hf a)).2.2 _ _ (h a).2.2).2.2 x hx).1
    rw [← (hT.apply_seed_add_of_mem_normalSlice (φ a x) ((h a).1.mem_normalSlice x hx) ((h a).2.1 x hx)).2]
    exact hinv
  · have := eq_inChart_of_isUnitaryGaugeOnCharts hUG hTC hTCo hTE hLP hSB hV hA hT S hok hc hO hOΩ h a b x hx
    exact ⟨this.2, this.1⟩
  · intro lam hlam hsol a
    have hps := ((hUG δ₀ n hT _ _ (hD a) (hf a)).2.2 _ _ (h a).2.2).2.1 _ _ (hsol a)
    refine (hSB (S.metric.frame a) (𝒜.chartTargetOver O a) (𝒜.localize S.conformalFactor a) (h a).1.frame_isSmoothOn (h a).1.contDiffOn_f).2.2.2.2.2.2.2 δ₀ n
      (fun y => 1 * 𝒜.localize S.cutoff a y) (𝒜.localize lam a) (α a) (φ a) hT (h a).1 (fun x hx => ⟨(h a).2.1 x hx,
        ?_, (hlam _ hx.2).2⟩) hps
    show 1 * S.cutoff ((𝒜.chart a).symm x) = 1
    rw [(hlam _ hx.2).1, one_mul]
  · intro χ hχ hs
    exact ⟨cutoffGluedConfiguration S c O α φ χ, isSmoothConfiguration_cutoffGluedConfiguration hUG hTC hTCo hTE hLP hSB hMA hV hA hT
      S hok hc hO hOΩ h hχ hs, fun a x _ hx1 => ⟨by simp [cutoffGluedConfiguration, cutoffCorrection_eq_zero_of_localize_eq_one hx1],
        by simp [cutoffGluedConfiguration, cutoffCorrection_eq_zero_of_localize_eq_one hx1]⟩, isLocallyGaugeEquivalent_restrict_cutoffGluedConfiguration hV hT S c O h χ⟩

instance instFactGlobalUnitaryGauge
    [Fact LocalUnitaryGaugeExistsUnique] [Fact SeedAndUnitaryGaugeReduction] [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact FieldEquationTransitionCovariance]
    [Fact InterpolatedPotentialIsConnection] [Fact HasSmoothOperations] [Fact AtlasPropertiesHold] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : Fact GlobalUnitaryGaugePatching := ⟨globalUnitaryGauge_of_localUnitaryGauge⟩

end MonopoleEquations
