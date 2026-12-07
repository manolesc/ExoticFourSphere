import MonopoleEquations.APrioriEstimates.UnitaryGaugeInCharts
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace GlobalUnitaryGauge

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem norm_matterFieldInChart (hTE : FieldEquationTransitionCovariance) (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) {a b : Fin 𝒜.numCharts} (φ : RealFourSpace → RepresentationSpace) {z : RealFourSpace}
    (hz : z ∈ 𝒜.overlap a b) : ‖matterFieldInChart B a b φ z‖ = ‖φ (𝒜.transition a b z)‖ :=
  (hTE.norm_action_of_mem_unitary (P := bifundamentalDoubletFirstRep) hV (B.liftedTransition_mem_unitary a b z hz)).1 _

theorem isUnitaryGauge_inChart (hTC : ConnectionTransitionCovariance) (hTCo : TransitionGroupoidLaws) (hTE : FieldEquationTransitionCovariance) (hSB : SeedAndUnitaryGaugeReduction) (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) (hA : 𝒜.IsAdmissible)
    {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) (S : ConformalStructureData B) {Ω : Set X} (hok : S.Admissible Ω)
    {O : Set X} (hO : IsOpen O) (hOΩ : O ⊆ Ω) {a b : Fin 𝒜.numCharts} {αb : GaugePotential 2 2} {φb : RealFourSpace → RepresentationSpace}
    (hUGb : IsUnitaryGauge (S.metric.frame b) (𝒜.chartTargetOver O b) (𝒜.localize S.conformalFactor b) αb φb) :
    IsUnitaryGauge (S.metric.frame a) (𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) (𝒜.localize S.conformalFactor a) (potentialInChart B a b αb) (matterFieldInChart B a b φb) := by
  have hVo : IsOpen (𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) := (hA.isOpen_overlap a b).inter (hA.isOpen_chartImage O hO a)
  have hVa : 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a ⊆ 𝒜.chartTarget a := inter_subset_left.trans (hA.overlap_subset a b)
  have hVov : 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a ⊆ 𝒜.overlap a b := inter_subset_left
  have hmaps : MapsTo (𝒜.transition a b) (𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) (𝒜.chartTargetOver O b) := fun z hz => transition_mem_chartTargetOver hz.1 hz.2
  have hk : ContDiffOn ℝ ∞ (B.liftedTransition a b) (𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) := (B.contDiffOn_liftedTransition a b).mono hVov
  have hψ : ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) := (hA.contDiffOn_transition a b).mono hVov
  refine ⟨frame_smoothOn_mono (S.metric.frame_isSmoothOn a) hVo hVa, ((hA.isSmooth_localize hok.contMDiff_conformalFactor) a).mono hVa, ?_, ?_, ?_⟩
  · have T : IsTransition (S.metric.frame a) (𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) (S.metric.frame b) (𝒜.chartTargetOver O b) (𝒜.transition a b) (B.liftedTransition a b) :=
      isTransition_restrict (S.metric.isTransition a b) hVo hVov (hA.isOpen_chartImage O hO b) inter_subset_left hmaps
    have hseed := (hSB (S.metric.frame b) (𝒜.chartTargetOver O b) (𝒜.localize S.conformalFactor b) hUGb.frame_isSmoothOn hUGb.contDiffOn_f).2.2.2.1
    have h1 := hTC.contDiffOn_transitionPotential T (hseed.add hUGb.contDiffOn_potential)
    have h2 := hTC.contDiffOn_transitionPotential T hseed
    refine (h1.sub h2).congr fun z _ => ?_
    rw [hTCo.transitionPotential_sub, add_sub_cancel_left]
    rfl
  · have hq : ContDiffOn ℝ ∞ (fun z => bifundamentalDoubletFirstRep.quaternionMul (B.liftedTransition a b z).1) (𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) :=
      bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp_contDiffOn (contDiff_fst.comp_contDiffOn hk)
    have hact : ContDiffOn ℝ ∞ (fun z => bifundamentalDoubletFirstRep.groupAction (B.liftedTransition a b z).2.2) (𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) :=
      hV.contDiff_groupAction.comp_contDiffOn (contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn hk))
    have hφ : ContDiffOn ℝ ∞ (fun z => φb (𝒜.transition a b z)) (𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) :=
      hUGb.contDiffOn_spinor.comp hψ hmaps
    exact (hq.clm_comp hact).clm_apply hφ
  · intro z hz
    have hd := hok.hasDiagonalTransitions a b z hz.1
    have hp1 : ‖(B.liftedTransition a b z).1‖ = 1 := (hTE.norm_action_of_mem_unitary (P := bifundamentalDoubletFirstRep) hV (B.liftedTransition_mem_unitary a b z hz.1)).2.2.2.1
    have hN : NormalizesImagI (B.liftedTransition a b z).1 := hok.normalizesImagIOn a b z ⟨hz.1, hz.2.1, hOΩ hz.2.2⟩
    show bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b z) (φb (𝒜.transition a b z)) ∈ normalSlice
    rw [hd]
    exact (hT.diagonal_fixes_seed_and_slice _ hp1 hN).2.2.2 _ (hUGb.mem_normalSlice _ (hmaps hz))

def IsUnitaryGaugeOnCharts (S : ConformalStructureData B) (c : Configuration 𝒜 2 2 RepresentationSpace) (O : Set X) (δ₀ : ℝ) (α : Fin 𝒜.numCharts → GaugePotential 2 2)
    (φ : 𝒜.LocalFamily RepresentationSpace) : Prop := ∀ a, IsUnitaryGauge (S.metric.frame a) (𝒜.chartTargetOver O a) (𝒜.localize S.conformalFactor a) (α a) (φ a) ∧
  (∀ y ∈ 𝒜.chartTargetOver O a, ‖φ a y‖ < δ₀) ∧ (restrictedLocalData S c (𝒜.chartTargetOver O a) a).IsLocallyGaugeEquivalent
    (fun y => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y + α a y) fun y => firstRepBasePointAtOne + φ a y

theorem exists_isUnitaryGaugeOnCharts (hUG : LocalUnitaryGaugeExistsUnique) (hA : 𝒜.IsAdmissible) {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n)
    (S : ConformalStructureData B) {Ω : Set X} (hok : S.Admissible Ω) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) {O : Set X}
    (hO : IsOpen O) (hN : S.IsNearSeedOrbit c O δ₀) : ∃ α φ, IsUnitaryGaugeOnCharts S c O δ₀ α φ := by
  choose α φ h using fun a => (hUG δ₀ n hT (restrictedLocalData S c (𝒜.chartTargetOver O a) a) (𝒜.localize S.conformalFactor a)
    (localData_wellFormed S hc (hA.isOpen_chartImage O hO a) inter_subset_left)
    (((hA.isSmooth_localize hok.contMDiff_conformalFactor) a).mono inter_subset_left)).1 (fun y hy => hN a y hy)
  exact ⟨α, φ, h⟩

theorem eq_inChart_of_isUnitaryGaugeOnCharts (hUG : LocalUnitaryGaugeExistsUnique) (hTC : ConnectionTransitionCovariance) (hTCo : TransitionGroupoidLaws) (hTE : FieldEquationTransitionCovariance) (hLP : InterpolatedPotentialIsConnection)
    (hSB : SeedAndUnitaryGaugeReduction) (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) (hA : 𝒜.IsAdmissible) {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n)
    (S : ConformalStructureData B) {Ω : Set X} (hok : S.Admissible Ω) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) {O : Set X}
    (hO : IsOpen O) (hOΩ : O ⊆ Ω) {α : Fin 𝒜.numCharts → GaugePotential 2 2} {φ : 𝒜.LocalFamily RepresentationSpace}
    (h : IsUnitaryGaugeOnCharts S c O δ₀ α φ) (a b : Fin 𝒜.numCharts) : ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a,
    α a x = potentialInChart B a b (α b) x ∧ φ a x = matterFieldInChart B a b (φ b) x := by
  intro x hx
  have hVo : IsOpen (𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) := (hA.isOpen_overlap a b).inter (hA.isOpen_chartImage O hO a)
  have hVa : 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a ⊆ 𝒜.chartTarget a := inter_subset_left.trans (hA.overlap_subset a b)
  have hu := (hUG δ₀ n hT (restrictedLocalData S c (𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) a) (𝒜.localize S.conformalFactor a) (localData_wellFormed S hc hVo hVa)
    (((hA.isSmooth_localize hok.contMDiff_conformalFactor) a).mono hVa)).2.1 (α a) (φ a) (potentialInChart B a b (α b)) (matterFieldInChart B a b (φ b))
    (FrameGaugeCondition.mono (h a).1 hVo inter_subset_right) (isUnitaryGauge_inChart hTC hTCo hTE hSB hV hA hT S hok hO hOΩ (h b).1)
    (fun y hy => ⟨(h a).2.1 y hy.2, by
      rw [norm_matterFieldInChart hTE hV _ hy.1]; exact (h b).2.1 _ (transition_mem_chartTargetOver hy.1 hy.2)⟩)
    (isLocallyGaugeEquivalent_restrict (h a).2.2 hVo inter_subset_right)
    (isLocallyGaugeEquivalent_iff.2 fun y hy => by
      obtain ⟨g, hg⟩ := isLocallyGaugeEquivalent_iff.1 (h b).2.2 (𝒜.transition a b y) (transition_mem_chartTargetOver hy.1 hy.2)
      exact ⟨_, isUnitarySliceGaugeAt_conj_transition hTC hTCo hTE hLP hV hA hT S hok hc hO hOΩ hy hg⟩) x hx
  exact hu

end

end GlobalUnitaryGauge
end MonopoleEquations
