import MonopoleEquations.APrioriEstimates.ChartLiftOverlap
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.QuasiChartPullback
open MonopoleEquations LeftRightQuaternionMul

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {p : X}

def localDatumAt [Fact SpinCoverLiftProperties] [Fact LocalIsometryNaturality] (Q : IsometricBallChart S.metric.frameGeometry Ω p) {x : RealFourSpace} (hx : x ∈ ball (0 : RealFourSpace) 1) :
    LocalChartLift Q := Classical.choose (exists_localChartLift_mem_domain Q hx (𝒜.chartIndex (Q.map x)) (𝒜.exists_mem_chart_source (Q.map x)).choose_spec)

theorem mem_domain_localChartLiftAt [Fact SpinCoverLiftProperties] [Fact LocalIsometryNaturality] (Q : IsometricBallChart S.metric.frameGeometry Ω p) {x : RealFourSpace}
    (hx : x ∈ ball (0 : RealFourSpace) 1) : x ∈ (localDatumAt Q hx).domain :=
  (Classical.choose_spec (exists_localChartLift_mem_domain Q hx (𝒜.chartIndex (Q.map x)) (𝒜.exists_mem_chart_source (Q.map x)).choose_spec)).2

open Classical in
def pulledBackConfiguration [Fact SpinCoverLiftProperties] [Fact LocalIsometryNaturality] (Q : IsometricBallChart S.metric.frameGeometry Ω p) (c : Configuration 𝒜 2 2 RepresentationSpace) : LocalConfiguration 2 2 RepresentationSpace :=
  ⟨ball 0 1, Q.frame, fun x => if hx : x ∈ ball (0 : RealFourSpace) 1 then (localDatumAt Q hx).pulledPotential c x else 0,
    fun x => if hx : x ∈ ball (0 : RealFourSpace) 1 then (localDatumAt Q hx).pulledMatterField c x else 0⟩

variable [Fact SpinCoverLiftProperties] [Fact LocalIsometryNaturality] {Q : IsometricBallChart S.metric.frameGeometry Ω p}

theorem pulledBackConfiguration_eq_of_mem_domain [Fact LeftRightMulIsDoubleCover] [Fact TransitionGroupoidLaws] (hB : B.HasDiagonalTransitions) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c)
    (L : LocalChartLift Q) {y : RealFourSpace} (hy : y ∈ L.domain) : (pulledBackConfiguration Q c).potential y = L.pulledPotential c y ∧ (pulledBackConfiguration Q c).spinor y = L.pulledMatterField c y := by
  have hyb : y ∈ ball (0 : RealFourSpace) 1 := (L.domain_subset hy).1
  have := pulledFields_eq_of_mem_inter hB hc (localDatumAt Q hyb) L ⟨mem_domain_localChartLiftAt Q hyb, hy⟩
  simp only [pulledBackConfiguration, dif_pos hyb]
  exact ⟨this.1.symm, this.2.symm⟩

theorem contDiffOn_pulledPotential [Fact ConnectionTransitionCovariance] {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) (L : LocalChartLift Q) :
    ContDiffOn ℝ ∞ (L.pulledPotential c) L.domain :=
  (Fact.out : ConnectionTransitionCovariance).contDiffOn_transitionPotential L.isTransition (hc.isConnection.smooth L.chartIndex)

theorem contDiffOn_pulledMatterField {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) (L : LocalChartLift Q) :
    ContDiffOn ℝ ∞ (L.pulledMatterField c) L.domain := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have h1 : ContDiffOn ℝ ∞ (fun y => bifundamentalDoubletFirstRep.quaternionMul (L.lift y).1) L.domain :=
    bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp_contDiffOn (contDiff_fst.comp_contDiffOn L.isTransition.contDiffOn)
  have h2 : ContDiffOn ℝ ∞ (fun y => bifundamentalDoubletFirstRep.groupAction (L.lift y).2.2) L.domain :=
    hV.contDiff_groupAction.comp_contDiffOn (contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn L.isTransition.contDiffOn))
  have h3 : ContDiffOn ℝ ∞ (fun y => c.matterField L.chartIndex (𝒜.chart L.chartIndex (Q.map y))) L.domain :=
    (hc.isSmoothSection.1 L.chartIndex).comp L.isTransition.isLocalIsometry.contDiffOn L.isTransition.isLocalIsometry.mapsTo
  exact (h1.mul h2).clm_apply h3

theorem pulledBackConfiguration_isValid [Fact LeftRightMulIsDoubleCover] [Fact TransitionGroupoidLaws] [Fact ConnectionTransitionCovariance] (hB : B.HasDiagonalTransitions) {c : Configuration 𝒜 2 2 RepresentationSpace}
    (hc : S.metric.IsSmoothConfiguration c) : (pulledBackConfiguration Q c).IsSmooth := by
  refine ⟨Q.frame_isSmoothOn, contDiffOn_of_locally_contDiffOn fun x hx => ?_,
    contDiffOn_of_locally_contDiffOn fun x hx => ?_⟩
  · refine ⟨(localDatumAt Q hx).domain, (localDatumAt Q hx).isOpen_domain, mem_domain_localChartLiftAt Q hx, ?_⟩
    exact ((contDiffOn_pulledPotential hc _).congr fun y hy => (pulledBackConfiguration_eq_of_mem_domain hB hc _ hy).1).mono inter_subset_right
  · refine ⟨(localDatumAt Q hx).domain, (localDatumAt Q hx).isOpen_domain, mem_domain_localChartLiftAt Q hx, ?_⟩
    exact ((contDiffOn_pulledMatterField hc _).congr fun y hy => (pulledBackConfiguration_eq_of_mem_domain hB hc _ hy).2).mono inter_subset_right

theorem comp_map_apply_eq_localize (L : LocalChartLift Q) (u : X → ℝ) {y : RealFourSpace} (hy : y ∈ L.domain) :
    (u ∘ Q.map) y = 𝒜.localize u L.chartIndex ((𝒜.chart L.chartIndex ∘ Q.map) y) := by
  simp only [FiniteAtlas.localize, Function.comp_apply, (𝒜.chart L.chartIndex).left_inv (L.domain_subset hy).2]

theorem contDiffOn_comp_map_of_contMDiff (hsm : ∀ u : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u → 𝒜.IsSmooth (𝒜.localize u))
    (u : X → ℝ) (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u) : ContDiffOn ℝ ∞ (u ∘ Q.map) (ball 0 1) := by
  refine contDiffOn_of_locally_contDiffOn fun x hx => ⟨(localDatumAt Q hx).domain, (localDatumAt Q hx).isOpen_domain, mem_domain_localChartLiftAt Q hx, ?_⟩
  refine (((hsm u hu) (localDatumAt Q hx).chartIndex).comp (localDatumAt Q hx).isTransition.isLocalIsometry.contDiffOn (localDatumAt Q hx).isTransition.isLocalIsometry.mapsTo).congr
    (fun y hy => comp_map_apply_eq_localize _ u hy) |>.mono inter_subset_right

end
end MonopoleEquations.QuasiChartPullback
