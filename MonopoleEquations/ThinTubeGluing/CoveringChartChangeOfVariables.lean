import MonopoleEquations.ThinTubeGluing.TubeChartPullback
import MonopoleEquations.ConnectionsAndCurvature.DisjointPieceVolume
import MonopoleEquations.ConnectionsAndCurvature.ChartMeasure
import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryConnectionNaturality
open scoped ContDiff Manifold Topology ENNReal NNReal
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace CoveringChangeOfVariables

theorem isOpen_tube (hC : CoverCoordinateDeckProperties) (r : ℝ) : IsOpen (tube r) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hTT, -⟩ := hC; exact (hTT r).1

theorem volumeDensity_orthonormalFrame_eq_and_pos (hC : CoverCoordinateDeckProperties) (x : RealFourSpace) : branchedCoverMetric.orthonormalFrame.volumeDensity x = branchedCoverMetric.volumeDensity (planeComplexCoord x) ∧ 0 < branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
  obtain ⟨-, hv, -⟩ := hC; exact hv x

theorem continuous_volumeDensity_complexCoord (hC : CoverCoordinateDeckProperties) : Continuous fun x => branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
  obtain ⟨-, -, h, -⟩ := hC; exact h

theorem continuous_threeHalvesRadius (hC : CoverCoordinateDeckProperties) : Continuous threeHalvesRadius := by
  obtain ⟨-, -, -, h, -⟩ := hC; exact h

theorem area_pos_and_deckTransform_fundamentalCell (hC : CoverCoordinateDeckProperties) (L : DeckLattice) : 0 < L.area ∧ (∀ x, L.deckTransform 0 0 x = x) ∧
    (∀ a b x, threeHalvesRadius (L.deckTransform a b x) = threeHalvesRadius x) ∧ (∀ x, ∃! p : ℤ × ℤ, L.deckTransform p.1 p.2 x ∈ L.fundamentalCell) ∧
    MeasurableSet L.fundamentalCell := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := hC
  obtain ⟨h1, -, h2, -, h3, -, -, h4, h5, -⟩ := hL L
  exact ⟨h1, h2, fun a b x => (h3 a b x).1, h4, h5⟩

theorem isInvertible_of_det_ne_zero {A : RealFourSpace →L[ℝ] RealFourSpace} (h : A.det ≠ 0) : A.IsInvertible :=
  ⟨(LinearMap.equivOfDetNeZero (A : RealFourSpace →ₗ[ℝ] RealFourSpace) h).toContinuousLinearEquiv, by ext; rfl⟩

open Classical in
def perturbationRadius (A : RealFourSpace →L[ℝ] RealFourSpace) : ℝ≥0 :=
  if h : A.IsInvertible then ‖((h.choose.symm : RealFourSpace ≃L[ℝ] RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace)‖₊⁻¹ / 2 else 1

theorem nnnorm_symm_ne_zero (A : RealFourSpace ≃L[ℝ] RealFourSpace) : ‖(A.symm : RealFourSpace →L[ℝ] RealFourSpace)‖₊ ≠ 0 := by
  intro h
  rw [nnnorm_eq_zero] at h
  have := congrArg (fun g : RealFourSpace →L[ℝ] RealFourSpace => g (A (EuclideanSpace.single 0 1))) h
  simp at this

theorem perturbationRadius_ne_zero (A : RealFourSpace →L[ℝ] RealFourSpace) : perturbationRadius A ≠ 0 := by
  unfold perturbationRadius; split_ifs with h
  · exact div_ne_zero (inv_ne_zero (nnnorm_symm_ne_zero _)) two_ne_zero
  · exact one_ne_zero

theorem injOn_of_approximatesLinearOn {f : RealFourSpace → RealFourSpace} {A : RealFourSpace →L[ℝ] RealFourSpace} {s : Set RealFourSpace} (hA : A.IsInvertible)
    (h : ApproximatesLinearOn f A s (perturbationRadius A)) : InjOn f s := by
  have hL := hA.choose_spec
  set L := hA.choose
  have h2 : ApproximatesLinearOn f (L : RealFourSpace →L[ℝ] RealFourSpace) s (perturbationRadius A) := by rw [hL]; exact h
  refine h2.injOn (Or.inr ?_)
  have hr : perturbationRadius A = ‖(L.symm : RealFourSpace →L[ℝ] RealFourSpace)‖₊⁻¹ / 2 := by unfold perturbationRadius; rw [dif_pos hA]
  rw [hr]
  exact NNReal.half_lt_self (inv_ne_zero (nnnorm_symm_ne_zero L))

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {M : CompatibleMetric B}
  {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem isOpen_tube_inter_preimage_chart_source (hC : CoverCoordinateDeckProperties) (b : Fin 𝒜.numCharts) : IsOpen (tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source) :=
  T.continuousOn_coveringMap.isOpen_inter_preimage (isOpen_tube hC ρ) (𝒜.chart b).open_source

theorem hasFDerivAt_chart_comp_coveringMap (hC : CoverCoordinateDeckProperties) (b : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source) :
    HasFDerivAt (𝒜.chart b ∘ T.coveringMap) (fderiv ℝ (𝒜.chart b ∘ T.coveringMap) x) x :=
  (((T.isLocalIsometry b).contDiffOn.differentiableOn (by simp)) x hx |>.differentiableAt
    ((isOpen_tube_inter_preimage_chart_source T hC b).mem_nhds hx)).hasFDerivAt

theorem volumeDensity_eq_abs_det_mul_frame_volumeDensity [Fact LocalIsometryNaturality] (hC : CoverCoordinateDeckProperties) (b : Fin 𝒜.numCharts) {x : RealFourSpace}
    (hx : x ∈ tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source) :
    branchedCoverMetric.volumeDensity (planeComplexCoord x) = |(fderiv ℝ (𝒜.chart b ∘ T.coveringMap) x).det| * (M.frame b).volumeDensity ((𝒜.chart b ∘ T.coveringMap) x) := by
  rw [← (volumeDensity_orthonormalFrame_eq_and_pos hC x).1]; exact (Fact.out : LocalIsometryNaturality).volumeDensity_eq (T.isLocalIsometry b) x hx

theorem isInvertible_fderiv_chart_comp_coveringMap [Fact LocalIsometryNaturality] (hC : CoverCoordinateDeckProperties) (b : Fin 𝒜.numCharts) {x : RealFourSpace}
    (hx : x ∈ tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source) : (fderiv ℝ (𝒜.chart b ∘ T.coveringMap) x).IsInvertible := by
  refine isInvertible_of_det_ne_zero fun h0 => ?_
  have h := volumeDensity_eq_abs_det_mul_frame_volumeDensity T hC b hx
  rw [h0, abs_zero, zero_mul] at h
  exact (volumeDensity_orthonormalFrame_eq_and_pos hC x).2.ne' h

theorem measurableSet_tube_inter_preimage [MeasurableSpace X] [BorelSpace X] (hC : CoverCoordinateDeckProperties) {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet (tube ρ ∩ T.coveringMap ⁻¹' S) := by
  have hW := isOpen_tube hC ρ
  have hc : Continuous (fun x : tube ρ => T.coveringMap x) := T.continuousOn_coveringMap.domRestrict
  have hm : MeasurableSet ((fun x : tube ρ => T.coveringMap x) ⁻¹' S) := hc.measurable hS
  have := MeasurableSet.subtype_image hW.measurableSet hm
  convert this using 1
  ext x
  constructor
  · rintro ⟨hx, hxS⟩; exact ⟨⟨x, hx⟩, hxS, rfl⟩
  · rintro ⟨⟨y, hy⟩, hyS, rfl⟩; exact ⟨hy, hyS⟩

end CoveringChangeOfVariables
end MonopoleEquations
