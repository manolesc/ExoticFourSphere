import MonopoleEquations.ThinTubeGluing.UnitarizingGaugeJetSpace
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace UnitarizingGaugeMap
open PlanarFieldEquations DeckPeriodicTubeSolutions UnitaryDeviationRemoval FrameJetLinearization

theorem contDiffOn_fieldGaugeTransform [Fact CoverCoordinateDeckProperties] {U : Set RealFourSpace} (hU : IsOpen U) {G : RealFourSpace → GaugeAmbientAlgebra 2 2} {P : RealFourSpace → FieldSpace}
    (hG : IsSmoothUnitaryOn G U) (hP : ContDiffOn ℝ ∞ P U) : ContDiffOn ℝ ∞ (fieldGaugeTransform branchedCoverMetric.orthonormalFrame G P) U := by
  have he : branchedCoverMetric.orthonormalFrame.IsSmoothOn U := ⟨hU, branchedCoverMetric_orthonormalFrame_isSmoothOn.contDiffOn.mono (subset_univ _), fun x _ => branchedCoverMetric_orthonormalFrame_isSmoothOn.isInvertible x (mem_univ _)⟩
  have hA : ContDiffOn ℝ ∞ (potentialPart P) U := (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hP
  have h1 := ((Fact.out : CurvatureGaugeCovariant) 2 2 branchedCoverMetric.orthonormalFrame U (potentialPart P) G he hA hG).1
  have h2 : ContDiffOn ℝ ∞ (fun x => bifundamentalDoubletFirstRep.groupAction (G x) (P x).snd) U :=
    (bifundamentalDoubletFirstRep_isQuaternionicUnitary.contDiff_groupAction.comp_contDiffOn hG.contDiffOn).clm_apply ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hP)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).symm.contDiff.comp_contDiffOn (h1.prodMk h2)

theorem abs_le_mesh_of_mem_fundamentalCell [Fact CoverCoordinateDeckProperties] (L : DeckLattice) : ∀ x ∈ L.fundamentalCell, |x 1| ≤ L.mesh ∧ |x 3| ≤ L.mesh :=
  ((coverCoordinateDeckProperties_holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) L).2.2.2.2.2.2.2.2.2

theorem lt_on_tube_of_isDeckInvariant_of_lt_on_box [Fact CoverCoordinateDeckProperties] [Fact EquivariantJetBoxComparison] {L : DeckLattice} {J : ℝ} (hmesh : L.mesh ≤ 1) {u : RealFourSpace → ℝ}
    (hu : IsDeckInvariant L J u) {B : ℝ} (hb : ∀ x ∈ box 4 (J - 1), u x < B) : ∀ x ∈ tube J, threeHalvesRadius x ≤ J - 1 → u x < B := by
  intro x hx hs
  have hP := ((Fact.out : EquivariantJetBoxComparison) ℝ L J (ContinuousLinearMap.id ℝ ℝ) (fun _ => (0 : ℝ)) (fun w => rfl)
    contDiffOn_const (fun x _ => ⟨rfl, rfl⟩) 0).2.2.2 u hu x hx
  obtain ⟨z, hz, hsz, huz⟩ := hP
  have hb' := abs_le_mesh_of_mem_fundamentalCell L z hz
  rw [← huz]
  exact hb z ⟨by linarith [hb'.1], by linarith [hb'.2], by rw [hsz]; exact hs⟩

theorem star_mul_mul_mem_ineffectiveKernel_of_mem [Fact CoverCoordinateDeckProperties] {a b m m' : GaugeAmbientAlgebra 2 2} (ha : a ∈ ineffectiveKernel) (hb : b ∈ ineffectiveKernel) (h : star m * m' ∈ ineffectiveKernel) :
    star (a * m) * (b * m') ∈ ineffectiveKernel := by
  have := defect_mul_left_mem_ineffectiveKernel (Z := 1) (W := 1) ha hb (by simpa using h)
  simpa using this

end UnitarizingGaugeMap
end MonopoleEquations
