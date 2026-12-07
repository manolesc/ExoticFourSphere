import MonopoleEquations.ExponentialDecay.ConstantGaugeActionBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeTransformedComponentBounds
open PlanarFieldEquations

abbrev CoordinateJet : Type := CoordinateComponents × (ℂ →L[ℝ] CoordinateComponents)

def matterComponent (y : CoordinateJet) : MatterSpace := y.1.2.2.2.2

def starCLM : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · ext <;> simp
      · apply Complex.ext <;> simp }

theorem starCLM_apply (a : GaugeAmbientAlgebra 2 2) : starCLM a = star a := rfl

set_option synthInstance.maxHeartbeats 400000
instance instFiniteDimensionalRealCoordinateJet : FiniteDimensional ℝ CoordinateJet := Module.Finite.prod
set_option synthInstance.maxHeartbeats 400000
instance instProperSpaceCoordinateJet : ProperSpace CoordinateJet := FiniteDimensional.proper_real CoordinateJet
instance instContinuousSMulRealCoordinateJet : ContinuousSMul ℝ CoordinateJet := inferInstance

def gaugeTransformedComponents (k : MatterSpace → GaugeAmbientAlgebra 2 2) (y : CoordinateJet) : CoordinateComponents :=
  (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (k (matterComponent y) * InfinitesimalGaugeAlgebra.toGaugeAlgebra y.1.1 * star (k (matterComponent y))) -
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ k (matterComponent y) (y.2 1).2.2.2.2 * star (k (matterComponent y))),
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra (k (matterComponent y) * InfinitesimalGaugeAlgebra.toGaugeAlgebra y.1.2.1 * star (k (matterComponent y))) -
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ k (matterComponent y) (y.2 Complex.I).2.2.2.2 * star (k (matterComponent y))),
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra (k (matterComponent y) * InfinitesimalGaugeAlgebra.toGaugeAlgebra y.1.2.2.1 * star (k (matterComponent y))),
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra (k (matterComponent y) * InfinitesimalGaugeAlgebra.toGaugeAlgebra y.1.2.2.2.1 * star (k (matterComponent y))),
    bifundamentalDoubletFirstRep.groupAction (k (matterComponent y)) (matterComponent y))

theorem contDiff_matterComponent : ContDiff ℝ ∞ matterComponent := contDiff_fst.snd.snd.snd.snd

theorem contDiffOn_gaugeTransformedComponents (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {k : MatterSpace → GaugeAmbientAlgebra 2 2} {r : ℝ} (hk : ContDiffOn ℝ ∞ k (ball basePointSpinor r)) :
    ContDiffOn ℝ ∞ (gaugeTransformedComponents k) {y | matterComponent y ∈ ball basePointSpinor r} := by
  have hg : ContDiffOn ℝ ∞ (fun y => k (matterComponent y)) {y | matterComponent y ∈ ball basePointSpinor r} :=
    hk.comp contDiff_matterComponent.contDiffOn fun y hy => hy
  have hdk : ContDiffOn ℝ ∞ (fun y => fderiv ℝ k (matterComponent y)) {y | matterComponent y ∈ ball basePointSpinor r} :=
    (hk.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).comp contDiff_matterComponent.contDiffOn fun y hy => hy
  have hs : ContDiffOn ℝ ∞ (fun y => star (k (matterComponent y))) {y | matterComponent y ∈ ball basePointSpinor r} :=
    (starCLM.contDiff.comp_contDiffOn hg :)
  have hT : ∀ (f : CoordinateJet → GaugeAlgebra), ContDiff ℝ ∞ f → ContDiffOn ℝ ∞
      (fun y => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (k (matterComponent y) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (f y) * star (k (matterComponent y)))) {y | matterComponent y ∈ ball basePointSpinor r} :=
    fun f hf => InfinitesimalGaugeAlgebra.ofGaugeAlgebra.contDiff.comp_contDiffOn
      ((hg.mul (InfinitesimalGaugeAlgebra.toGaugeAlgebra.contDiff.comp hf).contDiffOn).mul hs)
  have hD : ∀ w : ℂ, ContDiffOn ℝ ∞
      (fun y : CoordinateJet => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ k (matterComponent y) (y.2 w).2.2.2.2 * star (k (matterComponent y))))
      {y | matterComponent y ∈ ball basePointSpinor r} := fun w =>
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra.contDiff.comp_contDiffOn
      ((hdk.clm_apply (contDiff_snd.clm_apply contDiff_const).snd.snd.snd.snd.contDiffOn).mul hs)
  have hA : ContDiffOn ℝ ∞ (fun y => bifundamentalDoubletFirstRep.groupAction (k (matterComponent y)) (matterComponent y)) {y | matterComponent y ∈ ball basePointSpinor r} :=
    (hV.contDiff_groupAction.comp_contDiffOn hg).clm_apply contDiff_matterComponent.contDiffOn
  exact ((hT _ contDiff_fst.fst).sub (hD 1)).prodMk (((hT _ contDiff_fst.snd.fst).sub (hD _)).prodMk
    ((hT _ contDiff_fst.snd.snd.fst).prodMk ((hT _ contDiff_fst.snd.snd.snd.fst).prodMk hA)))

theorem exists_bound_iteratedFDeriv_gaugeTransformedComponents (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {k : MatterSpace → GaugeAmbientAlgebra 2 2} {r r' : ℝ} (hk : ContDiffOn ℝ ∞ k (ball basePointSpinor r))
    (hr : r' < r) (i : ℕ) (K : ℝ) : ∃ C, ∀ y : CoordinateJet, ‖y‖ ≤ K → matterComponent y ∈ closedBall basePointSpinor r' →
      ‖iteratedFDeriv ℝ i (gaugeTransformedComponents k) y‖ ≤ C := by
  have hO : IsOpen {y : CoordinateJet | matterComponent y ∈ ball basePointSpinor r} := isOpen_ball.preimage contDiff_matterComponent.continuous
  have hS : IsCompact (closedBall (0 : CoordinateJet) K ∩ {y | matterComponent y ∈ closedBall basePointSpinor r'}) :=
    (isCompact_closedBall 0 K).inter_right (isClosed_closedBall.preimage contDiff_matterComponent.continuous)
  have hc : ContinuousOn (iteratedFDeriv ℝ i (gaugeTransformedComponents k)) {y | matterComponent y ∈ ball basePointSpinor r} :=
    ((contDiffOn_gaugeTransformedComponents hV hk).continuousOn_iteratedFDerivWithin (natCast_le_coe_top i) hO.uniqueDiffOn).congr
      fun y hy => (iteratedFDerivWithin_of_isOpen i hO hy).symm
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn
    (hc.mono fun y hy => closedBall_subset_ball hr hy.2)
  exact ⟨C, fun y h1 h2 => hC y ⟨mem_closedBall_zero_iff.2 h1, h2⟩⟩

end GaugeTransformedComponentBounds
end MonopoleEquations
