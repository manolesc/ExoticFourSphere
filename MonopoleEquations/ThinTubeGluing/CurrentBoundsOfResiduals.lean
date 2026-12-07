import MonopoleEquations.ThinTubeGluing.LinearizedEquationResiduals
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace CurrentPairingInequality
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem contDiffOn_potentialPart {U : Set RealFourSpace} {f : RealFourSpace → FieldSpace} (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (potentialPart f) U :=
  (orthogonalSumFst (CotangentTensor RankTwoGaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hf

theorem contDiffOn_spinorPart {U : Set RealFourSpace} {f : RealFourSpace → FieldSpace} (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (spinorPart f) U :=
  (orthogonalSumSnd (CotangentTensor RankTwoGaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hf

theorem matterCurrent_basePoint_eq_symbolPairingCurrent (u : FieldSpace) : matterCurrent firstRepBasePointAtOne u = symbolPairingCurrent u.fst u.snd := rfl

theorem current_bounds_of_residuals_le (hA : FrameChangeActionProperties) {m K D θ : ℝ} (hm : 0 < m) (hK : 0 < K) (hθ : 0 ≤ θ)
    (hs : K * (2 * D + 1) * θ ≤ m / 2) (hPR : CurrentPairingBound m K) {e : Frame} {B : Set RealFourSpace} {f lam : RealFourSpace → ℝ}
    (heB : e.IsSmoothOn B) (hfB : ContDiffOn ℝ ∞ f B) {c₀ v u : RealFourSpace → FieldSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2}
    (hgB : IsSmoothUnitaryOn g B) (hsd : ∀ y ∈ B, bifundamentalDoubletFirstRep.groupAction (g y) (c₀ y).snd = firstRepBasePointAtOne)
    (hslc : ∀ y ∈ B, IsSlice (c₀ y).snd (v y).snd) (hus : ContDiffOn ℝ ∞ u B)
    (hu : ∀ y ∈ B, u y = fieldSymmetryAction (1, 1, g y) (v y)) {x : RealFourSpace} (hxB : x ∈ B) (hl : 1 ≤ lam x)
    (her : ‖quarterComplexGradient e f x‖ + ‖e.connectionFormJKPart x‖ ≤ θ * lam x)
    (h1 : ‖principalSymbol bifundamentalDoubletFirstRep.symbol (seedCovariantDeriv e f (spinorPart u) x) + gammaMulPotential (u x).fst firstRepBasePointAtOne‖ * ‖(u x).fst‖ ≤
      θ * D * (‖(u x).fst‖ ^ 2 + lam x ^ 2 * ‖(u x).snd‖ ^ 2))
    (h2 : ‖(codiffSelfDualOperator e (adjointConnection (seedPotential e f)) (potentialPart u) x).snd - (2 * lam x ^ 2) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne (u x).snd‖ *
      ‖(u x).snd‖ ≤ θ * D * (‖(u x).fst‖ ^ 2 + lam x ^ 2 * ‖(u x).snd‖ ^ 2)) :
    EqOn (fun y => matterCurrent (c₀ y).snd (v y)) (fun y => symbolPairingCurrent (u y).fst (u y).snd) B ∧
    ContDiffOn ℝ ∞ (fun y => symbolPairingCurrent (u y).fst (u y).snd) B ∧
    ‖symbolPairingCurrent (u x).fst (u x).snd‖ ≤ K * ‖(v x).fst‖ * ‖(v x).snd‖ ∧
    m / 2 * ‖v x‖ ^ 2 ≤ -divergence e (0 : Connection ℝ) (fun y => symbolPairingCurrent (u y).fst (u y).snd) x := by
  have hsl : ∀ y ∈ B, (u y).snd ∈ normalSlice := fun y hy => by
    have := isSlice_groupAction (hgB.mem_unitary y hy) _ _ (hslc y hy)
    rw [hsd y hy] at this
    rw [hu y hy, fieldSymmetryAction_one_one_snd]; exact this
  have hUG : IsUnitaryGauge e B f (potentialPart u) (spinorPart u) := ⟨heB, hfB, contDiffOn_potentialPart hus, contDiffOn_spinorPart hus, hsl⟩
  obtain ⟨hcd, hb, hmain⟩ := pointwise_current_pairing_of_residual_bounds hm hK hθ hs hPR e B f lam u hUG x hxB hl her h1 h2
  have hgx := hgB.mem_unitary x hxB
  have n1 : ‖(u x).fst‖ = ‖(v x).fst‖ := by rw [hu x hxB]; exact norm_fieldSymmetryAction_fst hA hgx _
  have n2 : ‖(u x).snd‖ = ‖(v x).snd‖ := by rw [hu x hxB]; exact norm_fieldSymmetryAction_snd hgx _
  refine ⟨fun y hy => ?_, hcd, by rw [← n1, ← n2]; exact hb, ?_⟩
  · show matterCurrent (c₀ y).snd (v y) = symbolPairingCurrent (u y).fst (u y).snd
    rw [← matterCurrent_groupAction (hgB.mem_unitary y hy), hsd y hy, ← hu y hy]; rfl
  · rw [WithLp.prod_norm_sq_eq_of_L2, ← n1, ← n2]; exact hmain

end CurrentPairingInequality
end MonopoleEquations
