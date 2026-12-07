import MonopoleEquations.RoundFourSphere.QuaternionCoordinates
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SimilarityTransformedPotential
variable {r s : ℕ}

structure IsSmallSmoothPath (c : ℝ → RealFourSpace) (q : ℝ → ℍ) : Prop where
  contDiff_translation : ContDiff ℝ ∞ c
  contDiff_quaternion : ContDiff ℝ ∞ q
  norm_lt_quarter : ∀ t, ‖c t‖ < 1 / 4 ∧ ‖q t - 1‖ < 1 / 4

def pathAffineMap (c : ℝ → RealFourSpace) (q : ℝ → ℍ) (z : ℝ × RealFourSpace) : RealFourSpace := quaternionAffineMap (c z.1) (q z.1) z.2
def segmentTransport (v : TwoChartConnection r s) (c : ℝ → RealFourSpace) (q : ℝ → ℍ) (z : ℝ × RealFourSpace) : GaugeAmbientAlgebra r s := segmentParallelTransport v.potential (pathAffineMap c q z) z.2
def transformedPotential (v : TwoChartConnection r s) (c : ℝ → RealFourSpace) (q : ℝ → ℍ) (t : ℝ) : GaugePotential r s :=
  gaugeTransform Frame.flat (fun y => segmentTransport v c q (t, y)) (pullbackSimilarity v.potential (c t) (q t))
def segmentDenominator (c : ℝ → RealFourSpace) (q : ℝ → ℍ) (p : ℝ × ℝ × RealFourSpace) : ℍ :=
  p.1 • (1 : ℍ) + (1 - p.1) • q p.2.1 - ((1 - p.1) • toQuaternion (c p.2.1)) * toQuaternion p.2.2
def inversionChartSegment (c : ℝ → RealFourSpace) (q : ℝ → ℍ) (p : ℝ × ℝ × RealFourSpace) : RealFourSpace := ofQuaternion (toQuaternion p.2.2 * (segmentDenominator c q p)⁻¹)
def segmentPotentialIntegrand (v : TwoChartConnection r s) (c : ℝ → RealFourSpace) (q : ℝ → ℍ) (p : ℝ × ℝ × RealFourSpace) : InfinitesimalGaugeAlgebra r s :=
  contract (deriv (fun τ => inversionChartSegment c q (τ, p.2)) p.1) (v.potentialAtInfinity (inversionChartSegment c q p))
def inversionChartTransport (v : TwoChartConnection r s) (c : ℝ → RealFourSpace) (q : ℝ → ℍ) (x : ℝ × RealFourSpace) : GaugeAmbientAlgebra r s := parallelTransport fun τ => segmentPotentialIntegrand v c q (τ, x)
def inversionChartEndpoint (c : ℝ → RealFourSpace) (q : ℝ → ℍ) (z : ℝ × RealFourSpace) : RealFourSpace := inversionChartSegment c q (0, z)
def transformedPotentialAtInfinityOrigin (v : TwoChartConnection r s) (c : ℝ → RealFourSpace) (q : ℝ → ℍ) (t : ℝ) : GaugePotential r s :=
  gaugeTransform Frame.flat (fun w => inversionChartTransport v c q (t, w))
    (pullbackPotential v.potentialAtInfinity (fun w => inversionChartEndpoint c q (t, w)) (fderiv ℝ (fun w => inversionChartEndpoint c q (t, w))))
def clutchedTransformedPotential (v : TwoChartConnection r s) (c : ℝ → RealFourSpace) (q : ℝ → ℍ) (t : ℝ) : GaugePotential r s :=
  gaugeTransform Frame.flat (fun y => star (v.clutchingMap y)) (transformedPotential v c q t)
def inversionPulledPotential (v : TwoChartConnection r s) (c : ℝ → RealFourSpace) (q : ℝ → ℍ) (t : ℝ) : GaugePotential r s :=
  pullbackPotential (clutchedTransformedPotential v c q t) quaternionNegInv (fderiv ℝ quaternionNegInv)
open Classical in
def transformedPotentialAtInfinity (v : TwoChartConnection r s) (c : ℝ → RealFourSpace) (q : ℝ → ℍ) (t : ℝ) : GaugePotential r s := fun w =>
  if w = 0 then transformedPotentialAtInfinityOrigin v c q t w else inversionPulledPotential v c q t w
def transformedConnection (v : TwoChartConnection r s) (c : ℝ → RealFourSpace) (q : ℝ → ℍ) (t : ℝ) : TwoChartConnection r s := ⟨v.clutchingMap, transformedPotential v c q t, transformedPotentialAtInfinity v c q t⟩

def inversionChartSmoothRegion : Set (ℝ × ℝ × RealFourSpace) := Ioo (-1 / 4 : ℝ) (5 / 4) ×ˢ (univ ×ˢ ball (0 : RealFourSpace) 1)
def timesUnitBall : Set (ℝ × RealFourSpace) := univ ×ˢ ball (0 : RealFourSpace) 1

theorem isOpen_inversionChartSmoothRegion : IsOpen inversionChartSmoothRegion := isOpen_Ioo.prod (isOpen_univ.prod isOpen_ball)
theorem isOpen_timesUnitBall : IsOpen timesUnitBall := isOpen_univ.prod isOpen_ball

theorem contDiffAt_quaternion_inv {x : ℍ} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (fun y : ℍ => y⁻¹) x := by
  have h0 := contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 x hx)
  simp only [Ring.inverse_eq_inv', Units.val_mk0] at h0
  exact h0

variable {c : ℝ → RealFourSpace} {q : ℝ → ℍ}

theorem contDiff_pathAffineMap (H : IsSmallSmoothPath c q) : ContDiff ℝ ∞ (pathAffineMap c q) := by
  have : pathAffineMap c q = fun z => c z.1 + (fun p : ℍ × RealFourSpace => leftRightMulCLM p.1 1 p.2) (q z.1, z.2) := rfl
  rw [this]
  exact (H.contDiff_translation.comp contDiff_fst).add (contDiff_leftRightMulCLM_one.comp ((H.contDiff_quaternion.comp contDiff_fst).prodMk contDiff_snd))

theorem segmentDenominator_sub_one (p : ℝ × ℝ × RealFourSpace) : segmentDenominator c q p - 1 =
    (1 - p.1) • ((q p.2.1 - 1) - toQuaternion (c p.2.1) * toQuaternion p.2.2) := by
  simp only [segmentDenominator, Algebra.smul_def, map_sub, map_one, mul_one, smul_mul_assoc]
  noncomm_ring

theorem segmentDenominator_ne_zero (H : IsSmallSmoothPath c q) {p : ℝ × ℝ × RealFourSpace} (hp : p ∈ inversionChartSmoothRegion) : segmentDenominator c q p ≠ 0 := by
  obtain ⟨⟨h1, h2⟩, -, h3⟩ := hp
  rw [mem_ball_zero_iff] at h3
  have hb := H.norm_lt_quarter p.2.1
  have hn : ‖segmentDenominator c q p - 1‖ < 1 := by
    rw [segmentDenominator_sub_one, norm_smul, Real.norm_eq_abs]
    have ha : |1 - p.1| < 5 / 4 := by rw [abs_lt]; constructor <;> linarith
    have hx : ‖(q p.2.1 - 1) - toQuaternion (c p.2.1) * toQuaternion p.2.2‖ < 1 / 2 := by
      calc _ ≤ ‖q p.2.1 - 1‖ + ‖toQuaternion (c p.2.1) * toQuaternion p.2.2‖ := norm_sub_le _ _
        _ ≤ ‖q p.2.1 - 1‖ + ‖c p.2.1‖ * ‖p.2.2‖ := by
          gcongr; rw [← norm_toQuaternion, ← norm_toQuaternion (p.2.2)]; exact norm_mul_le _ _
        _ < 1 / 4 + 1 / 4 * 1 := by
          have := norm_nonneg (c p.2.1); have := norm_nonneg p.2.2
          nlinarith [hb.1, hb.2, h3]
        _ = 1 / 2 := by norm_num
    calc |1 - p.1| * _ ≤ 5 / 4 * ‖(q p.2.1 - 1) - toQuaternion (c p.2.1) * toQuaternion p.2.2‖ := by gcongr
      _ < 5 / 4 * (1 / 2) := by gcongr
      _ < 1 := by norm_num
  intro h0
  rw [h0, zero_sub, norm_neg, norm_one] at hn
  exact lt_irrefl _ hn

theorem contDiff_segmentDenominator (H : IsSmallSmoothPath c q) : ContDiff ℝ ∞ (segmentDenominator c q) := by
  unfold segmentDenominator
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × RealFourSpace => p.1 := contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × RealFourSpace => q p.2.1 := H.contDiff_quaternion.comp (contDiff_fst.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × RealFourSpace => toQuaternion (c p.2.1) :=
    toQuaternionCLM.contDiff.comp (H.contDiff_translation.comp (contDiff_fst.comp contDiff_snd))
  have h4 : ContDiff ℝ ∞ fun p : ℝ × ℝ × RealFourSpace => toQuaternion p.2.2 :=
    toQuaternionCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  exact ((h1.smul contDiff_const).add ((contDiff_const.sub h1).smul h2)).sub
    (((contDiff_const.sub h1).smul h3).mul h4)

theorem contDiffOn_inversionChartSegment (H : IsSmallSmoothPath c q) : ContDiffOn ℝ ∞ (inversionChartSegment c q) inversionChartSmoothRegion := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have hi : ContDiffAt ℝ ∞ (fun p => (segmentDenominator c q p)⁻¹) p :=
    (contDiffAt_quaternion_inv (segmentDenominator_ne_zero H hp)).comp p (contDiff_segmentDenominator H).contDiffAt
  have h4 : ContDiff ℝ ∞ fun p : ℝ × ℝ × RealFourSpace => toQuaternion p.2.2 :=
    toQuaternionCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  exact ofQuaternionCLM.contDiff.contDiffAt.comp p (h4.contDiffAt.mul hi)

end SimilarityTransformedPotential
end MonopoleEquations
