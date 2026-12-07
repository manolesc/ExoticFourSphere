import MonopoleEquations.ThinTubeGluing.DeformationOperatorProperties
import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.ConnectionsAndCurvature.FieldStrengthCyclicIdentity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace ComplexCoordPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem complexCoord_complexEmbedding (z : ℂ) : planeComplexCoord (complexEmbedding z) = z := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

theorem complexCoord_ofCoords (u : ℂ) (δ μ : ℝ) : planeComplexCoord (ofCoords u δ μ) = u := by
  apply Complex.ext <;> simp [planeComplexCoord, ofCoords]

theorem complexCoord_screwMotion (L : DeckLattice) (x : RealFourSpace) : planeComplexCoord (L.screwMotion x) = cubeRootOfUnity * planeComplexCoord x := by
  simp [DeckLattice.screwMotion, DeckLattice.deckTransform, complexCoord_ofCoords]

theorem complexCoord_translation (L : DeckLattice) (x : RealFourSpace) : planeComplexCoord (L.translation x) = planeComplexCoord x := by
  simp [DeckLattice.translation, DeckLattice.deckTransform, complexCoord_ofCoords]

theorem continuous_complexEmbedding : Continuous complexEmbedding := by
  unfold complexEmbedding
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem contDiff_complexCoord : ContDiff ℝ ∞ planeComplexCoord := by
  have : planeComplexCoord = fun x : RealFourSpace => Complex.equivRealProdCLM.symm (x 0, x 2) := by
    funext x; apply Complex.ext <;> simp [planeComplexCoord]
  rw [this]
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (((piLpProj ℝ (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ).contDiff).prodMk (piLpProj ℝ (2 : Fin 4) : RealFourSpace →L[ℝ] ℝ).contDiff)

theorem one_half_le_doubletCouplings (f : GaugeFactor 2 2) : 1 / 2 ≤ doubletCouplings 1 3 f := by
  rcases f with i | i <;> fin_cases i <;> simp [doubletCouplings] <;> norm_num

theorem couplingWeightedNormSq_le (η : SelfDualTensor GaugeAlgebra) : couplingWeightedNormSq (doubletCouplings 1 3) η ≤ 2 * ‖η‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  unfold couplingWeightedNormSq
  gcongr with a
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  gcongr with α
  have ht := one_half_le_doubletCouplings α.factor
  rw [Real.norm_eq_abs, sq_abs, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (η a α)]

theorem continuous_couplingWeightedNormSq : Continuous (couplingWeightedNormSq (doubletCouplings 1 3)) := by
  unfold couplingWeightedNormSq
  fun_prop

theorem doubletFirstDefect_nonneg (v : MatterSpace) : 0 ≤ doubletFirstDefect 1 3 v :=
  (MonopoleEquations.QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp 1 3 v).2 le_rfl (by norm_num)

theorem scalarCurvature_branchedCoverMetric_eq_neg_four [Fact ConformalCoordChangeCovariance] [Fact BranchedCoverMetricProperties] [Fact InterpolatedMetricFamilyProperties] (u : ℂ) (hu : 1 < ‖threeHalvesPow u‖) :
    branchedCoverMetric.scalarCurvature u = -4 := by
  have hMU := (Fact.out : BranchedCoverMetricProperties)
  have hn : ∀ w : ℂ, ‖threeHalvesPow w‖ = ‖w‖ ^ (3 / 2 : ℝ) := fun w => (hMU.2.1 w).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [hn, norm_zero, Real.zero_rpow (by norm_num)] at hu
    linarith
  have hw : u * Complex.exp (-(Complex.arg u : ℂ) * Complex.I) = (‖u‖ : ℂ) := by
    nth_rewrite 1 [← Complex.norm_mul_exp_arg_mul_I u]
    rw [mul_assoc, ← Complex.exp_add]
    simp
  have hmem : u * Complex.exp (-(Complex.arg u : ℂ) * Complex.I) ∈ Complex.slitPlane := by
    rw [hw]; exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 hu0)
  have hchg := hMU.2.2.2 (Complex.arg u)
  have hcc := ((Fact.out : ConformalCoordChangeCovariance) _ _ _ _ _ _ hchg 1 (one_mem _) 0 contDiffOn_const).2 u hmem
  rw [hcc.2.1]
  have hMZ := (Fact.out : InterpolatedMetricFamilyProperties)
  refine (((hMZ.2.2.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩).2.2.2.2 _).2.1 ?_)
  rw [norm_mul, hn, hw]
  have : Complex.exp (3 / 2 * (Complex.arg u : ℂ) * Complex.I) =
      Complex.exp (((3 / 2 * Complex.arg u : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
  rw [this, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg u), ← hn]
  exact hu

end ComplexCoordPullback
end MonopoleEquations
