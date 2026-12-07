import MonopoleEquations.WeightedAnalysis.DiffParallelSectionBounds
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
open GaugeRayLimit

theorem existsGaugeLimitAtOrigin_holds [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact WeightClassProperties] [Fact FibreAlgebraOperationsContinuousLinear]
    [Fact FibreAlgebraGaugeGroupProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FieldComponentProperties] [Fact TipParallelSectionProperties] [Fact HolonomyCentraliserProperties] : ExistsGaugeLimitAtOrigin := by
  intro D hD s g hg heq hH
  have hH' : IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv (D.path.exponentsAt s) g z) := hH
  have hmem := rayLimit_mem_unitary hg hH' 0
  have hZ : bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (rayLimit g 0) ∈ D.fibreAlgebraLimitSubspace :=
    ((Fact.out : HolonomyCentraliserProperties) D hD s).2.2.1 _ hmem (rayLimit_zero_comm_imaginaryUnitGauge_torusExp hg hH' heq)
  refine ⟨rayLimit g 0, hmem, hZ, fun q => ?_⟩
  have hp : min q 0 ≤ 0 := min_le_right _ _
  have hT : IsScaledDerivBounded (min q 0) (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) •
      (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (g z) - D.fibreAlgebraAngularTransport (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (rayLimit g 0)) z)) := by
    refine isScaledDerivBounded_of_bound_near_origin (δ := 1 / 1024) (by norm_num) (by norm_num)
      ((contDiff_cutoff.contDiffOn.mul isWeight_invTenthRootLengthScale.contDiffOn).smul (contDiffOn_diffParallelSection hD hZ hg))
      (fun z hz => by rw [cutoff_eq_zero_of_one_le_norm hz, zero_mul, zero_smul]) (fun k => ?_)
    obtain ⟨C, hC⟩ := exists_scaledJetNormSq_diffParallelSection_le hD hg hH' hZ hp k
    obtain ⟨Cw, hCw⟩ := scaledJetNormSq_weight_smul_comparable (A := ModelFibreAlgebra) k isWeight_invTenthRootLengthScale
    refine ⟨|Cw| * C, fun z hz hz2 => ?_⟩
    have hev : (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) •
        (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (g z) - D.fibreAlgebraAngularTransport (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (rayLimit g 0)) z)) =ᶠ[𝓝 z]
        fun w => invTenthRootLengthScale w • diffParallelSection D g (rayLimit g 0) w := by
      filter_upwards [puncturedBall_mem_nhds hz (show ‖z‖ < 1 / 2 by linarith)] with w hw
      rw [cutoff_eq_one_of_norm_le hw.2.le, one_mul]; rfl
    rw [scaledJetNormSq_congr k hev]
    have h1 := (hCw (diffParallelSection D g (rayLimit g 0)) (contDiffOn_diffParallelSection hD hZ hg) z hz).1
    have h2 := hC z hz hz2
    have hj := scaledJetNormSq_nonneg k (diffParallelSection D g (rayLimit g 0)) z
    have hm := invTenthRootLengthScale_sq_mul_sq_eq_one z
    calc _ ≤ Cw * invTenthRootLengthScale z ^ 2 * scaledJetNormSq k (diffParallelSection D g (rayLimit g 0)) z := h1
      _ ≤ |Cw| * invTenthRootLengthScale z ^ 2 * scaledJetNormSq k (diffParallelSection D g (rayLimit g 0)) z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) hj
      _ ≤ |Cw| * invTenthRootLengthScale z ^ 2 * (C * lengthRhoPowerWeight (min q 0) z) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = |Cw| * C * (invTenthRootLengthScale z ^ 2 * (doubledLengthScale z ^ (1 / 10 : ℝ)) ^ 2) * slowWeight z ^ (2 * min q 0) := by unfold lengthRhoPowerWeight; ring
      _ = |Cw| * C * slowWeight z ^ (2 * min q 0) := by rw [hm]; ring
  exact ((Fact.out : ScaledDerivBoundedCalculus) ModelFibreAlgebra ModelFibreAlgebra ModelFibreAlgebra).2.1 (min q 0) q _ (min_le_left _ _) hT

instance instFactTipLimit
    [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact WeightClassProperties] [Fact FibreAlgebraOperationsContinuousLinear]
    [Fact FibreAlgebraGaugeGroupProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FieldComponentProperties] [Fact TipParallelSectionProperties] [Fact HolonomyCentraliserProperties] : Fact ExistsGaugeLimitAtOrigin := ⟨existsGaugeLimitAtOrigin_holds⟩
end MonopoleEquations
