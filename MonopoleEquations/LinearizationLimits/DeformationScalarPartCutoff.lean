import MonopoleEquations.LinearizationLimits.DeformationScalarPart
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace DeformationScalarPartLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem norm_one_sub_smul_sub_sq_le {d T : InfinitesimalGaugeAlgebra r s} {b K c Cg : ℝ} (hd : ‖d‖ ≤ K) (hT : ‖T‖ ≤ Cg * c * K) :
    ‖(1 - b) • d - T‖ ^ 2 ≤ 2 * K ^ 2 * |1 - b| ^ 2 + 2 * (Cg * K) ^ 2 * c ^ 2 := by
  have h1 : ‖(1 - b) • d - T‖ ≤ |1 - b| * K + Cg * c * K := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ hT)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  have h0 : 0 ≤ ‖(1 - b) • d - T‖ := norm_nonneg _
  calc ‖(1 - b) • d - T‖ ^ 2 ≤ (|1 - b| * K + Cg * c * K) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ 2 * K ^ 2 * |1 - b| ^ 2 + 2 * (Cg * K) ^ 2 * c ^ 2 := by
      nlinarith [sq_nonneg (|1 - b| * K - Cg * c * K)]

theorem l2NormSq_sub_deformationScalarPart_cutoff_le [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasSmoothOperations] [Fact StandardRepresentationsCompatible]
    (hP : P.IsQuaternionicUnitary) {B₀ : LiftedPrincipalBundle P 𝒜} (M₀ : CompatibleMetric B₀) {c : Configuration 𝒜 r s V} (hc : M₀.IsSmoothConfiguration c)
    {v : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hv : B₀.configCocycle.IsSmoothSection v) {σ0 : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s)} (hσ0 : B₀.adjointCocycle.IsSmoothSection σ0)
    (heq : 𝒜.EqOnTargets σ0 (deformationScalarPart M₀ c v)) {K : ℝ} (hKv : 𝒜.IsNormBoundedBy v K) (hKd : 𝒜.IsNormBoundedBy (deformationScalarPart M₀ c v) K)
    {β : X → ℝ} (hβ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β) :
    M₀.l2NormSq (fun a x => σ0 a x - deformationScalarPart M₀ c (fun a x => 𝒜.localize β a x • v a x) a x) ≤
      2 * K ^ 2 * M₀.l2NormSq (𝒜.localize fun q => 1 - β q) +
      2 * ((∑ i, ‖codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i‖) * K) ^ 2 * M₀.l2NormSq (fun a => covariantDeriv (M₀.frame a) (0 : Connection ℝ) (𝒜.localize β a)) := by
  obtain ⟨⟨oAd, -, -, -, -, -, -, -, -, -⟩, ⟨eAd, -, -, -, -, -, -, -, -, -⟩, -, hV⟩ :=
    (@Fact.out StandardRepresentationsCompatible _) r s V X P 𝒜 B₀ M₀ hP
  have vAd : B₀.adjointCocycle.IsOrthogonalCocycle := eAd ▸ hV _ _ oAd
  have hA := finiteAtlas_isAdmissible 𝒜
  have hbsm : 𝒜.IsSmooth (𝒜.localize β) := hA.isSmooth_localize hβ
  have hbfun : 𝒜.IsCompatible (𝒜.localize β) := hA.isCompatible_localize β
  have hbv : B₀.configCocycle.IsSmoothSection (fun a x => 𝒜.localize β a x • v a x) := (smoothSectionCalculus_self M₀.frameGeometry _).isSmoothSection_smul hbfun hbsm hv
  have hy : B₀.adjointCocycle.IsSmoothSection (fun a x => σ0 a x - deformationScalarPart M₀ c (fun a x => 𝒜.localize β a x • v a x) a x) :=
    (smoothSectionCalculus_self M₀.frameGeometry _).isSmoothSection_sub hσ0 (isSmoothSection_deformationScalarPart hP M₀ hc hbv)
  have hL : 𝒜.IsContinuous fun a x => ‖(𝒜.localize fun q => 1 - β q) a x‖ ^ 2 :=
    hA.continuous_localize (f := fun q => ‖1 - β q‖ ^ 2) ((continuous_const.sub hβ.continuous).norm.pow 2)
  have hCn := (@Fact.out HasMetricConnectionCalculus _) M₀.frameGeometry
  have hvt : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle := (smoothSectionCalculus_self M₀.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ)).trivial_isOrthogonalCocycle
  have hca := hCn.2.2 (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 hvt hCn.2.1
  have hcov := hca.isSmoothSection_covariantDeriv ((smoothSectionCalculus_self M₀.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ)).trivial_isSmoothSection_iff.mpr ⟨hbsm, hbfun⟩)
  have hC : 𝒜.IsContinuous fun a x => ‖covariantDeriv (M₀.frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ ^ 2 :=
    ((smoothSectionCalculus_self M₀.frameGeometry ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M₀.frameGeometry)).isSmooth_norm_sq ((smoothSectionCalculus_self M₀.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ)).cotangentTensor_isOrthogonalCocycle hvt) hcov).2.1
  have hR := isContinuous_add (isContinuous_mul (isContinuous_const (2 * K ^ 2)) hL)
    (isContinuous_mul (isContinuous_const (2 * ((∑ i, ‖codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i‖) * K) ^ 2)) hC)
  refine le_trans ((frameMetric_integralProperties M₀.frameGeometry).integral_mono ((smoothSectionCalculus_self M₀.frameGeometry _).isSmooth_norm_sq vAd hy).2.1 hR fun a x hx => ?_) ?_
  · have hU : IsOpen (𝒜.chartTarget a) := hA.isOpen_chartTarget a
    have hfd : DifferentiableAt ℝ (𝒜.localize β a) x :=
      ((hbsm a).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hvd : DifferentiableAt ℝ (v a) x :=
      ((hv.1 a).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hl := deformationOperator_fst_fst_smul P (M₀.frame a) (c.potential a) (c.matterField a) hfd hvd
    have e1 : σ0 a x - deformationScalarPart M₀ c (fun a x => 𝒜.localize β a x • v a x) a x =
        (1 - 𝒜.localize β a x) • deformationScalarPart M₀ c v a x -
          (∑ i, (M₀.frame a).directionalDeriv i (𝒜.localize β a) x • codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i (v a x).fst).fst := by
      rw [heq a hx]
      simp only [deformationScalarPart] at hl ⊢
      rw [hl, sub_smul, one_smul]
      abel
    beta_reduce
    rw [e1]
    have hT := norm_fst_sum_symbol_le (r := r) (s := s) (M₀.frame a) (𝒜.localize β a) x (v a x).fst
    have hT' : ‖(∑ i, (M₀.frame a).directionalDeriv i (𝒜.localize β a) x • codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i (v a x).fst).fst‖ ≤
        (∑ i, ‖codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i‖) * ‖covariantDeriv (M₀.frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ * K := by
      refine hT.trans (mul_le_mul_of_nonneg_left ((WithLp.norm_fst_le _ _).trans (hKv a x hx)) ?_)
      exact mul_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _) (norm_nonneg _)
    have := norm_one_sub_smul_sub_sq_le (b := 𝒜.localize β a x) (hKd a x hx) hT'
    have e2 : ‖(𝒜.localize fun q => 1 - β q) a x‖ ^ 2 = |1 - 𝒜.localize β a x| ^ 2 := by
      rw [Real.norm_eq_abs]; rfl
    rw [e2]
    linarith
  · rw [(frameMetric_integralProperties M₀.frameGeometry).integral_add (isContinuous_mul (isContinuous_const _) hL) (isContinuous_mul (isContinuous_const _) hC),
      (frameMetric_integralProperties M₀.frameGeometry).integral_const_mul, (frameMetric_integralProperties M₀.frameGeometry).integral_const_mul]
    rfl

end DeformationScalarPartLimit
end MonopoleEquations
