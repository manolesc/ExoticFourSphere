import MonopoleEquations.LinearizationLimits.WordSpanProjectorThickening
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace FieldStrengthFactorNorm
variable {r s : ℕ}

theorem bracket_eq_neg_bracket_swap (ξ η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ := by
  simp only [InfinitesimalGaugeAlgebra.bracket, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.mul_apply']
  rw [← map_neg, neg_sub]

theorem structureCoeff_swap_eq_neg (e : Frame) (i j k : Fin 4) (x : RealFourSpace) : e.structureCoeff j i k x = -e.structureCoeff i j k x := by
  simp only [Frame.structureCoeff]
  rw [VectorField.lieBracket_swap, map_neg]
  rfl

theorem fieldStrength_swap_eq_neg (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength e A x j i = -fieldStrength e A x i j := by
  simp only [fieldStrength, PiLp.toLp_apply]
  rw [bracket_eq_neg_bracket_swap (A x j) (A x i)]
  have : ∀ k, e.structureCoeff j i k x • A x k = -(e.structureCoeff i j k x • A x k) := fun k => by
    rw [structureCoeff_swap_eq_neg, neg_smul]
  simp only [this, Finset.sum_neg_distrib]
  abel

theorem sum_factorNormSq (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : ∑ f, factorNormSq f w = ‖w‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [factorNormSq, factorInner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_ite_eq Finset.univ α.factor, if_pos (Finset.mem_univ _), Real.norm_eq_abs, sq_abs, sq]

theorem norm_fieldStrength_sq_eq_sum_factorNormSq [Fact TwoFormDecomposition] (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    ‖fieldStrength e A x‖ ^ 2 = ∑ f, factorNormSq f (selfDualFieldStrength e A x) + ∑ f, factorNormSq f (antiSelfDualFieldStrength e A x) := by
  rw [sum_factorNormSq, sum_factorNormSq, selfDualFieldStrength, antiSelfDualFieldStrength]
  exact ((Fact.out : TwoFormDecomposition).eq_selfDual_add_antiSelfDual_of_skew (fieldStrength e A x) (fieldStrength_swap_eq_neg e A x)).2.1

theorem integral_eq_of_frame_eq {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}
    {G G' : OrthonormalFrameMetric 𝒜} (h : G.frame = G'.frame) (g : 𝒜.LocalFamily ℝ) : G.integral g = G'.integral g := by
  unfold OrthonormalFrameMetric.integral OrthonormalFrameMetric.frameVolumeMeasure; rw [h]

end FieldStrengthFactorNorm

open FieldStrengthFactorNorm in
theorem curvatureEnergyBound_holds [Fact TwoFormDecomposition] [Fact IntegratedEnergyIdentities] [Fact CurvatureVolumeBounded] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations]
    [Fact TopologicalChargeIndepMetric] : CurvatureEnergyBound := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS b
  have hP := hS.isAdmissible
  obtain ⟨C, hC0, hC⟩ := (Fact.out : CurvatureVolumeBounded) r s V X P 𝒜 B 𝒟.metric hP 𝒟.isSmoothFamily_metric
  set L0 := ∑ f, (𝒟.metric 0).topologicalCharge f (𝒟.referencePotential 0)
  refine ⟨2 * (b ^ 2 * C) - 8 * Real.pi ^ 2 * L0, fun t ht B' A hA hLev hBd => ?_⟩
  set M' := B'.metric 𝒟.metric t
  have hgeq : ∀ g : 𝒜.LocalFamily ℝ, (𝒟.metric t).frameGeometry.integral g = M'.frameGeometry.integral g := integral_eq_of_frame_eq rfl
  have MA : M'.frameGeometry.IntegralProperties := (Fact.out (p := IntegralPropertiesHold)) M'.frameGeometry
  have MP : M'.HasSmoothGaugeOperations (𝒟.coupling t) := (Fact.out (p := HasSmoothOperations)) M' (𝒟.coupling t) hP
  set p : GaugeFactor r s → 𝒜.LocalFamily ℝ := fun f a x => factorNormSq f (selfDualFieldStrength (M'.frame a) (A a) x)
  set m : GaugeFactor r s → 𝒜.LocalFamily ℝ := fun f a x => factorNormSq f (antiSelfDualFieldStrength (M'.frame a) (A a) x)
  have hp : ∀ f, 𝒜.IsContinuous (p f) := fun f => MP.isContinuous_factorNormSq_of_selfDual (MP.isSmoothSection_selfDualFieldStrength hA) f
  have hm : ∀ f, 𝒜.IsContinuous (m f) := fun f => MP.isContinuous_factorNormSq_of_antiSelfDual (MP.isSmoothSection_antiSelfDualFieldStrength hA) f
  have hlev : ∀ f, (𝒟.metric t).topologicalCharge f (𝒟.referencePotential t) = (𝒟.metric 0).topologicalCharge f (𝒟.referencePotential 0) := by
    intro f
    exact ((((Fact.out (p := TopologicalChargeIndepMetric)) hP).1 (𝒟.metric 0) (𝒟.metric t) (𝒟.referencePotential 0) (𝒟.isConnection_referencePotential 0)).2
      (fun a x hx => ((Fact.out (p := TopologicalChargeIndepMetric)) hP).2 𝒟.metric 𝒟.isSmoothFamily_metric 0 t a x hx) (𝒟.referencePotential t) (𝒟.isConnection_referencePotential t) f)
  have hEI := ((Fact.out (p := IntegratedEnergyIdentities)) M' (𝒟.coupling t) hP).2.1 A hA
  have hmf : ∀ f, M'.frameGeometry.integral (m f) ≤ M'.frameGeometry.integral (p f) - 8 * Real.pi ^ 2 * (𝒟.metric 0).topologicalCharge f (𝒟.referencePotential 0) := by
    intro f
    have h1 := hEI f
    have h2 := hLev f
    rw [hlev f] at h2
    have : 0 < 8 * Real.pi ^ 2 := by positivity
    have h3 : M'.frameGeometry.integral (m f) = M'.frameGeometry.integral (p f) - 8 * Real.pi ^ 2 * M'.topologicalCharge f A := by
      simp only [p, m]; linarith
    rw [h3]; nlinarith
  have hpsum : 𝒜.IsContinuous (fun a x => ∑ f, p f a x) := by
    refine ⟨fun a b x hx => Finset.sum_congr rfl fun f _ => (hp f).1 a b x hx,
      fun a => continuousOn_finset_sum _ fun f _ => (hp f).2 a⟩
  have hconst : 𝒜.IsContinuous (fun _ _ => b ^ 2) := ⟨fun _ _ _ _ => rfl, fun _ => continuousOn_const⟩
  have hsum_le : M'.frameGeometry.integral (fun a x => ∑ f, p f a x) ≤ b ^ 2 * C := by
    have h1 : M'.frameGeometry.integral (fun a x => ∑ f, p f a x) ≤ M'.frameGeometry.integral (fun _ _ => b ^ 2) := by
      refine MA.integral_mono hpsum hconst fun a x hx => ?_
      simp only [p]
      rw [sum_factorNormSq]
      have := hBd a x hx
      have h0 := norm_nonneg (selfDualFieldStrength (M'.frame a) (A a) x)
      exact pow_le_pow_left₀ h0 this 2
    have h2 : M'.frameGeometry.integral (fun _ _ => b ^ 2) = b ^ 2 * M'.frameGeometry.integral (fun _ _ => 1) := by
      rw [← MA.integral_const_mul]; simp
    have h3 : M'.frameGeometry.integral (fun _ _ => (1 : ℝ)) ≤ C := by rw [← hgeq]; exact (hC t ht).2.1
    have h4 : 0 ≤ b ^ 2 := sq_nonneg b
    nlinarith
  have hn2 : (𝒟.metric t).l2NormSq ((𝒟.metric t).localCurvature A) =
      ∑ f, M'.frameGeometry.integral (p f) + ∑ f, M'.frameGeometry.integral (m f) := by
    rw [CompatibleMetric.l2NormSq, hgeq]
    have e1 : M'.frameGeometry.integral (fun a x => ‖(𝒟.metric t).localCurvature A a x‖ ^ 2) =
        M'.frameGeometry.integral (fun a x => (∑ f, p f a x) + ∑ f, m f a x) := by
      congr 1; funext a x; exact norm_fieldStrength_sq_eq_sum_factorNormSq _ _ _
    rw [e1, MA.integral_add hpsum ⟨fun a b x hx => Finset.sum_congr rfl fun f _ => (hm f).1 a b x hx,
      fun a => continuousOn_finset_sum _ fun f _ => (hm f).2 a⟩,
      MA.integral_finset_sum _ (fun f _ => hp f), MA.integral_finset_sum _ (fun f _ => hm f)]
  rw [hn2]
  have hsum_m : ∑ f, M'.frameGeometry.integral (m f) ≤ ∑ f, M'.frameGeometry.integral (p f) - 8 * Real.pi ^ 2 * L0 := by
    calc ∑ f, M'.frameGeometry.integral (m f) ≤ ∑ f, (M'.frameGeometry.integral (p f) - 8 * Real.pi ^ 2 * (𝒟.metric 0).topologicalCharge f (𝒟.referencePotential 0)) :=
          Finset.sum_le_sum fun f _ => hmf f
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_p : ∑ f, M'.frameGeometry.integral (p f) ≤ b ^ 2 * C := by
    rw [← MA.integral_finset_sum _ (fun f _ => hp f)]; exact hsum_le
  linarith

instance instFactEnergyBound
    [Fact TwoFormDecomposition] [Fact IntegratedEnergyIdentities] [Fact CurvatureVolumeBounded] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact TopologicalChargeIndepMetric] :
    Fact CurvatureEnergyBound := ⟨curvatureEnergyBound_holds⟩

end MonopoleEquations
