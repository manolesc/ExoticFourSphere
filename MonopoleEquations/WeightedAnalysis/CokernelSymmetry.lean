import MonopoleEquations.WeightedAnalysis.GenericPerturbations
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace CokernelSpanning

theorem negationLift_mem_unitary [Fact FrameChangeActionProperties] : negationLift ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨-, -, -, -, h5, -, h7, -, h9, -⟩ := (Fact.out : FrameChangeActionProperties)
  rw [h7]; exact h5 _ _ h9

theorem inner_equationSymmetryAction_negationLift [Fact FrameChangeActionProperties] (a b : EquationSpace) : ⟪equationSymmetryAction negationLift a, equationSymmetryAction negationLift b⟫ = ⟪a, b⟫ := by
  have hn := ((Fact.out : FrameChangeActionProperties).1 negationLift negationLift negationLift_mem_unitary negationLift_mem_unitary).2.2.2.2.1
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add, hn, hn, hn]

theorem conjugate_rotationLift_eval_positiveAction [Fact FrameChangeActionProperties] (e : BoundedPolynomialMap) (he : e.IsEquivariant) (v : MatterSpace) :
    (e.conjugate (rotationLift (-Real.pi) 1)).eval (bifundamentalDoubletFirstRep.positiveAction negationLift v) = equationSymmetryAction negationLift (e.eval v) := by
  obtain ⟨h1, -, -, -, -, -, h7, -⟩ := (Fact.out : FrameChangeActionProperties)
  have hk := h1 negationLift negationLift negationLift_mem_unitary negationLift_mem_unitary
  have hc : e.conjugate negationLift = e.conjugate (rotationLift (-Real.pi) 1) := by
    rw [(hk.2.2.2.2.2.2.1 e he).2, h7]; rfl
  rw [← hc]; exact hk.2.2.2.2.2.1 e v

theorem smul_add_smul_eval (a b : ℝ) (e e' : BoundedPolynomialMap) (v : MatterSpace) : (a • e + b • e').eval v = a • e.eval v + b • e'.eval v := by
  simp [BoundedPolynomialMap.eval, Finset.sum_add_distrib, Finset.smul_sum]

theorem boundedPolynomialMap_eval_zero (v : MatterSpace) : BoundedPolynomialMap.eval 0 v = 0 := by simp [BoundedPolynomialMap.eval]

theorem inner_equationNormalization_left [Fact FieldComponentProperties] (D : CouplingPath) (s : ℝ) (z : ℂ) (a b : EquationSpace) :
    ⟪D.equationNormalization s z a, b⟫ = ⟪a, D.equationNormalization s z b⟫ := by
  obtain ⟨-, -, -, hY, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h26, -⟩ := (Fact.out : FieldComponentProperties)
  have hadj := (h26 D.invSqrtTwiceCoupling).2.2.2.1
  have c0 : ∀ w, (D.equationNormalization s z w).fst 0 = D.fiberConnectionDualWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling (w.fst 0) := fun w => rfl
  have c1 : ∀ w, (D.equationNormalization s z w).fst 1 = D.baseConnectionDualWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling (w.fst 1) := fun w => rfl
  have c2 : ∀ w, (D.equationNormalization s z w).fst 2 = D.fiberConnectionDualWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling (w.fst 2) := fun w => rfl
  have c3 : ∀ w, (D.equationNormalization s z w).snd = D.spinorDualWeight s z • w.snd := fun w => rfl
  rw [hY, hY, Fin.sum_univ_three, Fin.sum_univ_three, c0, c0, c1, c1, c2, c2, c3, c3]
  simp only [real_inner_smul_left, real_inner_smul_right, hadj _ _]

theorem equationNormalization_equationNegationSymmetry [Fact FieldComponentProperties] (D : CouplingPath) (s : ℝ) (z : ℂ) (w : EquationSpace) :
    D.equationNormalization s z (equationNegationSymmetry w) = equationNegationSymmetry (D.equationNormalization s z w) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h20, -, -, -, -, -, h26, -⟩ := (Fact.out : FieldComponentProperties)
  have h1 := DFunLike.congr_fun (h26 D.invSqrtTwiceCoupling).2.1 w
  have h2 := DFunLike.congr_fun (h20 (D.baseConnectionDualWeight s z) (D.fiberConnectionDualWeight s z) (D.spinorDualWeight s z)).2.1 (equationCouplingScale D.invSqrtTwiceCoupling w)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h1 h2
  simp only [ModelDeformationComplex.CouplingPath.equationNormalization, ContinuousLinearMap.coe_comp, Function.comp_apply, h1, h2]

theorem fieldNormalization_fieldNegationSymmetry [Fact FieldComponentProperties] (D : CouplingPath) (s : ℝ) (z : ℂ) (w : FieldSpace) :
    D.fieldNormalization s z (fieldNegationSymmetry w) = fieldNegationSymmetry (D.fieldNormalization s z w) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h20, -, -, -, -, -, h26, -⟩ := (Fact.out : FieldComponentProperties)
  have h1 := DFunLike.congr_fun (h26 D.sqrtTwiceCoupling).1 w
  have h2 := DFunLike.congr_fun (h20 (D.baseConnectionWeight s z) (D.fiberConnectionWeight s z) (D.spinorWeight s z)).1 (fieldCouplingScale D.sqrtTwiceCoupling w)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h1 h2
  simp only [ModelDeformationComplex.CouplingPath.fieldNormalization, ContinuousLinearMap.coe_comp, Function.comp_apply, h1, h2]

theorem equationNormalization_neg [Fact WeightProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) : D.equationNormalization s (-z) = D.equationNormalization s z := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hev⟩ := (Fact.out : WeightProperties).2.2.2.2.2.2 D hD
  obtain ⟨-, -, -, h1, h2, h3, -⟩ := hev s z
  simp only [ModelDeformationComplex.CouplingPath.equationNormalization, h1, h2, h3]

theorem fieldNormalization_neg [Fact WeightProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) : D.fieldNormalization s (-z) = D.fieldNormalization s z := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hev⟩ := (Fact.out : WeightProperties).2.2.2.2.2.2 D hD
  obtain ⟨h1, h2, h3, -⟩ := hev s z
  simp only [ModelDeformationComplex.CouplingPath.fieldNormalization, h1, h2, h3]

theorem volumeDensity_neg [Fact WeightProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) : (D.warpedMetricAt s).volumeDensity (-z) = (D.warpedMetricAt s).volumeDensity z := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hev⟩ := (Fact.out : WeightProperties).2.2.2.2.2.2 D hD
  obtain ⟨-, -, -, -, -, -, -, -, h1, h2, h3, -⟩ := hev s z
  simp only [WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct, h1, h2, h3]

theorem volumeDensity_pos [Fact WeightProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) (hz : z ∈ originComplement) : 0 < (D.warpedMetricAt s).volumeDensity z := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hW, -⟩ := (Fact.out : WeightProperties).2.2.2.2.2.2 D hD
  exact mul_pos (Real.exp_pos _) (hW.pos s z hz)

theorem referenceConfiguration_eq_fieldSymmetryAction_neg [Fact FrameChangeActionProperties] [Fact FieldComponentProperties] (τ : ℝ) (y : Fin 4 → ℝ) (z : ℂ)
    (hσ : (warpedMetric τ).logConformalFactor (-z) = (warpedMetric τ).logConformalFactor z) (hχ : PlanarFieldEquations.radialCutoff (-z) = PlanarFieldEquations.radialCutoff z) :
    referenceConfiguration τ y z = fieldSymmetryAction negationLift (referenceConfiguration τ y (-z)) := by
  obtain ⟨-, -, -, -, -, -, h7, -, -, -, -, -, -, -, -, -, -, h18, -, h20, h21, -, -, h24, -⟩ := (Fact.out : FrameChangeActionProperties)
  obtain ⟨-, f2, -⟩ := (Fact.out : FieldComponentProperties)
  have hc : ∀ v : FieldSpace, (fieldSymmetryAction negationLift v).fst 0 = -InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (v.fst 0) ∧ (fieldSymmetryAction negationLift v).fst 1 = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (v.fst 1) ∧
      (fieldSymmetryAction negationLift v).fst 2 = -InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (v.fst 2) ∧ (fieldSymmetryAction negationLift v).fst 3 = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (v.fst 3) := by
    intro v; rw [h7]
    obtain ⟨a0, a2, a1, a3⟩ := h24 (-Real.pi) imaginaryUnitGauge v
    refine ⟨?_, a1, ?_, a3⟩
    · rw [a0]; simp [Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
    · rw [a2]; simp [Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
  have hs : (fieldSymmetryAction negationLift (referenceConfiguration τ y (-z))).snd = bifundamentalDoubletFirstRep.positiveAction negationLift (referenceConfiguration τ y (-z)).snd := rfl
  rw [← f2 (referenceConfiguration τ y z), ← f2 (fieldSymmetryAction negationLift (referenceConfiguration τ y (-z))), hs]
  unfold mkField
  congr 2
  · congr 1; funext i
    obtain ⟨c0, c1, c2, c3⟩ := hc (referenceConfiguration τ y (-z))
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, c0]
      simp [referenceConfiguration, hyperbolicProductSeed, hχ, hσ, h21, norm_neg]
      try module
    · simp only [Fin.mk_one, Fin.isValue, c1]
      simp [referenceConfiguration, hyperbolicProductSeed, hχ, hσ, h20, Real.tanh_neg]
      try module
    · simp only [Fin.reduceFinMk, Fin.isValue, c2]
      simp [referenceConfiguration, hyperbolicProductSeed, hχ, hσ, h21, norm_neg]
      try module
    · simp only [Fin.reduceFinMk, Fin.isValue, c3]
      simp [referenceConfiguration, hyperbolicProductSeed, hχ, hσ, h20, Real.tanh_neg]
      try module
  · simp [referenceConfiguration, hyperbolicProductSeed, hχ, h18]

end CokernelSpanning
end MonopoleEquations
