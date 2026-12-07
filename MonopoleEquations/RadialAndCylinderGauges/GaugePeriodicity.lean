import MonopoleEquations.RadialAndCylinderGauges.TorusGaugeBasic
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TorusGaugeSymmetry
open PlanarFieldEquations

theorem torusExp_add [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (θ θ' : ℝ) : torusExp y (θ + θ') = torusExp y θ * torusExp y θ' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hadd, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact hadd y θ θ'

theorem torusExp_mem_unitary [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hU, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact hU y θ

theorem typeIsotropy_mem_unitary [Fact TypeClassificationProperties] (y : Fin 4 → ℝ) : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨-, hh, -⟩ := (Fact.out : TypeClassificationProperties)
  exact (hh y).1

theorem im_add_piMulI (w : ℂ) : (w + piMulI).im = w.im + Real.pi := by
  simp [piMulI]

theorem isSmoothUnitaryGauge_torusExpIm [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties] (y : Fin 4 → ℝ) : IsSmoothUnitaryGauge Set.univ (torusExpIm y) := by
  obtain ⟨-, -, -, -, -, h0, -⟩ := (Fact.out : TypeClassificationProperties)
  refine ⟨?_, fun w _ => torusExp_mem_unitary y w.im⟩
  exact ((h0 y).1.comp Complex.imCLM.contDiff).contDiffOn

theorem gaugeAction_torusExpIm_neg [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties] [Fact GaugeActionCoordFormulas] [Fact BranchedCylinderCoverProperties] (y : Fin 4 → ℝ)
    (f : ℂ → FieldSpace) (hf : ContDiff ℝ ∞ f) (w : ℂ) :
    planarGaugeAction (cylinderMetric 0) (torusExpIm (-y)) f w = fieldSymmetryAction ((1 : ℍ), (1 : ℍ), torusExpIm (-y) w) (f w) + gaugeInhomogeneousTerm y w := by
  have hsm : (cylinderMetric 0).IsSmoothPositiveOn Set.univ := (Fact.out : BranchedCylinderCoverProperties).1.isSmoothPositiveOn_source
  have hG : IsSmoothUnitaryGauge Set.univ (torusExpIm (-y)) := isSmoothUnitaryGauge_torusExpIm (-y)
  obtain ⟨-, -, -, hz⟩ := (Fact.out : GaugeActionCoordFormulas) (cylinderMetric 0) Set.univ hsm (torusExpIm (-y)) hG f hf.contDiffOn
  obtain ⟨hAt, hAh, ha1, ha3, hph, -⟩ := hz w (Set.mem_univ w)
  obtain ⟨hdt, hdh⟩ := derivAlong_torusExpIm (-y) w
  have hu : torusExpIm (-y) w * star (torusExpIm (-y) w) = 1 := Unitary.mul_star_self_of_mem (hG.mem_unitary w trivial)
  rw [hdt, zero_mul, map_zero, sub_zero] at hAt
  rw [hdh, mul_assoc, hu, mul_one, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra, torusVector_neg, sub_neg_eq_add] at hAh
  simp only [potentialRe, potentialIm, firstFiberPotential, secondFiberPotential, spinorField] at hAt hAh ha1 ha3 hph
  have he : Real.exp ((cylinderMetric 0).logConformalFactor w) ≠ 0 := (Real.exp_pos _).ne'
  apply fieldSpace_ext
  · simp only [WithLp.add_fst, PiLp.add_apply, fieldSymmetryAction_one_one_fst, gaugeInhomogeneousTerm, WithLp.toLp_fst,
      Matrix.cons_val_zero, add_zero]
    apply smul_right_injective _ he
    simp only
    rw [hAt, map_smul]
  · simp only [WithLp.add_fst, PiLp.add_apply, fieldSymmetryAction_one_one_fst, gaugeInhomogeneousTerm, WithLp.toLp_fst]
    simp [ha1]
  · simp only [WithLp.add_fst, PiLp.add_apply, fieldSymmetryAction_one_one_fst, gaugeInhomogeneousTerm, WithLp.toLp_fst]
    apply smul_right_injective _ he
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hAh, map_smul, smul_add, Real.exp_neg, smul_inv_smul₀ he]
  · simp only [WithLp.add_fst, PiLp.add_apply, fieldSymmetryAction_one_one_fst, gaugeInhomogeneousTerm, WithLp.toLp_fst]
    simp [ha3]
  · simp only [WithLp.add_snd, fieldSymmetryAction_one_one_snd, gaugeInhomogeneousTerm, WithLp.toLp_snd, add_zero]
    exact hph

theorem torusExpIm_neg_mul_star_imaginaryUnitGauge [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties] (y : Fin 4 → ℝ) (w : ℂ) :
    torusExpIm (-y) w * star imaginaryUnitGauge = typeIsotropy y * torusExpIm (-y) (w + piMulI) := by
  have h1 : torusExp y Real.pi * torusExp (-y) Real.pi = 1 := by
    obtain ⟨-, -, -, -, hm, -⟩ := (Fact.out : TypeClassificationProperties)
    rw [(hm y (-y) Real.pi).1, add_neg_cancel, torusExp_zero_left]
  simp only [torusExpIm, typeIsotropy, im_add_piMulI]
  rw [mul_assoc (torusExp y Real.pi), ← torusExp_mul_star_imaginaryUnitGauge_comm, add_comm w.im Real.pi, torusExp_add (-y) Real.pi w.im]
  simp only [← mul_assoc]
  rw [h1, one_mul]

theorem isGaugePeriodic_fieldSymmetryAction_torusExpIm [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties] (y : Fin 4 → ℝ) (f : ℂ → FieldSpace) (hf : IsGaugePeriodic (star imaginaryUnitGauge) f) :
    IsGaugePeriodic (typeIsotropy y) (fun w => fieldSymmetryAction ((1 : ℍ), (1 : ℍ), torusExpIm (-y) w) (f w)) := by
  intro w
  dsimp only
  have hu : ∀ w, torusExpIm (-y) w ∈ unitary (GaugeAmbientAlgebra 2 2) := fun w => torusExp_mem_unitary _ _
  rw [hf w, ← fieldSymmetryAction_one_one_mul (hu w) (Unitary.star_mem imaginaryUnitGauge_mem_unitary),
    ← fieldSymmetryAction_one_one_mul (typeIsotropy_mem_unitary y) (hu (w + piMulI)), torusExpIm_neg_mul_star_imaginaryUnitGauge]

theorem logConformalFactor_cylinderMetric_add_piMulI [Fact CylinderCoverProperties] (w : ℂ) : (cylinderMetric 0).logConformalFactor (w + piMulI) = (cylinderMetric 0).logConformalFactor w := by
  obtain ⟨h1, -⟩ := (Fact.out : CylinderCoverProperties)
  exact (h1 0 ⟨le_refl _, zero_le_one⟩ w).1

theorem isGaugePeriodic_gaugeInhomogeneousTerm [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties] [Fact CylinderCoverProperties] (y : Fin 4 → ℝ) : IsGaugePeriodic (typeIsotropy y) (gaugeInhomogeneousTerm y) := by
  intro w
  apply fieldSpace_ext
  · rw [fieldSymmetryAction_one_one_fst]; simp [gaugeInhomogeneousTerm]
  · rw [fieldSymmetryAction_one_one_fst]; simp [gaugeInhomogeneousTerm]
  · rw [fieldSymmetryAction_one_one_fst]; simp [gaugeInhomogeneousTerm, logConformalFactor_cylinderMetric_add_piMulI, adjointAction_typeIsotropy_torusVector]
  · rw [fieldSymmetryAction_one_one_fst]; simp [gaugeInhomogeneousTerm]
  · rw [fieldSymmetryAction_one_one_snd]; simp [gaugeInhomogeneousTerm]

theorem isGaugePeriodic_gaugeAction_torusExpIm [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties] [Fact GaugeActionCoordFormulas] [Fact BranchedCylinderCoverProperties] [Fact CylinderCoverProperties] (y : Fin 4 → ℝ)
    (f : ℂ → FieldSpace) (hf : ContDiff ℝ ∞ f) (hp : IsGaugePeriodic (star imaginaryUnitGauge) f) :
    IsGaugePeriodic (typeIsotropy y) (planarGaugeAction (cylinderMetric 0) (torusExpIm (-y)) f) := by
  intro w
  have h1 := isGaugePeriodic_fieldSymmetryAction_torusExpIm y f hp w
  dsimp only at h1
  rw [gaugeAction_torusExpIm_neg y f hf, gaugeAction_torusExpIm_neg y f hf, map_add, h1, isGaugePeriodic_gaugeInhomogeneousTerm y w]

theorem satisfiesShiftRelation_torusExpIm [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) : SatisfiesShiftRelation Set.univ (typeIsotropy y) 1 (torusExpIm y) := by
  intro w _
  simp only [torusExpIm, typeIsotropy, im_add_piMulI, one_mul]
  rw [← mul_assoc, ← torusExp_add, torusExp_mul_star_imaginaryUnitGauge_comm]

end TorusGaugeSymmetry
end MonopoleEquations
