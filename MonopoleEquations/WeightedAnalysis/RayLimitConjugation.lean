import MonopoleEquations.WeightedAnalysis.RayLimit
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace GaugeRayLimit

theorem hasDerivAt_rayPoint_angle (t v : ℝ) : HasDerivAt (fun t => rayPoint t v) (Complex.I * rayPoint t v) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
  have h2 := (h1.cexp).const_mul (((v ^ 10 : ℝ)) : ℂ)
  unfold rayPoint
  refine h2.congr_deriv ?_
  ring

section
variable [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties]
variable {y : Fin 4 → ℝ} {g : ℂ → GaugeAmbientAlgebra 2 2}

theorem hasDerivAt_torusExp_conj_rayPoint (hg : IsSmoothUnitaryGauge originComplement g) (t : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun t => star (torusExp y t) * g (rayPoint t v) * torusExp y t)
      (star (torusExp y t) * (fderiv ℝ g (rayPoint t v) (Complex.I * rayPoint t v) - commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (g (rayPoint t v))) *
        torusExp y t) t := by
  have hT := hasDerivAt_torusExp y t
  have hS : HasDerivAt (fun t => star (torusExp y t)) (star (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y t)) t := by
    have h := (QuaternionStarNorm.starContinuousLinearMap : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2).hasFDerivAt.comp_hasDerivAt t hT
    exact h
  have hG : HasDerivAt (fun t => g (rayPoint t v)) (fderiv ℝ g (rayPoint t v) (Complex.I * rayPoint t v)) t :=
    (differentiableAt_of_isSmoothUnitaryGauge hg (rayPoint_ne_zero t hv)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_rayPoint_angle t v)
  have h := (hS.fun_mul hG).fun_mul hT
  refine h.congr_deriv ?_
  rw [star_mul, InfinitesimalGaugeAlgebra.star_toGaugeAlgebra, commutatorCLM_apply]
  noncomm_ring

theorem star_torusExp_mul_rayLimit_mul_eq (hg : IsSmoothUnitaryGauge originComplement g) (hH : IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv y g z))
    (θ : ℝ) : star (torusExp y θ) * rayLimit g θ * torusExp y θ = rayLimit g 0 := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_scaledCovariantDeriv_le hH 0
  have hb : ∀ n : ℕ, ‖star (torusExp y θ) * g (rayPoint θ (1 / ((n : ℝ) + 2))) * torusExp y θ -
      star (torusExp y 0) * g (rayPoint 0 (1 / ((n : ℝ) + 2))) * torusExp y 0‖ ≤ 2 * C * (1 / ((n : ℝ) + 2)) * ‖θ - 0‖ := by
    intro n
    set v := 1 / ((n : ℝ) + 2)
    have hv := one_div_add_two_pos n
    have hv2 := one_div_add_two_le_half n
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => star (torusExp y t) * g (rayPoint t v) * torusExp y t) (s := univ)
      (fun t _ => (hasDerivAt_torusExp_conj_rayPoint hg t hv).hasDerivWithinAt) (fun t _ => ?_) convex_univ (mem_univ _) (mem_univ _)
    have hz := rayPoint_ne_zero t hv
    have hnz : ‖rayPoint t v‖ ≤ 1 / 4 := (norm_rayPoint_le hv.le hv2).trans (by norm_num)
    have e2 := hC _ hz hnz
    rw [norm_rayPoint_rpow t hv.le, Real.rpow_zero, mul_one] at e2
    calc _ ≤ ‖fderiv ℝ g (rayPoint t v) (Complex.I * rayPoint t v) - commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (g (rayPoint t v))‖ :=
          norm_star_mul_mul_le (torusExp_mem_unitary y t)
      _ ≤ 2 * ‖scaledCovariantDeriv y g (rayPoint t v)‖ := norm_fderiv_angular_sub_commutator_le y g hz
      _ ≤ 2 * C * v := by linarith
  have t1 : Tendsto (fun n : ℕ => star (torusExp y θ) * g (rayPoint θ (1 / ((n : ℝ) + 2))) * torusExp y θ) atTop
      (𝓝 (star (torusExp y θ) * rayLimit g θ * torusExp y θ)) :=
    ((tendsto_comp_rayPoint_rayLimit hg hH θ).const_mul _).mul_const _
  have t0 : Tendsto (fun n : ℕ => star (torusExp y 0) * g (rayPoint 0 (1 / ((n : ℝ) + 2))) * torusExp y 0) atTop
      (𝓝 (star (torusExp y 0) * rayLimit g 0 * torusExp y 0)) :=
    ((tendsto_comp_rayPoint_rayLimit hg hH 0).const_mul _).mul_const _
  have tb : Tendsto (fun n : ℕ => 2 * C * (1 / ((n : ℝ) + 2)) * ‖θ - 0‖) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_two.const_mul (2 * C)).mul_const ‖θ - 0‖
    simpa using this
  have hle := le_of_tendsto_of_tendsto' (t1.sub t0).norm tb hb
  rw [torusExp_zero, star_one, one_mul, mul_one] at hle
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)

theorem rayLimit_mul_imaginaryUnitGauge_eq_add_pi (hg : IsSmoothUnitaryGauge originComplement g) (hH : IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv y g z))
    (heq : ∀ z ∈ originComplement, g z * imaginaryUnitGauge = imaginaryUnitGauge * g (-z)) (θ : ℝ) : rayLimit g θ * imaginaryUnitGauge = imaginaryUnitGauge * rayLimit g (θ + Real.pi) := by
  have t1 := (tendsto_comp_rayPoint_rayLimit hg hH θ).mul_const imaginaryUnitGauge
  have t2 := (tendsto_comp_rayPoint_rayLimit hg hH (θ + Real.pi)).const_mul imaginaryUnitGauge
  refine tendsto_nhds_unique t1 (t2.congr fun n => ?_)
  rw [← neg_rayPoint]
  exact (heq _ (rayPoint_ne_zero θ (one_div_add_two_pos n))).symm

theorem rayLimit_mem_unitary (hg : IsSmoothUnitaryGauge originComplement g) (hH : IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv y g z))
    (θ : ℝ) : rayLimit g θ ∈ unitary (GaugeAmbientAlgebra 2 2) :=
  isClosed_unitary.mem_of_tendsto (tendsto_comp_rayPoint_rayLimit hg hH θ)
    (Eventually.of_forall fun n => hg.mem_unitary _ (rayPoint_ne_zero θ (one_div_add_two_pos n)))

theorem rayLimit_eq_torusExp_conj (hg : IsSmoothUnitaryGauge originComplement g) (hH : IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv y g z))
    (θ : ℝ) : rayLimit g θ = torusExp y θ * rayLimit g 0 * star (torusExp y θ) := by
  have hu := torusExp_mem_unitary y θ
  rw [← star_torusExp_mul_rayLimit_mul_eq hg hH θ]
  have h1 : torusExp y θ * star (torusExp y θ) = 1 := Unitary.mul_star_self_of_mem hu
  calc rayLimit g θ = (torusExp y θ * star (torusExp y θ)) * rayLimit g θ * (torusExp y θ * star (torusExp y θ)) := by
        rw [h1, one_mul, mul_one]
    _ = _ := by noncomm_ring

theorem rayLimit_zero_comm_imaginaryUnitGauge_torusExp (hg : IsSmoothUnitaryGauge originComplement g) (hH : IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv y g z))
    (heq : ∀ z ∈ originComplement, g z * imaginaryUnitGauge = imaginaryUnitGauge * g (-z)) :
    rayLimit g 0 * (imaginaryUnitGauge * torusExp y Real.pi) = (imaginaryUnitGauge * torusExp y Real.pi) * rayLimit g 0 := by
  have e1 := rayLimit_mul_imaginaryUnitGauge_eq_add_pi hg hH heq 0
  rw [zero_add, rayLimit_eq_torusExp_conj hg hH Real.pi] at e1
  have h2 : star (torusExp y Real.pi) * torusExp y Real.pi = 1 := Unitary.star_mul_self_of_mem (torusExp_mem_unitary y Real.pi)
  calc rayLimit g 0 * (imaginaryUnitGauge * torusExp y Real.pi) = (rayLimit g 0 * imaginaryUnitGauge) * torusExp y Real.pi := by noncomm_ring
    _ = imaginaryUnitGauge * torusExp y Real.pi * rayLimit g 0 * (star (torusExp y Real.pi) * torusExp y Real.pi) := by rw [e1]; noncomm_ring
    _ = _ := by rw [h2, mul_one]
end
end GaugeRayLimit
end MonopoleEquations
