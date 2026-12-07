import MonopoleEquations.RadialAndCylinderGauges.ReflectedPerturbedEquations
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace WeightedConfigurationReflection
open PlanarFieldEquations

theorem reflectionLiftGaugePart_eq : reflectionLiftGaugePart = ((![-imaginaryUnits 0, -imaginaryUnits 0], 1) : GaugeAmbientAlgebra 2 2) := rfl

theorem norm_reflectionLiftGaugePart_le_one : ‖reflectionLiftGaugePart‖ ≤ 1 := by
  rw [reflectionLiftGaugePart_eq]
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_, by simp⟩
  fin_cases i <;> simp [norm_imaginaryUnits]

theorem norm_star_reflectionLiftGaugePart_le_one : ‖star reflectionLiftGaugePart‖ ≤ 1 := by
  rw [reflectionLiftGaugePart_eq]
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_, by simp⟩
  fin_cases i <;> simp [norm_imaginaryUnits]

theorem norm_mul_mul_le_of_norm_le_one (a b c : GaugeAmbientAlgebra 2 2) (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) : ‖a * b * c‖ ≤ ‖b‖ := by
  calc ‖a * b * c‖ ≤ ‖a * b‖ * ‖c‖ := norm_mul_le _ _
    _ ≤ (‖a‖ * ‖b‖) * ‖c‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ (1 * ‖b‖) * 1 := by gcongr
    _ = ‖b‖ := by ring

def reflectionConj [Fact FrameChangeActionProperties] : GaugeAmbientAlgebra 2 2 ≃ₗᵢ[ℝ] GaugeAmbientAlgebra 2 2 :=
  { toFun := fun x => reflectionLiftGaugePart * x * star reflectionLiftGaugePart
    invFun := fun x => star reflectionLiftGaugePart * x * reflectionLiftGaugePart
    map_add' := fun x y => by simp [mul_add, add_mul]
    map_smul' := fun r x => by simp [mul_smul_comm, smul_mul_assoc]
    left_inv := fun x => by
      simp only [← mul_assoc, Unitary.star_mul_self_of_mem reflectionLiftGaugePart_mem_unitary, one_mul]
      rw [mul_assoc, Unitary.star_mul_self_of_mem reflectionLiftGaugePart_mem_unitary, mul_one]
    right_inv := fun x => by
      simp only [← mul_assoc, Unitary.mul_star_self_of_mem reflectionLiftGaugePart_mem_unitary, one_mul]
      rw [mul_assoc, Unitary.mul_star_self_of_mem reflectionLiftGaugePart_mem_unitary, mul_one]
    norm_map' := fun x => by
      apply le_antisymm (norm_mul_mul_le_of_norm_le_one _ _ _ norm_reflectionLiftGaugePart_le_one norm_star_reflectionLiftGaugePart_le_one)
      have hx : x = star reflectionLiftGaugePart * (reflectionLiftGaugePart * x * star reflectionLiftGaugePart) * reflectionLiftGaugePart := by
        simp only [← mul_assoc, Unitary.star_mul_self_of_mem reflectionLiftGaugePart_mem_unitary, one_mul]
        rw [mul_assoc, Unitary.star_mul_self_of_mem reflectionLiftGaugePart_mem_unitary, mul_one]
      calc ‖x‖ = ‖star reflectionLiftGaugePart * (reflectionLiftGaugePart * x * star reflectionLiftGaugePart) * reflectionLiftGaugePart‖ := by rw [← hx]
        _ ≤ ‖reflectionLiftGaugePart * x * star reflectionLiftGaugePart‖ := norm_mul_mul_le_of_norm_le_one _ _ _ norm_star_reflectionLiftGaugePart_le_one norm_reflectionLiftGaugePart_le_one }

theorem reflectionConj_apply [Fact FrameChangeActionProperties] (x : GaugeAmbientAlgebra 2 2) : reflectionConj x = reflectionLiftGaugePart * x * star reflectionLiftGaugePart := rfl

theorem reflectionConj_mul [Fact FrameChangeActionProperties] (a b : GaugeAmbientAlgebra 2 2) : reflectionConj a * reflectionConj b = reflectionConj (a * b) := by
  simp only [reflectionConj_apply, mul_assoc]
  rw [← mul_assoc (star reflectionLiftGaugePart) reflectionLiftGaugePart, Unitary.star_mul_self_of_mem reflectionLiftGaugePart_mem_unitary, one_mul]

theorem reflectionConj_one [Fact FrameChangeActionProperties] : reflectionConj 1 = 1 := by
  rw [reflectionConj_apply, mul_one, Unitary.mul_star_self_of_mem reflectionLiftGaugePart_mem_unitary]

theorem reflectionLiftGaugePart_mul_imaginaryUnitGauge : reflectionLiftGaugePart * imaginaryUnitGauge = imaginaryUnitGauge * star reflectionLiftGaugePart := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
    simp [reflectionLiftGaugePart_eq, imaginaryUnitGauge, star_imaginaryUnits] <;> ext <;>
    simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem star_reflectionLiftGaugePart_mul_imaginaryUnitGauge : star reflectionLiftGaugePart * imaginaryUnitGauge = imaginaryUnitGauge * reflectionLiftGaugePart := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
    simp [reflectionLiftGaugePart_eq, imaginaryUnitGauge, star_imaginaryUnits] <;> ext <;>
    simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem star_reflectionLiftGaugePart_mul_mul_eq (x : GaugeAmbientAlgebra 2 2) : star reflectionLiftGaugePart * x * reflectionLiftGaugePart = reflectionLiftGaugePart * x * star reflectionLiftGaugePart := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
    simp [reflectionLiftGaugePart_eq, star_imaginaryUnits]

theorem toGaugeAlgebra_torusVector_negLastTwoCoords [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) :
    InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector (negLastTwoCoords y)) = -(reflectionLiftGaugePart * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * star reflectionLiftGaugePart) := by
  have h1 : InfinitesimalGaugeAlgebra.adjointAction reflectionLiftGaugePart (torusVector (negLastTwoCoords y)) = -torusVector y := by
    rw [adjointAction_reflectionLiftGaugePart_torusVector]
    simp only [torusVector, negLastTwoCoords]
    simp [neg_smul]
    abel
  have h2 : torusVector (negLastTwoCoords y) = -InfinitesimalGaugeAlgebra.adjointAction reflectionLiftGaugePart (torusVector y) := by
    rw [← adjointAction_reflectionLiftGaugePart_reflectionLiftGaugePart (torusVector (negLastTwoCoords y)), h1, map_neg]
  rw [h2, map_neg, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction]

def negConjProdAction [Fact FrameChangeActionProperties] : (GaugeAmbientAlgebra 2 2 × GaugeAmbientAlgebra 2 2) ≃ₗᵢ[ℝ] (GaugeAmbientAlgebra 2 2 × GaugeAmbientAlgebra 2 2) :=
  { toLinearEquiv := LinearEquiv.prodCongr ((LinearEquiv.neg ℝ).trans reflectionConj.toLinearEquiv) reflectionConj.toLinearEquiv
    norm_map' := fun p => by
      show ‖(reflectionConj (-p.1), reflectionConj p.2)‖ = ‖p‖
      simp [Prod.norm_def] }

theorem negConjProdAction_apply [Fact FrameChangeActionProperties] (p : GaugeAmbientAlgebra 2 2 × GaugeAmbientAlgebra 2 2) : negConjProdAction p = (reflectionConj (-p.1), reflectionConj p.2) := rfl

theorem fderiv_reflectionConj_comp_negConj [Fact FrameChangeActionProperties] (g : ℂ → GaugeAmbientAlgebra 2 2) (z w : ℂ) :
    fderiv ℝ (fun x => reflectionConj (g (negConj x))) z w = reflectionConj (fderiv ℝ g (negConj z) (negConj w)) := by
  have e : (fun x => reflectionConj (g (negConj x))) = (reflectionConj.toContinuousLinearEquiv : GaugeAmbientAlgebra 2 2 ≃L[ℝ] GaugeAmbientAlgebra 2 2) ∘
      (g ∘ (negConjIsometryEquiv.toContinuousLinearEquiv : ℂ ≃L[ℝ] ℂ)) := rfl
  rw [e, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]; rfl

theorem scaledCovariantDeriv_negLastTwoCoords_reflectionConj [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2) :
    scaledCovariantDeriv (negLastTwoCoords y) (fun x => reflectionConj (g (negConj x))) = fun z => negConjProdAction (scaledCovariantDeriv y g (negConj z)) := by
  funext z
  have h1 : negConj 1 = -1 := by simp [negConj]
  have hI : negConj Complex.I = Complex.I := by simp [negConj]
  have hre : (negConj z).re = -z.re := by simp [negConj]
  have him : (negConj z).im = z.im := by simp [negConj]
  have hY : InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector (negLastTwoCoords y)) = -reflectionConj (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) := toGaugeAlgebra_torusVector_negLastTwoCoords y
  have hcomm : ∀ G, -reflectionConj (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) * reflectionConj G - reflectionConj G * -reflectionConj (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) =
      -reflectionConj (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * G - G * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) := by
    intro G; rw [neg_mul, mul_neg, reflectionConj_mul, reflectionConj_mul, map_sub]; abel
  simp only [scaledCovariantDeriv, fderiv_reflectionConj_comp_negConj, h1, hI, hY, hcomm, norm_negConj, hre, him, map_neg, negConjProdAction_apply]
  refine Prod.ext ?_ ?_
  · simp only [map_add, map_smul, smul_neg, neg_add]
  · simp only [map_add, map_sub, map_smul, map_neg, smul_neg, neg_div, neg_smul, sub_neg_eq_add]

theorem weightedGauge_negLastTwoCoords_conj_negConj [Fact FrameChangeActionProperties] {y : Fin 4 → ℝ} {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : WeightedGauge y g) :
    WeightedGauge (negLastTwoCoords y) (fun z => reflectionLiftGaugePart * g (negConj z) * star reflectionLiftGaugePart) := by
  have e : (fun z => reflectionLiftGaugePart * g (negConj z) * star reflectionLiftGaugePart) = fun z => reflectionConj (g (negConj z)) := rfl
  rw [e]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact reflectionConj.contDiff.comp_contDiffOn (hg.1.contDiffOn.comp negConjIsometryEquiv.contDiff.contDiffOn (fun z hz => negConj_mem_puncturedPlane hz))
  · intro z hz
    have h := hg.1.mul_eq_mul_apply_neg (negConj z) (negConj_mem_puncturedPlane hz)
    rw [reflectionConj_apply, reflectionConj_apply]
    calc reflectionLiftGaugePart * g (negConj z) * star reflectionLiftGaugePart * imaginaryUnitGauge = reflectionLiftGaugePart * (g (negConj z) * (star reflectionLiftGaugePart * imaginaryUnitGauge)) := by simp only [mul_assoc]
      _ = reflectionLiftGaugePart * (g (negConj z) * imaginaryUnitGauge) * reflectionLiftGaugePart := by rw [star_reflectionLiftGaugePart_mul_imaginaryUnitGauge]; simp only [mul_assoc]
      _ = reflectionLiftGaugePart * imaginaryUnitGauge * g (-negConj z) * reflectionLiftGaugePart := by rw [h]; simp only [mul_assoc]
      _ = imaginaryUnitGauge * (star reflectionLiftGaugePart * g (-negConj z) * reflectionLiftGaugePart) := by rw [reflectionLiftGaugePart_mul_imaginaryUnitGauge]; simp only [mul_assoc]
      _ = imaginaryUnitGauge * (reflectionLiftGaugePart * g (negConj (-z)) * star reflectionLiftGaugePart) := by rw [star_reflectionLiftGaugePart_mul_mul_eq, negConj_neg]
  · intro j
    obtain ⟨C, h1, h2⟩ := hg.1.exists_bound_near_origin j
    refine ⟨C, ?_, scaledDerivBoundNearOrigin_comp_negConj (f := g) reflectionConj h2⟩
    rw [scaledCovariantDeriv_negLastTwoCoords_reflectionConj]; exact scaledDerivBoundNearOrigin_comp_negConj (f := scaledCovariantDeriv y g) negConjProdAction h1
  · intro j
    obtain ⟨C, h⟩ := hg.1.exists_bound_away_from_origin j
    refine ⟨C, ?_⟩
    have e2 : (fun z => reflectionConj (g (negConj z)) - 1) = fun z => reflectionConj ((fun w => g w - 1) (negConj z)) := by
      funext z; simp [map_sub, reflectionConj_one]
    rw [e2]; exact weightedL2BoundAwayFromOrigin_comp_negConj (f := fun w => g w - 1) reflectionConj h
  · intro z hz
    show reflectionLiftGaugePart * g (negConj z) * star reflectionLiftGaugePart ∈ unitary (GaugeAmbientAlgebra 2 2)
    exact mul_mem (mul_mem reflectionLiftGaugePart_mem_unitary (hg.2 _ (negConj_mem_puncturedPlane hz))) (Unitary.star_mem reflectionLiftGaugePart_mem_unitary)

theorem weightedGaugeEquivalent_reflectConfiguration [Fact FrameChangeActionProperties] [Fact ReflectionCovariance] [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    {y : Fin 4 → ℝ} {c c' : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) (h : WeightedGaugeEquivalent τ y c c') :
    WeightedGaugeEquivalent τ (negLastTwoCoords y) (reflectConfiguration c) (reflectConfiguration c') := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨fun z => reflectionLiftGaugePart * g (negConj z) * star reflectionLiftGaugePart, weightedGauge_negLastTwoCoords_conj_negConj hg, fun z hz => ?_⟩
  have hG : IsSmoothUnitaryGauge puncturedPlane g := ⟨hg.1.contDiffOn, hg.2⟩
  have h2 := (fieldPullback_negConj_equivariant hτ hc hz).2.1 g hG
  calc reflectConfiguration c' z = fieldSymmetryAction reflectionLift (planarGaugeAction (warpedMetric τ) g c (negConj z)) := by rw [reflectConfiguration_apply, he _ (negConj_mem_puncturedPlane hz)]
    _ = planarGaugeAction (warpedMetric τ) (fun z => reflectionLiftGaugePart * g (negConj z) * star reflectionLiftGaugePart) (reflectConfiguration c) z := h2.symm

end WeightedConfigurationReflection
end MonopoleEquations
