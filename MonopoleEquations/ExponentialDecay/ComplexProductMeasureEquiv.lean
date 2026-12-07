import MonopoleEquations.RadialAndCylinderGauges.PlanarFieldEquations
open MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace ComplexProductMeasureEquiv
open PlanarFieldEquations

def secondComplexCoordinate (x : RealFourSpace) : ℂ := ⟨x 1, x 3⟩

def finTwoSumEquivInterleaved : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim ![0, 2] ![1, 3]
  invFun := ![.inl 0, .inr 0, .inl 1, .inr 1]
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def finTwoArrowMeasurableEquivComplex : (Fin 2 → ℝ) ≃ᵐ ℂ :=
  MeasurableEquiv.finTwoArrow.trans Complex.measurableEquivRealProd.symm

theorem measurePreserving_finTwoArrowMeasurableEquivComplex : MeasurePreserving finTwoArrowMeasurableEquivComplex volume volume :=
  (volume_preserving_finTwoArrow ℝ).trans (Complex.volume_preserving_equiv_real_prod.symm _)

def measurableEquivComplexProd : RealFourSpace ≃ᵐ ℂ × ℂ :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) finTwoSumEquivInterleaved).symm.trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).trans (finTwoArrowMeasurableEquivComplex.prodCongr finTwoArrowMeasurableEquivComplex)))

theorem measurePreserving_measurableEquivComplexProd : MeasurePreserving measurableEquivComplexProd volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).trans
    (((volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) finTwoSumEquivInterleaved).symm _).trans
      ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).trans
        (measurePreserving_finTwoArrowMeasurableEquivComplex.prod measurePreserving_finTwoArrowMeasurableEquivComplex)))

theorem measurableEquivComplexProd_apply (y : RealFourSpace) : measurableEquivComplexProd y = (planeComplexCoord y, secondComplexCoordinate y) := rfl

theorem norm_complexCoord_le_and_norm_secondComplexCoord_le (v : RealFourSpace) : ‖planeComplexCoord v‖ ≤ ‖v‖ ∧ ‖secondComplexCoordinate v‖ ≤ ‖v‖ := by
  have h := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_four] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  have hp : ‖planeComplexCoord v‖ ^ 2 = v 0 ^ 2 + v 2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]; simp only [planeComplexCoord]; ring
  have hq : ‖secondComplexCoordinate v‖ ^ 2 = v 1 ^ 2 + v 3 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]; simp only [secondComplexCoordinate]; ring
  constructor
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg (v 1), sq_nonneg (v 3)])
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)])

end ComplexProductMeasureEquiv
namespace PolynomialPerturbationJets
open PlanarFieldEquations ComplexProductMeasureEquiv

def unitDiscVolume : ℝ := (volume (ball (0 : ℂ) 1)).toReal
def unitBallVolume : ℝ := (volume (ball (0 : RealFourSpace) 1)).toReal

theorem integral_comp_complexCoord_le (f : ℂ → ℝ) (x : RealFourSpace) (ρ : ℝ) (hρ : 0 < ρ) (hf : IntegrableOn f (ball (planeComplexCoord x) ρ))
    (h0 : ∀ z ∈ ball (planeComplexCoord x) ρ, 0 ≤ f z) :
    IntegrableOn (fun y => f (planeComplexCoord y)) (ball x ρ) ∧
      ∫ y in ball x ρ, f (planeComplexCoord y) ≤ ρ ^ 2 * unitDiscVolume * ∫ z in ball (planeComplexCoord x) ρ, f z := by
  set D := ball (planeComplexCoord x) ρ with hD
  set D' := ball (secondComplexCoordinate x) ρ with hD'
  have hfin : IsFiniteMeasure (volume.restrict D') :=
    ⟨by simpa using measure_ball_lt_top⟩
  have hsub : ball x ρ ⊆ measurableEquivComplexProd ⁻¹' (D ×ˢ D') := by
    intro y hy
    have hy' : ‖y - x‖ < ρ := by simpa [dist_eq_norm] using hy
    obtain ⟨h1, h2⟩ := norm_complexCoord_le_and_norm_secondComplexCoord_le (y - x)
    have e1 : planeComplexCoord (y - x) = planeComplexCoord y - planeComplexCoord x := by apply Complex.ext <;> simp [planeComplexCoord]
    have e2 : secondComplexCoordinate (y - x) = secondComplexCoordinate y - secondComplexCoordinate x := by apply Complex.ext <;> simp [secondComplexCoordinate]
    rw [e1] at h1
    rw [e2] at h2
    simp only [Set.mem_preimage, measurableEquivComplexProd_apply, Set.mem_prod, hD, hD', mem_ball, dist_eq_norm]
    exact ⟨h1.trans_lt hy', h2.trans_lt hy'⟩
  have hgI : IntegrableOn (fun p : ℂ × ℂ => f p.1) (D ×ˢ D') := by
    unfold IntegrableOn
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.comp_fst hf _
  have hgV : ∫ p in D ×ˢ D', f p.1 = (volume D').toReal * ∫ z in D, f z := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_fun_fst]
    simp [Measure.real]
  have hV : (volume D').toReal = ρ ^ 2 * unitDiscVolume := by
    rw [hD', Measure.addHaar_ball _ _ hρ.le, Complex.finrank_real_complex,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hpre : IntegrableOn (fun y => f (planeComplexCoord y)) (measurableEquivComplexProd ⁻¹' (D ×ˢ D')) :=
    (measurePreserving_measurableEquivComplexProd.integrableOn_comp_preimage measurableEquivComplexProd.measurableEmbedding).2 hgI
  refine ⟨hpre.mono_set hsub, ?_⟩
  have hmeas : MeasurableSet (measurableEquivComplexProd ⁻¹' (D ×ˢ D')) :=
    measurableEquivComplexProd.measurable (measurableSet_ball.prod measurableSet_ball)
  have hle : ∫ y in ball x ρ, f (planeComplexCoord y) ≤ ∫ y in measurableEquivComplexProd ⁻¹' (D ×ˢ D'), f (planeComplexCoord y) :=
    setIntegral_mono_set hpre (ae_restrict_of_forall_mem hmeas fun y hy => h0 _ hy.1)
      hsub.eventuallyLE
  have heq : ∫ y in measurableEquivComplexProd ⁻¹' (D ×ˢ D'), f (planeComplexCoord y) = ∫ p in D ×ˢ D', f p.1 :=
    measurePreserving_measurableEquivComplexProd.setIntegral_preimage_emb measurableEquivComplexProd.measurableEmbedding (fun p : ℂ × ℂ => f p.1) _
  rw [heq, hgV, hV] at hle
  exact hle

theorem integral_const_ball_eq (x : RealFourSpace) (ρ C : ℝ) (hρ : 0 < ρ) :
    IntegrableOn (fun _ => C) (ball x ρ) ∧ ∫ _ in ball x ρ, C = C * ρ ^ 4 * unitBallVolume := by
  refine ⟨integrableOn_const measure_ball_lt_top.ne, ?_⟩
  rw [setIntegral_const, Measure.real, Measure.addHaar_ball _ _ hρ.le, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  simp only [unitBallVolume]
  ring

end PolynomialPerturbationJets
end MonopoleEquations
