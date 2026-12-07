import MonopoleEquations.BubblingCompactness.BlowUpDerivativeNorms
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpRescaling
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem setIntegral_comp_blowUpMap_and_integrableOn_iff [FiniteDimensional ℝ V] [Fact LeftRightMulIsDoubleCover] [Fact RescalingProperties] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary)
    (D : LocalConfiguration r s V) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) (hez : (D.frame z).IsInvertible) (hlam : 0 < lam)
    (hp : ‖pq.1‖ = 1) (hq : ‖pq.2‖ = 1) (S : Set RealFourSpace) (u : RealFourSpace → ℝ) :
    (∫ y in blowUpMap D.frame z lam pq ⁻¹' S, lam ^ 4 * u (blowUpMap D.frame z lam pq y)) =
      D.frame.volumeDensity z * ∫ x in S, u x ∧
    (IntegrableOn (fun y => lam ^ 4 * u (blowUpMap D.frame z lam pq y)) (blowUpMap D.frame z lam pq ⁻¹' S) ↔
      IntegrableOn u S) := by
  obtain ⟨LE, hLE⟩ := blowUpLinearPart_isInvertible D z hez hp hq
  have hR := (Fact.out : RescalingProperties) r s V P (fun _ => 0) hP D z lam hlam
  have hLy : ∀ y, LE y = blowUpLinearPart D z pq y := fun y => by rw [← hLE]; rfl
  have hpre : blowUpMap D.frame z lam pq ⁻¹' S = LE ⁻¹' ((fun w => z + lam • w) ⁻¹' S) := by
    ext y; simp only [Set.mem_preimage, hLy]; rfl
  have hdet : (LE : RealFourSpace →L[ℝ] RealFourSpace).det = (D.frame z).det := by rw [hLE, blowUpLinearPart_det D z hp hq]
  have hfun : (fun y => lam ^ 4 * u (blowUpMap D.frame z lam pq y)) =
      fun y => (fun w => lam ^ 4 * u (z + lam • w)) (LE y) := by
    funext y; rw [hLy]; rfl
  constructor
  · rw [hpre]
    calc (∫ y in LE ⁻¹' ((fun w => z + lam • w) ⁻¹' S), lam ^ 4 * u (blowUpMap D.frame z lam pq y))
        = ∫ y in LE ⁻¹' ((fun w => z + lam • w) ⁻¹' S),
            (fun w => lam ^ 4 * u (z + lam • w)) (LE y) := by rw [hfun]
      _ = |(LE : RealFourSpace →L[ℝ] RealFourSpace).det|⁻¹ *
            ∫ w in (fun w => z + lam • w) ⁻¹' S, lam ^ 4 * u (z + lam • w) :=
          setIntegral_comp_continuousLinearEquiv LE _ (fun w => lam ^ 4 * u (z + lam • w))
      _ = D.frame.volumeDensity z * ∫ x in S, u x := by rw [hR.2.2.2.2.2.2.2.2.2.1, hdet]; rfl
  · rw [hpre, hfun]
    exact (integrableOn_comp_continuousLinearEquiv_iff LE _ (fun w => lam ^ 4 * u (z + lam • w))).trans
      (hR.2.2.2.2.2.2.2.2.2.2 S u)

end BlowUpRescaling

open BlowUpRescaling in
theorem localConfigurationBlowUpScaling_holds [Fact CovariantJetBlowUpScaling] [Fact RescalingProperties] [Fact FieldEquationTransitionCovariance] [Fact RepresentationBracketIdentities] [Fact LeftRightMulIsDoubleCover] :
    LocalConfigurationBlowUpScaling := by
  intro r s V _ _ _ P τ hP D z lam pq hD hez hlam hp hq
  refine ⟨blowUp_isSmooth P D z lam pq hD hez hlam hp hq,
    fun S u => (setIntegral_comp_blowUpMap_and_integrableOn_iff P hP D z lam pq hez hlam hp hq S u).1,
    fun S u => (setIntegral_comp_blowUpMap_and_integrableOn_iff P hP D z lam pq hez hlam hp hq S u).2, fun y hy => ?_⟩
  obtain ⟨-, hFP, hFM, hFn⟩ := fieldStrength_blowUp P hP D z lam pq hD hez hlam hp hq y hy
  obtain ⟨hsw, hDD, hζ⟩ := equations_blowUp P τ hP D z lam pq hD hez hlam hp hq y hy
  refine ⟨fun k => ?_, ?_, norm_blowUp_spinor P hP D z lam pq hD hez hlam hp hq y, hFP, hFM, hsw, hDD, hζ⟩
  · rw [LocalConfiguration.jetNormSq, LocalConfiguration.jetNormSq, sum_iteratedCovariantDerivNormSq_fieldStrength_blowUp P hP D z lam pq hD hez hlam hp hq k y hy,
      iteratedCovariantDerivNormSq_spinor_blowUp P hP D z lam pq hD hez hlam hp hq k y hy]
    ring
  · rw [fieldStrengthNormSq_eq_norm_sq, fieldStrengthNormSq_eq_norm_sq, hFn]
    ring

instance instFactBlowUpRescaling
    [Fact CovariantJetBlowUpScaling] [Fact RescalingProperties] [Fact FieldEquationTransitionCovariance] [Fact RepresentationBracketIdentities] [Fact LeftRightMulIsDoubleCover] : Fact LocalConfigurationBlowUpScaling :=
  ⟨localConfigurationBlowUpScaling_holds⟩

end MonopoleEquations
