import MonopoleEquations.ExponentialDecay.SmoothBoundedPerturbation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PolynomialPerturbationJets
open PlanarFieldEquations

theorem doubletCouplings_pos {t₀ t' : ℝ} (h0 : 1 ≤ t₀) (h1 : 2 < t') (α : GaugeFactor 2 2) : 0 < doubletCouplings t₀ t' α := by
  rcases α with i | i <;> fin_cases i <;> simp [doubletCouplings] <;> linarith

theorem doubletCouplings_le {t₀ t' : ℝ} (h0 : 1 ≤ t₀) (h1 : 2 < t') (α : GaugeFactor 2 2) : doubletCouplings t₀ t' α ≤ 1 + t₀ + t' := by
  rcases α with i | i <;> fin_cases i <;> simp [doubletCouplings] <;> linarith

theorem couplingWeightedNormSq_nonneg {t₀ t' : ℝ} (h0 : 1 ≤ t₀) (h1 : 2 < t') (η : SelfDualTensor GaugeAlgebra) : 0 ≤ couplingWeightedNormSq (doubletCouplings t₀ t') η :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (doubletCouplings_pos h0 h1 _).le

theorem defectDensity_nonneg {t₀ t' : ℝ} (h0 : 1 ≤ t₀) (h1 : 2 < t') (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) :
    0 ≤ planarDefectDensity t₀ t' m c z := by
  unfold planarDefectDensity
  have hq := (QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp t₀ t' (c z).snd).2 h0 h1.le
  have hn := couplingWeightedNormSq_nonneg h0 h1 (antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z))
  exact add_nonneg (add_nonneg (add_nonneg (by positivity) hn) hq) (by positivity)

theorem sum_norm_sq_le_couplingWeightedNormSq {t₀ t' : ℝ} (h0 : 1 ≤ t₀) (h1 : 2 < t') (η : SelfDualTensor GaugeAlgebra) :
    ∑ a, ‖η a‖ ^ 2 ≤ (1 + t₀ + t') * couplingWeightedNormSq (doubletCouplings t₀ t') η := by
  unfold couplingWeightedNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  have ht := doubletCouplings_pos h0 h1 α.factor
  have hT := doubletCouplings_le h0 h1 α.factor
  rw [mul_div_assoc', le_div_iff₀ ht]
  nlinarith [sq_nonneg (η a α)]

theorem isSmoothPositiveOn_normalizedHyperbolicProductMetric [Fact NormalizedMetricIdentities] (z₀ : ℂ) (U : Set ℂ) (hU : IsOpen U) : (normalizedHyperbolicProductMetric z₀).IsSmoothPositiveOn U := by
  have h := ((Fact.out : NormalizedMetricIdentities) z₀).1
  exact ⟨hU, h.contDiffOn_logConformalFactor.mono (Set.subset_univ _), h.contDiffOn_firstFiberWarp.mono (Set.subset_univ _), h.contDiffOn_secondFiberWarp.mono (Set.subset_univ _),
    fun z _ => h.fiberWarps_pos z (Set.mem_univ _)⟩

theorem localConfigurationOnDisc_isSmooth [Fact NormalizedMetricIdentities] [Fact WarpedFrameFormulas] {t₀ t' U₀ b : ℝ} {z₀ : ℂ} {c : ℂ → FieldSpace} {e : ℂ → BoundedPolynomialMap}
    (hD : SmallDefectDiscSolution t₀ t' U₀ b z₀ c e) : (localConfigurationOnDisc z₀ c).IsSmooth := by
  have hc : ContDiffOn ℝ ∞ (fun x => c (planeComplexCoord x)) (planeComplexCoord ⁻¹' ball z₀ 5) :=
    hD.contDiffOn_field.comp complexCoordL.contDiff.contDiffOn (fun x hx => hx)
  refine ⟨((Fact.out : WarpedFrameFormulas) (normalizedHyperbolicProductMetric z₀) (ball z₀ 5) (isSmoothPositiveOn_normalizedHyperbolicProductMetric z₀ _ isOpen_ball)).1, ?_, ?_⟩
  · exact (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc
  · exact (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc

end PolynomialPerturbationJets
end MonopoleEquations
