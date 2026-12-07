import MonopoleEquations.ThinTubeGluing.GaugeExpansionFieldPair
open scoped ContDiff Topology
open MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeExponentialExpansion

variable {W₀ W W' : Type} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [FiniteDimensional ℝ W₀]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem exists_integralJetNormSq_apply_le_sq_add [Fact JetNormCompositionEstimate] [Fact LocalJetEstimates] {K K' U₀ : Set RealFourSpace} (hN : CompactNesting K K' U₀) {k : ℕ} (hk : 8 ≤ k)
    (F : W₀ → W →L[ℝ] W') (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) :
    ∃ θ > 0, ∃ C, 0 ≤ C ∧ ∀ (U : Set RealFourSpace) (η : RealFourSpace → W₀) (f : RealFourSpace → W), IsOpen U → K' ⊆ U →
      ContDiffOn ℝ ∞ η U → ContDiffOn ℝ ∞ f U → integralJetNormSq K' k η ≤ θ → integralJetNormSq K' k f ≤ θ →
      integralJetNormSq K k (fun x => F (η x) (f x)) ≤ C * (integralJetNormSq K' k η + integralJetNormSq K' k f) ^ 2 := by
  obtain ⟨K₁, hK₁, hKK₁, hK₁K'⟩ := exists_isCompact_interior_between hN.isCompact_inner hN.subset_interior
  have hN1 : CompactNesting K K₁ (interior K') := ⟨hN.isCompact_inner, hK₁, isOpen_interior, hKK₁, hK₁K'⟩
  let n : RealFourSpace × OrthogonalSum W₀ W → W' := fun p => F (orthogonalSumFst W₀ W p.2) (orthogonalSumSnd W₀ W p.2)
  have hnc : ContDiff ℝ ∞ n :=
    (hF.comp ((orthogonalSumFst W₀ W).contDiff.comp contDiff_snd)).clm_apply ((orthogonalSumSnd W₀ W).contDiff.comp contDiff_snd)
  have hn0 : ∀ x ∈ interior K', n (x, 0) = 0 := fun x _ => by simp [n, hF0]
  obtain ⟨θ₁, hθ₁, C₁, hC₁, hL⟩ :=
    (Fact.out : JetNormCompositionEstimate) (OrthogonalSum W₀ W) W' K K₁ (interior K') k 1 n hN1 hk one_pos hnc.contDiffOn hn0
  have hd : ∀ x ∈ interior K', fderiv ℝ (fun w => n (x, w)) 0 = 0 := by
    intro x _
    have h1 : HasFDerivAt (fun w : OrthogonalSum W₀ W => F (orthogonalSumFst W₀ W w)) ((fderiv ℝ F 0).comp (orthogonalSumFst W₀ W)) 0 := by
      have := ((hF.differentiable (by simp)).differentiableAt (x := orthogonalSumFst W₀ W 0)).hasFDerivAt.comp
        (0 : OrthogonalSum W₀ W) (orthogonalSumFst W₀ W).hasFDerivAt
      have h0 : orthogonalSumFst W₀ W 0 = 0 := map_zero _
      rw [h0] at this
      exact this
    have h2 := h1.clm_apply (orthogonalSumSnd W₀ W).hasFDerivAt
    have e : (fun w => n (x, w)) = fun w : OrthogonalSum W₀ W => F (orthogonalSumFst W₀ W w) (orthogonalSumSnd W₀ W w) := rfl
    rw [e, h2.fderiv]
    ext v
    simp [hF0]
  refine ⟨θ₁ / 4, by positivity, 4 * C₁, by positivity, fun U η f hU hKU hη hf hηθ hfθ => ?_⟩
  have hUi : interior K' ⊆ U := interior_subset.trans hKU
  have hp := contDiffOn_fieldPair hη hf
  have hK₁K'' : K₁ ⊆ K' := hK₁K'.trans interior_subset
  have hpK : integralJetNormSq K₁ k (fieldPair η f) ≤ 2 * integralJetNormSq K' k η + 2 * integralJetNormSq K' k f := by
    refine (integralJetNormSq_fieldPair_le hK₁ hU (hK₁K''.trans hKU) hη hf k).trans ?_
    have a1 := NonlinearCompositionEstimate.integralJetNormSq_mono_set hN.isCompact_outer hU hKU hK₁K'' k hη
    have a2 := NonlinearCompositionEstimate.integralJetNormSq_mono_set hN.isCompact_outer hU hKU hK₁K'' k hf
    linarith
  obtain ⟨-, -, hq⟩ := hL (fieldPair η f) (hp.mono hUi) (by linarith)
  have hq' := hq hd
  have e : (fun x => n (x, fieldPair η f x)) = fun x => F (η x) (f x) := rfl
  rw [e] at hq'
  refine hq'.trans ?_
  have h0 := NonlinearCompositionEstimate.integralJetNormSq_nonneg K₁ k (fieldPair η f)
  have hsq : integralJetNormSq K₁ k (fieldPair η f) ^ 2 ≤ (2 * integralJetNormSq K' k η + 2 * integralJetNormSq K' k f) ^ 2 := pow_le_pow_left₀ h0 hpK 2
  nlinarith

set_option maxHeartbeats 1000000 in
theorem exists_integralJetNormSq_apply_le_sq_of_fderiv_zero [Fact JetNormCompositionEstimate] [Fact LocalJetEstimates] [Fact JetProductRuleBound] {K K' U₀ : Set RealFourSpace} (hN : CompactNesting K K' U₀) {k : ℕ}
    (hk : 8 ≤ k) (F : W₀ → W →L[ℝ] W') (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (hF1 : fderiv ℝ F 0 = 0)
    (M : ℝ) : ∃ θ > 0, ∃ C, 0 ≤ C ∧ ∀ (U : Set RealFourSpace) (η : RealFourSpace → W₀) (P : RealFourSpace → W), IsOpen U → K' ⊆ U →
      ContDiffOn ℝ ∞ η U → ContDiffOn ℝ ∞ P U → integralJetNormSq K' k η ≤ θ → DeckPeriodicTubeSolutions.JetNormLeOn K' k M P →
      integralJetNormSq K k (fun x => F (η x) (P x)) ≤ C * integralJetNormSq K' k η ^ 2 := by
  obtain ⟨K₁, hK₁, hKK₁, hK₁K'⟩ := exists_isCompact_interior_between hN.isCompact_inner hN.subset_interior
  have hN1 : CompactNesting K K₁ (interior K') := ⟨hN.isCompact_inner, hK₁, isOpen_interior, hKK₁, hK₁K'⟩
  let n : RealFourSpace × W₀ → NonlinearCompositionEstimate.ContinuousLinearMapCoordSpace W W' := fun p => toEuclidean (F p.2)
  have hTF : ContDiff ℝ ∞ (fun w => toEuclidean (F w)) := (toEuclidean : (W →L[ℝ] W') ≃L[ℝ] NonlinearCompositionEstimate.ContinuousLinearMapCoordSpace W W').contDiff.comp hF
  have hnc : ContDiff ℝ ∞ n := hTF.comp contDiff_snd
  have hn0 : ∀ x ∈ interior K', n (x, 0) = 0 := fun x _ => by simp [n, hF0]
  obtain ⟨θ₁, hθ₁, C₁, hC₁, hL⟩ :=
    (Fact.out : JetNormCompositionEstimate) W₀ (NonlinearCompositionEstimate.ContinuousLinearMapCoordSpace W W') K K₁ (interior K') k 1 n hN1 hk one_pos hnc.contDiffOn hn0
  have hd : ∀ x ∈ interior K', fderiv ℝ (fun w => n (x, w)) 0 = 0 := by
    intro x _
    have h := ((toEuclidean : (W →L[ℝ] W') ≃L[ℝ] NonlinearCompositionEstimate.ContinuousLinearMapCoordSpace W W').toContinuousLinearMap.hasFDerivAt (x := F 0)).comp (0 : W₀)
      ((hF.differentiable (by simp)).differentiableAt (x := 0)).hasFDerivAt
    have e : (fun w => n (x, w)) = ⇑(toEuclidean : (W →L[ℝ] W') ≃L[ℝ] NonlinearCompositionEstimate.ContinuousLinearMapCoordSpace W W').toContinuousLinearMap ∘ F := rfl
    rw [e, h.fderiv, hF1]
    simp
  obtain ⟨Cm, hCm0, hCm⟩ := exists_integralJetNormSq_clm_apply_le (W := NonlinearCompositionEstimate.ContinuousLinearMapCoordSpace W W') (W' := W') k
  refine ⟨θ₁, hθ₁, Cm * (‖NonlinearCompositionEstimate.coordSpaceEval W W'‖ * M) ^ 2 * C₁, by positivity, ?_⟩
  intro U η P hU hKU hη hP hηθ hPM
  have hUi : interior K' ⊆ U := interior_subset.trans hKU
  have hK₁K'' : K₁ ⊆ K' := hK₁K'.trans interior_subset
  have hKK' : K ⊆ K' := hN.subset_interior.trans interior_subset
  have hnf : ContDiffOn ℝ ∞ (fun x => toEuclidean (F (η x))) U := hTF.comp_contDiffOn hη
  have hb : ContDiffOn ℝ ∞ (fun y => NonlinearCompositionEstimate.coordSpaceEval W W' (P y)) U :=
    (NonlinearCompositionEstimate.coordSpaceEval W W').contDiff.comp_contDiffOn hP
  have hbM : ∀ x ∈ K, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun y => NonlinearCompositionEstimate.coordSpaceEval W W' (P y)) x‖ ≤
      ‖NonlinearCompositionEstimate.coordSpaceEval W W'‖ * M := fun x hx => jetNormLeOn_clm_comp (NonlinearCompositionEstimate.coordSpaceEval W W') hU hKU hP hPM x (hKK' hx)
  have heq : (fun x => F (η x) (P x)) = fun y => NonlinearCompositionEstimate.coordSpaceEval W W' (P y) (toEuclidean (F (η y))) :=
    funext fun y => (NonlinearCompositionEstimate.coordSpaceEval_apply (P y) (F (η y))).symm
  rw [heq]
  have hm := hCm K U _ _ _ hN.isCompact_inner hU (hKK'.trans hKU) hnf hb hbM
  refine hm.trans ?_
  obtain ⟨-, -, hq⟩ := hL η (hη.mono hUi)
    ((NonlinearCompositionEstimate.integralJetNormSq_mono_set hN.isCompact_outer hU hKU hK₁K'' k hη).trans hηθ)
  have hq' := hq hd
  have e2 : (fun x => n (x, η x)) = fun x => toEuclidean (F (η x)) := rfl
  rw [e2] at hq'
  have h0 := NonlinearCompositionEstimate.integralJetNormSq_nonneg K₁ k η
  have h1 := NonlinearCompositionEstimate.integralJetNormSq_mono_set hN.isCompact_outer hU hKU hK₁K'' k hη
  have hsq : integralJetNormSq K₁ k η ^ 2 ≤ integralJetNormSq K' k η ^ 2 := pow_le_pow_left₀ h0 h1 2
  have hc : 0 ≤ Cm * (‖NonlinearCompositionEstimate.coordSpaceEval W W'‖ * M) ^ 2 := by positivity
  calc Cm * (‖NonlinearCompositionEstimate.coordSpaceEval W W'‖ * M) ^ 2 * integralJetNormSq K k (fun x => toEuclidean (F (η x)))
      ≤ Cm * (‖NonlinearCompositionEstimate.coordSpaceEval W W'‖ * M) ^ 2 * (C₁ * integralJetNormSq K₁ k η ^ 2) := mul_le_mul_of_nonneg_left hq' hc
    _ ≤ Cm * (‖NonlinearCompositionEstimate.coordSpaceEval W W'‖ * M) ^ 2 * (C₁ * integralJetNormSq K' k η ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hC₁) hc
    _ = _ := by ring

end GaugeExponentialExpansion
end MonopoleEquations
