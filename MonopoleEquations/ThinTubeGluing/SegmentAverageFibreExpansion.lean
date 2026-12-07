import MonopoleEquations.ThinTubeGluing.FibreCutoff
open scoped ContDiff Topology Interval
open MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
namespace FibreCutoffExpansion
open NonlinearCompositionEstimate

variable {W₀ W : Type} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [FiniteDimensional ℝ W₀]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

abbrev ProdCoordinateSpace (W₀ W : Type) [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [FiniteDimensional ℝ W₀]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ (W₀ × W)))

def prodEquivCoordinateSpace : (W₀ × W) ≃L[ℝ] ProdCoordinateSpace W₀ W := toEuclidean

def scaleSnd (t : ℝ) (z : ProdCoordinateSpace W₀ W) : ProdCoordinateSpace W₀ W := prodEquivCoordinateSpace ((prodEquivCoordinateSpace.symm z).1, t • (prodEquivCoordinateSpace.symm z).2)

theorem contDiff_scaleSnd : ContDiff ℝ ∞ (fun q : ℝ × (RealFourSpace × ProdCoordinateSpace W₀ W) => (q.2.1, scaleSnd q.1 q.2.2)) := by
  unfold scaleSnd; fun_prop

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def fderivInSnd (G : RealFourSpace × ProdCoordinateSpace W₀ W → V) (p : RealFourSpace × ProdCoordinateSpace W₀ W) : W →L[ℝ] V :=
  fderiv ℝ G p ∘L ContinuousLinearMap.inr ℝ RealFourSpace (ProdCoordinateSpace W₀ W) ∘L
    ((prodEquivCoordinateSpace : (W₀ × W) ≃L[ℝ] ProdCoordinateSpace W₀ W) : (W₀ × W) →L[ℝ] ProdCoordinateSpace W₀ W) ∘L ContinuousLinearMap.inr ℝ W₀ W

def segmentAverageFDerivSnd (G : RealFourSpace × ProdCoordinateSpace W₀ W → V) (p : RealFourSpace × ProdCoordinateSpace W₀ W) : W →L[ℝ] V :=
  ∫ t in (0:ℝ)..1, fderivInSnd G (p.1, scaleSnd t p.2)

theorem contDiffOn_segmentAverageFDerivSnd_and_expansion {U : Set RealFourSpace} (hU : IsOpen U) {G : RealFourSpace × ProdCoordinateSpace W₀ W → V}
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (segmentAverageFDerivSnd G) (U ×ˢ univ) ∧
      ∀ x ∈ U, ∀ z, G (x, z) = G (x, scaleSnd 0 z) + segmentAverageFDerivSnd G (x, z) (prodEquivCoordinateSpace.symm z).2 := by
  have hO : IsOpen (U ×ˢ (univ : Set (ProdCoordinateSpace W₀ W))) := hU.prod isOpen_univ
  have hpf : ContDiffOn ℝ ∞ (fderivInSnd G) (U ×ˢ univ) :=
    (hG.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_comp contDiffOn_const
  have hdiff : ∀ p ∈ U ×ˢ (univ : Set (ProdCoordinateSpace W₀ W)), DifferentiableAt ℝ G p := fun p hp =>
    (hG.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  refine ⟨?_, ?_⟩
  · have hF : ContDiffOn ℝ ∞ (fun q : ℝ × (RealFourSpace × ProdCoordinateSpace W₀ W) => fderivInSnd G (q.2.1, scaleSnd q.1 q.2.2))
        (univ ×ˢ (U ×ˢ univ)) :=
      hpf.comp contDiff_scaleSnd.contDiffOn (by rintro ⟨t, x, z⟩ ⟨-, hx, -⟩; exact ⟨hx, mem_univ _⟩)
    exact NonlinearCompositionEstimate.contDiffOn_intervalIntegral_param (isOpen_univ.prod hO) hO hF (fun q hq => ⟨mem_univ _, hq.2⟩)
  · intro x hx z
    have hmem : ∀ t : ℝ, (x, scaleSnd t z) ∈ U ×ˢ (univ : Set (ProdCoordinateSpace W₀ W)) := fun t => ⟨hx, mem_univ _⟩
    have hc : Continuous fun t : ℝ => (x, scaleSnd t z) :=
      (contDiff_scaleSnd (W₀ := W₀) (W := W)).continuous.comp (by fun_prop : Continuous fun t : ℝ => (t, (x, z)))
    have hcont : Continuous fun t : ℝ => fderivInSnd G (x, scaleSnd t z) :=
      hpf.continuousOn.comp_continuous hc hmem
    have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G (x, scaleSnd t z)) (fderivInSnd G (x, scaleSnd t z) (prodEquivCoordinateSpace.symm z).2) t := by
      intro t
      have h0 : HasDerivAt (fun t : ℝ => ((prodEquivCoordinateSpace.symm z).1, t • (prodEquivCoordinateSpace.symm z).2))
          ((0 : W₀), (1 : ℝ) • (prodEquivCoordinateSpace.symm z).2) t :=
        (hasDerivAt_const t _).prodMk ((hasDerivAt_id t).smul_const _)
      have h1 : HasDerivAt (fun t : ℝ => (x, scaleSnd t z))
          ((0 : RealFourSpace), prodEquivCoordinateSpace ((0 : W₀), (1 : ℝ) • (prodEquivCoordinateSpace.symm z).2)) t := by
        unfold scaleSnd
        exact (hasDerivAt_const t x).prodMk ((prodEquivCoordinateSpace (W₀ := W₀) (W := W)).hasFDerivAt.comp_hasDerivAt t h0)
      have h2 := (hdiff _ (hmem t)).hasFDerivAt.comp_hasDerivAt t h1
      simpa [fderivInSnd, Function.comp_def] using h2
    have hI : IntervalIntegrable (fun t : ℝ => fderivInSnd G (x, scaleSnd t z)) volume 0 1 :=
      hcont.intervalIntegrable 0 1
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      ((hcont.clm_apply continuous_const).intervalIntegrable 0 1)
    have happ : segmentAverageFDerivSnd G (x, z) (prodEquivCoordinateSpace.symm z).2 = ∫ t in (0:ℝ)..1, fderivInSnd G (x, scaleSnd t z) (prodEquivCoordinateSpace.symm z).2 :=
      ContinuousLinearMap.intervalIntegral_apply hI _
    have h1 : scaleSnd 1 z = z := by simp [scaleSnd]
    rw [happ, hFTC, h1]; abel
end

theorem prodEquivCoordinateSpace_symm_apply_apply (w : W₀) (f : W) : (prodEquivCoordinateSpace (W₀ := W₀) (W := W)).symm (prodEquivCoordinateSpace (w, f)) = (w, f) :=
  ContinuousLinearEquiv.symm_apply_apply _ _

theorem prodEquivCoordinateSpace_symm_scaleSnd_zero (w : W₀) (f : W) : (prodEquivCoordinateSpace (W₀ := W₀) (W := W)).symm (scaleSnd 0 (prodEquivCoordinateSpace (w, f))) = (w, 0) := by
  simp [scaleSnd]

theorem integralJetNormSq_prodEquivCoordinateSpace_le [Fact LocalJetEstimates] {L O : Set RealFourSpace} (hL : IsCompact L) (hO : IsOpen O) (hLO : L ⊆ O) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (w : RealFourSpace → W₀) (f : RealFourSpace → W), ContDiffOn ℝ ∞ w O → ContDiffOn ℝ ∞ f O →
      ContDiffOn ℝ ∞ (fun y => prodEquivCoordinateSpace (w y, f y)) O ∧
      integralJetNormSq L k (fun y => prodEquivCoordinateSpace (w y, f y)) ≤ C * (integralJetNormSq L k w + integralJetNormSq L k f) := by
  set L₁ : W₀ →L[ℝ] ProdCoordinateSpace W₀ W :=
    ((prodEquivCoordinateSpace : (W₀ × W) ≃L[ℝ] ProdCoordinateSpace W₀ W) : (W₀ × W) →L[ℝ] ProdCoordinateSpace W₀ W) ∘L ContinuousLinearMap.inl ℝ W₀ W
  set L₂ : W →L[ℝ] ProdCoordinateSpace W₀ W :=
    ((prodEquivCoordinateSpace : (W₀ × W) ≃L[ℝ] ProdCoordinateSpace W₀ W) : (W₀ × W) →L[ℝ] ProdCoordinateSpace W₀ W) ∘L ContinuousLinearMap.inr ℝ W₀ W
  obtain ⟨C1, hC1⟩ := ((Fact.out : LocalJetEstimates) W₀ (ProdCoordinateSpace W₀ W) (ProdCoordinateSpace W₀ W) L O k hL hO hLO).1
    (fun _ => L₁) contDiffOn_const
  obtain ⟨C2, hC2⟩ := ((Fact.out : LocalJetEstimates) W (ProdCoordinateSpace W₀ W) (ProdCoordinateSpace W₀ W) L O k hL hO hLO).1
    (fun _ => L₂) contDiffOn_const
  set M := max (max C1 C2) 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  refine ⟨2 * M, by positivity, fun w f hw hf => ?_⟩
  have hw' : ContDiffOn ℝ ∞ (fun y => L₁ (w y)) O := L₁.contDiff.comp_contDiffOn hw
  have hf' : ContDiffOn ℝ ∞ (fun y => L₂ (f y)) O := L₂.contDiff.comp_contDiffOn hf
  have hsum : (fun y => prodEquivCoordinateSpace (w y, f y)) = (fun y => L₁ (w y)) + (fun y => L₂ (f y)) := by
    funext y
    simp only [L₁, L₂, Pi.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe, ← map_add, Prod.mk_add_mk,
      add_zero, zero_add]
  have h5 := ((Fact.out : LocalJetEstimates) (ProdCoordinateSpace W₀ W) (ProdCoordinateSpace W₀ W) (ProdCoordinateSpace W₀ W) L O k hL hO hLO).2.2.2.2 _ _ hw' hf'
  have i1 : integralJetNormSq L k (fun y => L₁ (w y)) ≤ M * integralJetNormSq L k w := by
    unfold integralJetNormSq
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => jetNormSq_nonneg k _ x)
      ((integrableOn_jetNormSq hL hO hLO k hw).const_mul M) ((ae_restrict_iff' hL.measurableSet).2
        (Filter.Eventually.of_forall fun x hx => ?_))
    exact (hC1 w hw x hx).trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _))
      (jetNormSq_nonneg k w x))
  have i2 : integralJetNormSq L k (fun y => L₂ (f y)) ≤ M * integralJetNormSq L k f := by
    unfold integralJetNormSq
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => jetNormSq_nonneg k _ x)
      ((integrableOn_jetNormSq hL hO hLO k hf).const_mul M) ((ae_restrict_iff' hL.measurableSet).2
        (Filter.Eventually.of_forall fun x hx => ?_))
    exact (hC2 f hf x hx).trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _))
      (jetNormSq_nonneg k f x))
  refine ⟨hsum ▸ hw'.add hf', ?_⟩
  rw [hsum]
  calc integralJetNormSq L k ((fun y => L₁ (w y)) + fun y => L₂ (f y))
      ≤ 2 * integralJetNormSq L k (fun y => L₁ (w y)) + 2 * integralJetNormSq L k (fun y => L₂ (f y)) := h5.2.2.1
    _ ≤ 2 * (M * integralJetNormSq L k w) + 2 * (M * integralJetNormSq L k f) := by linarith
    _ = 2 * M * (integralJetNormSq L k w + integralJetNormSq L k f) := by ring

end FibreCutoffExpansion
end MonopoleEquations
