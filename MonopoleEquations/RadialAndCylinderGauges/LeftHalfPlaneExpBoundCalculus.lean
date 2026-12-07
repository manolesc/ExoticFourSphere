import MonopoleEquations.RadialAndCylinderGauges.TorusExpDerivBounds
open scoped ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace LeftHalfPlaneExpBounds
open PlanarFieldEquations

lemma exists_expBounded_torusExp_im (hder : ∀ y θ, HasDerivAt (torusExp y) (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y θ) θ)
    (hT : ∀ y, ContDiff ℝ ∞ (torusExp y)) (y : Fin 4 → ℝ) (s₀ : ℝ) :
    ∃ C, ExpBoundedOnLeftHalfPlane 0 s₀ C fun w : ℂ => torusExp y w.im := by
  have hfun : (fun w : ℂ => torusExp y w.im) = fun w => torusExp y (Complex.imCLM w) := by
    funext w; simp
  rw [hfun]
  exact ⟨_, expBoundedOnLeftHalfPlane_comp_clm (hT y) _ (fun j θ => norm_iteratedFDeriv_le_norm_pow_of_hasDerivAt (hder y) (norm_torusExp_le_one y) j θ) Complex.imCLM s₀⟩

lemma exists_expBounded_fieldSymmetryAction_rotationLift (hder : ∀ y θ, HasDerivAt (torusExp y) (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y θ) θ)
    (hT : ∀ y, ContDiff ℝ ∞ (torusExp y)) (hX : ContDiff ℝ ∞ (fieldSymmetryAction : SpinGaugeMonoid 2 2 → _)) (b : ℝ)
    (y : Fin 4 → ℝ) (s₀ : ℝ) :
    ∃ C, ExpBoundedOnLeftHalfPlane 0 s₀ C (fun w : ℂ => fieldSymmetryAction (rotationLift (b * w.im) (torusExp y w.im))) := by
  have hfun : (fun w : ℂ => fieldSymmetryAction (rotationLift (b * w.im) (torusExp y w.im))) =
      fun w => (fun θ => fieldSymmetryAction (rotatedTorusElement b y θ)) (Complex.imCLM w) := by
    funext w; simp [rotatedTorusElement]
  rw [hfun]
  obtain ⟨M, hM⟩ := exists_norm_iteratedFDeriv_fieldSymmetryAction_le hder hT hX b y
  exact ⟨_, expBoundedOnLeftHalfPlane_comp_clm (hX.comp (contDiff_rotatedTorusElement hT b y)) M hM Complex.imCLM s₀⟩

end LeftHalfPlaneExpBounds
open LeftHalfPlaneExpBounds PlanarFieldEquations

theorem leftHalfPlaneExpBoundCalculus_holds [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties] : LeftHalfPlaneExpBoundCalculus := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hder, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hX, _⟩ :=
    (Fact.out : FrameChangeActionProperties)
  obtain ⟨_, _, _, _, _, hcd, _⟩ := (Fact.out : TypeClassificationProperties)
  have hT : ∀ y, ContDiff ℝ ∞ (torusExp y) := fun y => (hcd y).1
  intro A _ _ _ A' _ _ _ A'' _ _ _ s₀ s₁ hs
  refine ⟨?_, fun b => exists_expBoundedOnLeftHalfPlane_exp_mul_re b s₀, fun y => exists_expBounded_torusExp_im hder hT y s₀, fun b y => exists_expBounded_fieldSymmetryAction_rotationLift hder hT hX b y s₀,
    fun b => exists_expBoundedOnLeftHalfPlane_cos_sin_mul_im b s₀⟩
  intro a a' f C hf h
  refine ⟨fun ha => ⟨_, expBounded_mono_exponent h ha⟩, ?_, fun L => ⟨_, expBounded_comp_continuousLinearMap hs hf h L⟩,
    fun g D hg hgD => ⟨_, expBoundedOnLeftHalfPlane_add hs hf h hg hgD⟩, fun L g D hg hgD => ⟨_, expBoundedOnLeftHalfPlane_bilinear hs hf h hg hgD L⟩,
    fun g hfg => expBounded_congr hs h hfg, fun b hb => exists_expBoundedOnLeftHalfPlane_comp_mul hs hf h b hb⟩
  have hU := isOpen_re_lt s₁
  have hf' : ContDiffOn ℝ ∞ (fderiv ℝ f) {w : ℂ | w.re < s₁} := hf.fderiv_of_isOpen hU top_add_one_le_top
  set L1 := ContinuousLinearMap.apply ℝ A (1 : ℂ)
  set LI := ContinuousLinearMap.apply ℝ A Complex.I
  have h1 := expBounded_comp_continuousLinearMap hs hf' (expBoundedOnLeftHalfPlane_fderiv h) L1
  have h2 := expBounded_comp_continuousLinearMap hs hf' (expBoundedOnLeftHalfPlane_fderiv h) LI
  have e1 : (fun w => L1 (fderiv ℝ f w)) = derivAlongReal f := by funext w; simp [L1, derivAlongReal]
  have e2 : (fun w => LI (fderiv ℝ f w)) = derivAlongImag f := by funext w; simp [LI, derivAlongImag]
  rw [e1] at h1
  rw [e2] at h2
  have hC := nonneg_of_expBounded h
  refine ⟨fun j => (‖L1‖ + ‖LI‖) * C (j + 1), expBounded_of_le h1 fun j => ?_, expBounded_of_le h2 fun j => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg LI]) (hC _)
  · exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg L1]) (hC _)

instance instFactLeftHalfPlaneExpBoundCalculus [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties] : Fact LeftHalfPlaneExpBoundCalculus :=
  ⟨leftHalfPlaneExpBoundCalculus_holds⟩

end MonopoleEquations
