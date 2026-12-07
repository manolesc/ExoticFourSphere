import MonopoleEquations.RadialAndCylinderGauges.ExponentialActionSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace BranchedFrameRegularity
open PlanarFieldEquations

variable [Fact LeftHalfPlaneExpBoundCalculus] [Fact TorusGaugeCylinderProperties] [Fact BranchedCylinderCoverProperties] [Fact CylinderCoverProperties] [Fact GaugeActionCoordFormulas]
variable {y : Fin 4 → ℝ} {c : ℂ → FieldSpace}

theorem contDiff_toCylinderFrame_of_contDiffOn (hsm : ContDiffOn ℝ ∞ c puncturedPlane) : ContDiff ℝ ∞ (toCylinderFrame c) := ((Fact.out : CylinderCoverProperties).2.1 c).2.2.2.2.1 hsm

theorem contDiff_toCylinderFrameOfBranched_toBranchedFrame (hy : y ∈ allTypes) (hsm : ContDiffOn ℝ ∞ c puncturedPlane) (heq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) :
    ContDiff ℝ ∞ (toCylinderFrameOfBranched (toBranchedFrame y c)) := ((Fact.out : BranchedCylinderCoverProperties).2.1 (toBranchedFrame y c)).2.2.2.1 (toBranchedFrame_contDiffOn_and_eq_gaugeAction hy hsm heq).1

theorem contDiff_potentialIm_toCylinderFrameOfBranched (hy : y ∈ allTypes) (hsm : ContDiffOn ℝ ∞ c puncturedPlane) (heq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) :
    ContDiff ℝ ∞ (potentialIm (cylinderMetric 0) (toCylinderFrameOfBranched (toBranchedFrame y c))) :=
  contDiffOn_univ.1 (contDiffOn_potentialIm cylinderMetric_zero_isSmoothPositiveOn_univ.contDiffOn_logConformalFactor (contDiff_toCylinderFrameOfBranched_toBranchedFrame hy hsm heq).contDiffOn)

theorem expBounded_potentialIm_toCylinderFrameOfBranched (hy : y ∈ allTypes) (hsm : ContDiffOn ℝ ∞ c puncturedPlane) (heq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z)))
    {s₀ : ℝ} (hs0 : s₀ ≤ -2) {C0 : ℕ → ℝ}
    (hCAh : ExpBoundedOnLeftHalfPlane (1 / 10) (-2) C0 (fun w => potentialIm (cylinderMetric 0) (toCylinderFrame c) w + torusVector y)) :
    ∃ C, ExpBoundedOnLeftHalfPlane (1 / 10) s₀ C (potentialIm (cylinderMetric 0) (toCylinderFrameOfBranched (toBranchedFrame y c))) := by
  obtain ⟨hO, C3, h3⟩ := contDiff_and_expBounded_adjointAction_torusExpIm s₀ (-y)
  have hV : ContDiff ℝ ∞ (fun w => potentialIm (cylinderMetric 0) (toCylinderFrame c) w + torusVector y) :=
    (contDiffOn_univ.1 (contDiffOn_potentialIm cylinderMetric_zero_isSmoothPositiveOn_univ.contDiffOn_logConformalFactor (contDiff_toCylinderFrame_of_contDiffOn hsm).contDiffOn)).add contDiff_const
  obtain ⟨C5, h5⟩ := expBoundedOnLeftHalfPlane_bilinear hO hV h3 (expBoundedOnLeftHalfPlane_mono hCAh hs0) (ContinuousLinearMap.id ℝ (GaugeAlgebra →L[ℝ] GaugeAlgebra))
  rw [show (0 : ℝ) + 1 / 10 = 1 / 10 by norm_num] at h5
  have hfun : (fun w => (ContinuousLinearMap.id ℝ (GaugeAlgebra →L[ℝ] GaugeAlgebra)) (InfinitesimalGaugeAlgebra.adjointAction (torusExpIm (-y) w))
      (potentialIm (cylinderMetric 0) (toCylinderFrame c) w + torusVector y)) = potentialIm (cylinderMetric 0) (toCylinderFrameOfBranched (toBranchedFrame y c)) := by
    funext w; rw [(components_toBranchedFrame_eq_adjointAction hy hsm heq w).2.1]; rfl
  rw [hfun] at h5
  exact ⟨C5, h5⟩

theorem expBounded_comp_three_halves_mul_of_eq_smul {s₀ s₁ : ℝ} (hs : s₀ < s₁) {t : ℂ → ℝ} (ht : ContDiff ℝ ∞ t) {Ct : ℕ → ℝ} (hCt : ExpBoundedOnLeftHalfPlane 0 s₀ Ct t)
    (k : ℝ) {G : ℂ → GaugeAlgebra} (hG : ContDiff ℝ ∞ G) {C : ℕ → ℝ} (hCG : ExpBoundedOnLeftHalfPlane (1 / 10) s₀ C G) {f : ℂ → GaugeAlgebra}
    (hf' : ContDiff ℝ ∞ f) (hf : ∀ w : ℂ, w.re < s₁ → (k * (Real.exp (-(2 / 3) * w.re) * t w)) • G w = f w) :
    ∃ C, ExpBoundedOnLeftHalfPlane (3 / 20 - 1) (s₀ / (3 / 2)) C (fun w => f (((3 / 2 : ℝ) : ℂ) * w)) := by
  obtain ⟨Ce, he⟩ := expBoundedOnLeftHalfPlane_exp_mul_re s₀ (-(2 / 3))
  have hE : ContDiff ℝ ∞ (fun w : ℂ => Real.exp (-(2 / 3) * w.re)) :=
    (contDiff_const.mul Complex.reCLM.contDiff).exp
  obtain ⟨C6, h6⟩ := expBoundedOnLeftHalfPlane_bilinear hE ht he hCt (ContinuousLinearMap.mul ℝ ℝ)
  have h6s : ContDiff ℝ ∞ (fun w => ContinuousLinearMap.mul ℝ ℝ (Real.exp (-(2 / 3) * w.re)) (t w)) :=
    ((ContinuousLinearMap.mul ℝ ℝ).contDiff.comp hE).clm_apply ht
  obtain ⟨C7, h7⟩ := expBoundedOnLeftHalfPlane_linear h6s h6 (k • ContinuousLinearMap.id ℝ ℝ)
  have h7s := (k • ContinuousLinearMap.id ℝ ℝ).contDiff.comp h6s
  obtain ⟨C8, h8⟩ := expBoundedOnLeftHalfPlane_bilinear h7s hG h7 hCG (ContinuousLinearMap.lsmul ℝ ℝ)
  have h8s := ((ContinuousLinearMap.lsmul ℝ ℝ).contDiff.comp h7s).clm_apply hG
  have h9 := expBoundedOnLeftHalfPlane_congr (g := f) hs h8s h8 (fun w hw => by
    rw [← hf w hw]; simp [smul_eq_mul, mul_assoc])
  obtain ⟨C10, h10⟩ := expBoundedOnLeftHalfPlane_comp_mul hf' h9 (3 / 2) (by norm_num)
  rw [show (-(2 / 3 : ℝ) + 0 + 1 / 10) * (3 / 2) = 3 / 20 - 1 by norm_num] at h10
  exact ⟨C10, h10⟩

theorem expBounded_potentialRe_and_potentialIm_branchedCoverMetric (hy : y ∈ allTypes) (hsm : ContDiffOn ℝ ∞ c puncturedPlane) (heq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z)))
    {s₀ s₁ : ℝ} (hs : s₀ < s₁) (hA0 : ∀ w : ℂ, w.re < s₁ → potentialRe (cylinderMetric 0) (toCylinderFrame c) w = 0) {C : ℕ → ℝ}
    (hC : ExpBoundedOnLeftHalfPlane (1 / 10) s₀ C (potentialIm (cylinderMetric 0) (toCylinderFrameOfBranched (toBranchedFrame y c)))) :
    (∃ C, ExpBoundedOnLeftHalfPlane (3 / 20 - 1) (s₀ / (3 / 2)) C fun w => potentialRe branchedCoverMetric (toBranchedFrame y c) (Complex.exp w)) ∧
    (∃ C, ExpBoundedOnLeftHalfPlane (3 / 20 - 1) (s₀ / (3 / 2)) C fun w => potentialIm branchedCoverMetric (toBranchedFrame y c) (Complex.exp w)) := by
  have hFs := (toBranchedFrame_contDiffOn_and_eq_gaugeAction hy hsm heq).1
  have hsol : ∀ w : ℂ, w.re < s₁ →
      potentialRe branchedCoverMetric (toBranchedFrame y c) (expTwoThirds w) = (-(3 / 2) * (expTwoThirds w).im / ((expTwoThirds w).re ^ 2 + (expTwoThirds w).im ^ 2)) •
        potentialIm (cylinderMetric 0) (toCylinderFrameOfBranched (toBranchedFrame y c)) w ∧
      potentialIm branchedCoverMetric (toBranchedFrame y c) (expTwoThirds w) = ((3 / 2) * (expTwoThirds w).re / ((expTwoThirds w).re ^ 2 + (expTwoThirds w).im ^ 2)) •
        potentialIm (cylinderMetric 0) (toCylinderFrameOfBranched (toBranchedFrame y c)) w := by
    intro w hw
    obtain ⟨hP, hQ⟩ := potential_toCylinderFrameOfBranched_eq_branchedCoverMetric (y := y) (c := c) w
    have hP0 : potentialRe (cylinderMetric 0) (toCylinderFrameOfBranched (toBranchedFrame y c)) w = 0 := by rw [(components_toBranchedFrame_eq_adjointAction hy hsm heq w).1, hA0 w hw, map_zero]
    have hn : (expTwoThirds w).re ^ 2 + (expTwoThirds w).im ^ 2 ≠ 0 := by rw [expTwoThirds_re_sq_add_im_sq]; positivity
    exact eq_smul_of_polarComponents_eq_zero _ _ _ _ _ _ hn hP hQ hP0
  have hesc : ∀ (f : ℂ → GaugeAlgebra), (fun w => f (expTwoThirds (((3 / 2 : ℝ) : ℂ) * w))) = fun w => f (Complex.exp w) := by
    intro f; funext w; rw [expTwoThirds_three_halves_mul]
  have cs : ContDiff ℝ ∞ (fun w : ℂ => 2 / 3 * w.im) := contDiff_const.mul Complex.imCLM.contDiff
  obtain ⟨⟨Cs, hCs⟩, Cc, hCc⟩ : (∃ C, ExpBoundedOnLeftHalfPlane 0 s₀ C fun w : ℂ => Real.sin (2 / 3 * w.im)) ∧
      ∃ C, ExpBoundedOnLeftHalfPlane 0 s₀ C fun w : ℂ => Real.cos (2 / 3 * w.im) := ⟨expBoundedOnLeftHalfPlane_sin_mul_im s₀ _, expBoundedOnLeftHalfPlane_cos_mul_im s₀ _⟩
  constructor
  · have hf' : ContDiff ℝ ∞ (fun w => potentialRe branchedCoverMetric (toBranchedFrame y c) (expTwoThirds w)) :=
      (contDiffOn_potentialRe (branchedCoverMetric_isSmoothPositiveOn_univ.contDiffOn_logConformalFactor.mono (Set.subset_univ _)) hFs).comp_contDiff contDiff_expTwoThirds expTwoThirds_mem_puncturedPlane
    have := expBounded_comp_three_halves_mul_of_eq_smul hs cs.sin hCs (-(3 / 2)) (contDiff_potentialIm_toCylinderFrameOfBranched hy hsm heq) hC hf' (fun w hw => by
      rw [(hsol w hw).1, expTwoThirds_im_div_normSq])
    rwa [hesc] at this
  · have hf' : ContDiff ℝ ∞ (fun w => potentialIm branchedCoverMetric (toBranchedFrame y c) (expTwoThirds w)) :=
      (contDiffOn_potentialIm (branchedCoverMetric_isSmoothPositiveOn_univ.contDiffOn_logConformalFactor.mono (Set.subset_univ _)) hFs).comp_contDiff contDiff_expTwoThirds expTwoThirds_mem_puncturedPlane
    have := expBounded_comp_three_halves_mul_of_eq_smul hs cs.cos hCc (3 / 2) (contDiff_potentialIm_toCylinderFrameOfBranched hy hsm heq) hC hf' (fun w hw => by
      rw [(hsol w hw).2, expTwoThirds_re_div_normSq])
    rwa [hesc] at this

end BranchedFrameRegularity
end MonopoleEquations
