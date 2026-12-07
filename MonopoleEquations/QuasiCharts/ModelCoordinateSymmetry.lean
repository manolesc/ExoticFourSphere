import MonopoleEquations.QuasiCharts.ModelCoordinateDerivative
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace ModelFrameChange
open TubeModelGeometry

theorem hasFDerivAt_toLp {f : RealFourSpace → Fin 4 → ℝ} {L : Fin 4 → (RealFourSpace →L[ℝ] ℝ)} {x : RealFourSpace}
    (h : ∀ i, HasFDerivAt (fun y => f y i) (L i) x) :
    HasFDerivAt (fun y => (WithLp.toLp 2 (f y) : RealFourSpace)) (piLpCLM L) x :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.hasFDerivAt.comp x (hasFDerivAt_pi.2 h)

theorem inverse_comp_eq_comp_inverse {A A' T : RealFourSpace →L[ℝ] RealFourSpace} (hA : A.IsInvertible) (hA' : A'.IsInvertible)
    (h : A' ∘L T = T ∘L A) : A'.inverse ∘L T = T ∘L A.inverse := by
  calc A'.inverse ∘L T = A'.inverse ∘L (T ∘L (A ∘L A.inverse)) := by
        rw [hA.self_comp_inverse, ContinuousLinearMap.comp_id]
    _ = (A'.inverse ∘L A') ∘L (T ∘L A.inverse) := by
        rw [← ContinuousLinearMap.comp_assoc T, ← h]; rfl
    _ = T ∘L A.inverse := by rw [hA'.inverse_comp_self, ContinuousLinearMap.id_comp]

def evenCoordReflectionEquiv : RealFourSpace ≃L[ℝ] RealFourSpace := ContinuousLinearEquiv.equivOfInverse evenCoordReflection evenCoordReflection
  (fun v => DFunLike.congr_fun evenCoordReflection_comp_self v) (fun v => DFunLike.congr_fun evenCoordReflection_comp_self v)

theorem evenCoordReflectionEquiv_apply (v : RealFourSpace) : evenCoordReflectionEquiv v = negPlaneInvolution v := evenCoordReflection_apply v
theorem coe_evenCoordReflectionEquiv : (evenCoordReflectionEquiv : RealFourSpace →L[ℝ] RealFourSpace) = evenCoordReflection := rfl

theorem evenCoordsToComplex_angleShift (a b : ℝ) (x : RealFourSpace) : evenCoordsToComplex (angleShift a b x) = evenCoordsToComplex x := by rw [angleShift_eq_add_shiftVector, evenCoordsToComplex_add_shiftVector]

section
variable [Fact IsRadialChange] [Fact IsModelMetric] [Fact ArgumentFormProperties]

theorem modelCoordinate_neg (z : ℂ) : modelCoordinate (-z) = -modelCoordinate z := ((Fact.out : IsRadialChange).neg_eq z).1

theorem hasFDerivAt_arg_sub_cutoffArgSubStep {z₀ : ℂ} {x : RealFourSpace} (hs : evenCoordsToComplex x / z₀ ∈ Complex.slitPlane) :
    HasFDerivAt (fun y => Complex.arg (evenCoordsToComplex y / z₀) - cutoffArgSubStep (evenCoordsToComplex y)) (argOneForm x) x := by
  have hA := (Fact.out : ArgumentFormProperties).fderiv_arg_sub_correction_eq_form z₀ x hs
  rw [← hA.2]; exact (hA.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt

theorem hasFDerivAt_modelCoord (k : ℤ) {z₀ : ℂ} {x : RealFourSpace} (hs : evenCoordsToComplex x / z₀ ∈ Complex.slitPlane) :
    HasFDerivAt (modelCoord k z₀) (modelCoordDeriv k x) x := by
  have hx := ne_zero_of_div_mem_slitPlane hs
  have h0 : HasFDerivAt (fun y => (modelCoordinate (evenCoordsToComplex y)).re) (fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).re) x) x :=
    (Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_modelCoordinate_evenCoordsToComplex hx)).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun y => (modelCoordinate (evenCoordsToComplex y)).im) (fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).im) x) x :=
    (Complex.imCLM.hasFDerivAt.comp x (hasFDerivAt_modelCoordinate_evenCoordsToComplex hx)).differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt (fun y : RealFourSpace => y 1 - 2 * k / 3 * (Complex.arg (evenCoordsToComplex y / z₀) - cutoffArgSubStep (evenCoordsToComplex y)))
      (piLpProj ℝ (1 : Fin 4) - (2 * k / 3 : ℝ) • argOneForm x) x :=
    (piLpProj ℝ (1 : Fin 4)).hasFDerivAt.sub ((hasFDerivAt_arg_sub_cutoffArgSubStep hs).const_mul _)
  have h3 : HasFDerivAt (fun y : RealFourSpace => y 3) (piLpProj ℝ (3 : Fin 4)) x := (piLpProj ℝ (3 : Fin 4)).hasFDerivAt
  unfold modelCoord modelCoordDeriv
  refine hasFDerivAt_toLp fun i => ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem contDiffAt_modelCoord (k : ℤ) {z₀ : ℂ} {y : RealFourSpace} (hs : evenCoordsToComplex y / z₀ ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (modelCoord k z₀) y := by
  have hy := ne_zero_of_div_mem_slitPlane hs
  have hA := ((Fact.out : ArgumentFormProperties).fderiv_arg_sub_correction_eq_form z₀ y hs).1.self_of_nhds
  unfold modelCoord
  refine contDiffAt_piLp' (p := 2) fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp y (contDiffAt_modelCoordinate_evenCoordsToComplex hy)
  · exact (piLpProj ℝ (1 : Fin 4)).contDiff.contDiffAt.sub (contDiffAt_const.mul hA)
  · exact Complex.imCLM.contDiff.contDiffAt.comp y (contDiffAt_modelCoordinate_evenCoordsToComplex hy)
  · exact (piLpProj ℝ (3 : Fin 4)).contDiff.contDiffAt

theorem eventually_div_mem_slitPlane {z₀ : ℂ} {x : RealFourSpace} (hs : evenCoordsToComplex x / z₀ ∈ Complex.slitPlane) :
    ∀ᶠ y in 𝓝 x, evenCoordsToComplex y / z₀ ∈ Complex.slitPlane := by
  have hc : Continuous fun y : RealFourSpace => evenCoordsToComplex y / z₀ := by
    rw [evenCoordsToComplex_eq_coe]; exact evenCoordsToComplexCLM.continuous.div_const z₀
  exact (Complex.isOpen_slitPlane.preimage hc).mem_nhds hs

theorem isSmoothNear_modelCoord (k : ℤ) {z₀ : ℂ} {x : RealFourSpace} (hs : evenCoordsToComplex x / z₀ ∈ Complex.slitPlane) : IsSmoothNear (modelCoord k z₀) x := by
  filter_upwards [eventually_div_mem_slitPlane hs] with y hy using contDiffAt_modelCoord k hy

theorem contDiffOn_modelCoordDeriv (k : ℤ) : ContDiffOn ℝ ∞ (modelCoordDeriv k) adaptedDomain := by
  have h0 : ContDiffOn ℝ ∞ (fun y => (modelCoordinate (evenCoordsToComplex y)).re) adaptedDomain := fun y hy =>
    (Complex.reCLM.contDiff.contDiffAt.comp y (contDiffAt_modelCoordinate_evenCoordsToComplex hy)).contDiffWithinAt
  have h2 : ContDiffOn ℝ ∞ (fun y => (modelCoordinate (evenCoordsToComplex y)).im) adaptedDomain := fun y hy =>
    (Complex.imCLM.contDiff.contDiffAt.comp y (contDiffAt_modelCoordinate_evenCoordsToComplex hy)).contDiffWithinAt
  have h0' := h0.fderiv_of_isOpen isOpen_adaptedDomain (m := ∞) (by simp)
  have h2' := h2.fderiv_of_isOpen isOpen_adaptedDomain (m := ∞) (by simp)
  have h1 : ContDiffOn ℝ ∞ (fun y => piLpProj ℝ (1 : Fin 4) - (2 * k / 3 : ℝ) • argOneForm y) adaptedDomain :=
    contDiffOn_const.sub ((Fact.out : ArgumentFormProperties).form_contDiffOn.const_smul (2 * k / 3 : ℝ))
  unfold modelCoordDeriv
  simp_rw [piLpCLM_eq_sum]
  exact (((contDiffOn_const.clm_comp h0').add (contDiffOn_const.clm_comp h1)).add
    (contDiffOn_const.clm_comp h2')).add (contDiffOn_const.clm_comp contDiffOn_const)

theorem contDiffAt_inverse_modelCoordDeriv (k : ℤ) {x : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => (modelCoordDeriv k y).inverse) x :=
  (modelCoordDeriv_isInvertible k hx).contDiffAt_map_inverse.comp x ((contDiffOn_modelCoordDeriv k).contDiffAt (isOpen_adaptedDomain.mem_nhds hx))

theorem contDiffAt_blockDiagonalMetric {l ε : ℝ} {w : ℂ} (hl : 0 < l) (hε : 0 < ε) (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℂ => blockDiagonalMetric p.1.1 p.1.2 p.2) ((l, ε), w) := by
  have hsm := (Fact.out : IsModelMetric).contDiff
  have hs : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℂ => logConformalFactor p.2) ((l, ε), w) := by
    have := (hsm.2.2.2.contDiffAt (isOpen_compl_singleton.mem_nhds hw)).comp ((l, ε), w)
      (contDiffAt_snd (p := ((l, ε), w)))
    exact this
  have he : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℂ => Real.exp (-logConformalFactor p.2)) ((l, ε), w) := hs.neg.exp
  have h1 : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℂ => (p.1.1 * coshReWeight p.2)⁻¹) ((l, ε), w) :=
    (((contDiff_fst.comp contDiff_fst).contDiffAt).mul (hsm.2.1.comp contDiff_snd).contDiffAt).inv
      (by have := coshReWeight_pos w; simp only [Function.comp]; positivity)
  have h3 : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℂ => (p.1.2 * coshImWeight p.2)⁻¹) ((l, ε), w) :=
    (((contDiff_snd.comp contDiff_fst).contDiffAt).mul (hsm.2.2.1.comp contDiff_snd).contDiffAt).inv
      (by have := coshImWeight_pos w; simp only [Function.comp]; positivity)
  unfold blockDiagonalMetric
  simp_rw [diagonalCLM_eq_sum]
  exact (((he.smul contDiffAt_const).add (h1.smul contDiffAt_const)).add
    (he.smul contDiffAt_const)).add (h3.smul contDiffAt_const)

theorem contDiffAt_adaptedFrame_uncurry (k : ℤ) {l ε : ℝ} {x : RealFourSpace} (hl : 0 < l) (hε : 0 < ε) (hx : evenCoordsToComplex x ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × RealFourSpace => adaptedFrame k z.1.1 z.1.2 z.2) ((l, ε), x) := by
  simp_rw [adaptedFrame_eq]
  have hA : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × RealFourSpace => (modelCoordDeriv k z.2).inverse) ((l, ε), x) := by
    have := (contDiffAt_inverse_modelCoordDeriv k hx).comp ((l, ε), x) (contDiffAt_snd (p := ((l, ε), x)))
    exact this
  have hz : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × RealFourSpace => modelCoordinate (evenCoordsToComplex z.2)) ((l, ε), x) := by
    have := (contDiffAt_modelCoordinate_evenCoordsToComplex hx).comp ((l, ε), x) (contDiffAt_snd (p := ((l, ε), x)))
    exact this
  have hin : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × RealFourSpace => (z.1, modelCoordinate (evenCoordsToComplex z.2))) ((l, ε), x) :=
    contDiffAt_fst.prodMk hz
  have hW : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × RealFourSpace => blockDiagonalMetric z.1.1 z.1.2 (modelCoordinate (evenCoordsToComplex z.2))) ((l, ε), x) := by
    have := (contDiffAt_blockDiagonalMetric hl hε (modelCoordinate_ne_zero hx)).comp ((l, ε), x) hin
    exact this
  exact hA.clm_comp hW

theorem fderiv_re_modelCoordinate_negPlaneInvolution (y : RealFourSpace) : fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).re) (negPlaneInvolution y) ∘L evenCoordReflection =
    -fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).re) y := by
  have h1 : (fun y => (modelCoordinate (evenCoordsToComplex y)).re) ∘ evenCoordReflectionEquiv = -fun y => (modelCoordinate (evenCoordsToComplex y)).re := by
    funext v; simp [evenCoordReflectionEquiv_apply, evenCoordsToComplex_negPlaneInvolution, modelCoordinate_neg]
  have := evenCoordReflectionEquiv.comp_right_fderiv (f := fun y => (modelCoordinate (evenCoordsToComplex y)).re) (x := y)
  rw [h1, fderiv_neg, evenCoordReflectionEquiv_apply, coe_evenCoordReflectionEquiv] at this
  exact this.symm

theorem fderiv_im_modelCoordinate_negPlaneInvolution (y : RealFourSpace) : fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).im) (negPlaneInvolution y) ∘L evenCoordReflection =
    -fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).im) y := by
  have h1 : (fun y => (modelCoordinate (evenCoordsToComplex y)).im) ∘ evenCoordReflectionEquiv = -fun y => (modelCoordinate (evenCoordsToComplex y)).im := by
    funext v; simp [evenCoordReflectionEquiv_apply, evenCoordsToComplex_negPlaneInvolution, modelCoordinate_neg]
  have := evenCoordReflectionEquiv.comp_right_fderiv (f := fun y => (modelCoordinate (evenCoordsToComplex y)).im) (x := y)
  rw [h1, fderiv_neg, evenCoordReflectionEquiv_apply, coe_evenCoordReflectionEquiv] at this
  exact this.symm

theorem modelCoordDeriv_negPlaneInvolution_comp (k : ℤ) (y : RealFourSpace) : modelCoordDeriv k (negPlaneInvolution y) ∘L evenCoordReflection = evenCoordReflection ∘L modelCoordDeriv k y := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h0 := DFunLike.congr_fun (fderiv_re_modelCoordinate_negPlaneInvolution y) v
  have h2 := DFunLike.congr_fun (fderiv_im_modelCoordinate_negPlaneInvolution y) v
  have hf := (Fact.out : ArgumentFormProperties).form_comp_reflection y v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, evenCoordReflection_apply] at h0 h2
  simp only [ContinuousLinearMap.comp_apply]
  rw [evenCoordReflection_apply v, show evenCoordReflection (modelCoordDeriv k y v) = _ from diagonalCLM_apply _ _ _ _ _]
  have t1 : (negPlaneInvolution v) 1 = v 1 := by simp [negPlaneInvolution]
  have t3 : (negPlaneInvolution v) 3 = v 3 := by simp [negPlaneInvolution]
  ext i; fin_cases i <;> simp [modelCoordDeriv, h0, h2, hf, t1, t3]

theorem fderiv_re_modelCoordinate_angleShift (a b : ℝ) (y : RealFourSpace) : fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).re) (angleShift a b y) =
    fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).re) y := by
  rw [angleShift_eq_add_shiftVector, ← fderiv_comp_add_right]; congr 1; funext v; rw [evenCoordsToComplex_add_shiftVector]

theorem fderiv_im_modelCoordinate_angleShift (a b : ℝ) (y : RealFourSpace) : fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).im) (angleShift a b y) =
    fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).im) y := by
  rw [angleShift_eq_add_shiftVector, ← fderiv_comp_add_right]; congr 1; funext v; rw [evenCoordsToComplex_add_shiftVector]

theorem modelCoordDeriv_angleShift (k : ℤ) (a b : ℝ) (y : RealFourSpace) : modelCoordDeriv k (angleShift a b y) = modelCoordDeriv k y := by
  unfold modelCoordDeriv; rw [fderiv_re_modelCoordinate_angleShift, fderiv_im_modelCoordinate_angleShift, (Fact.out : ArgumentFormProperties).form_comp_shift]

end
end ModelFrameChange
end MonopoleEquations
