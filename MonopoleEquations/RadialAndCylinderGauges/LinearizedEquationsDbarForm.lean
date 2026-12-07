import MonopoleEquations.RadialAndCylinderGauges.LinearizedDbarFieldSpace
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace LinearizedDbarForm
open PlanarFieldEquations

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma derivAlongReal_clm_comp (T : E →L[ℝ] F) {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    derivAlongReal (fun y => T (f y)) z = T (derivAlongReal f z) := by
  simp only [derivAlongReal]
  rw [show (fun y => T (f y)) = T ∘ f from rfl, (T.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]; rfl
lemma derivAlongImag_clm_comp (T : E →L[ℝ] F) {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    derivAlongImag (fun y => T (f y)) z = T (derivAlongImag f z) := by
  simp only [derivAlongImag]
  rw [show (fun y => T (f y)) = T ∘ f from rfl, (T.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]; rfl
end

def connectionComponentProj (i : Fin 4) : FieldSpace →L[ℝ] GaugeAlgebra := (PiLp.proj 2 (fun _ : Fin 4 => GaugeAlgebra) i).comp (WithLp.fstL 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace)
def matterProj : FieldSpace →L[ℝ] MatterSpace := WithLp.sndL 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace

section
variable {v : ℂ → FieldSpace} {z : ℂ}
lemma derivAlongReal_fst (i : Fin 4) (hv : DifferentiableAt ℝ v z) : derivAlongReal (fun y => (v y).fst i) z = (derivAlongReal v z).fst i :=
  derivAlongReal_clm_comp (connectionComponentProj i) hv
lemma derivAlongImag_fst (i : Fin 4) (hv : DifferentiableAt ℝ v z) : derivAlongImag (fun y => (v y).fst i) z = (derivAlongImag v z).fst i :=
  derivAlongImag_clm_comp (connectionComponentProj i) hv
lemma derivAlongReal_spinorField (hv : DifferentiableAt ℝ v z) : derivAlongReal (spinorField v) z = (derivAlongReal v z).snd := derivAlongReal_clm_comp matterProj hv
lemma derivAlongImag_spinorField (hv : DifferentiableAt ℝ v z) : derivAlongImag (spinorField v) z = (derivAlongImag v z).snd := derivAlongImag_clm_comp matterProj hv
lemma derivAlongReal_firstFiberPotential (hv : DifferentiableAt ℝ v z) : derivAlongReal (firstFiberPotential v) z = (derivAlongReal v z).fst 1 := derivAlongReal_fst 1 hv
lemma derivAlongImag_firstFiberPotential (hv : DifferentiableAt ℝ v z) : derivAlongImag (firstFiberPotential v) z = (derivAlongImag v z).fst 1 := derivAlongImag_fst 1 hv
lemma derivAlongReal_secondFiberPotential (hv : DifferentiableAt ℝ v z) : derivAlongReal (secondFiberPotential v) z = (derivAlongReal v z).fst 3 := derivAlongReal_fst 3 hv
lemma derivAlongImag_secondFiberPotential (hv : DifferentiableAt ℝ v z) : derivAlongImag (secondFiberPotential v) z = (derivAlongImag v z).fst 3 := derivAlongImag_fst 3 hv
lemma potentialRe_hyperbolicPlaneProductMetric (c : ℂ → FieldSpace) : potentialRe hyperbolicPlaneProductMetric c = fun y => (c y).fst 0 := by
  funext y; simp [potentialRe, hyperbolicPlaneProductMetric]
lemma potentialIm_hyperbolicPlaneProductMetric (c : ℂ → FieldSpace) : potentialIm hyperbolicPlaneProductMetric c = fun y => (c y).fst 2 := by
  funext y; simp [potentialIm, hyperbolicPlaneProductMetric]
end

section
lemma hasFDerivAt_logFirstFiberWarp (z : ℂ) : HasFDerivAt (logFirstFiberWarp hyperbolicPlaneProductMetric) (Real.tanh z.re • Complex.reCLM) z := by
  have h1 : HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.sinh z.re / Real.cosh z.re) z.re :=
    (Real.hasDerivAt_cosh z.re).log (Real.cosh_pos _).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  exact h1.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
lemma hasFDerivAt_logSecondFiberWarp (z : ℂ) : HasFDerivAt (logSecondFiberWarp hyperbolicPlaneProductMetric) (Real.tanh z.im • Complex.imCLM) z := by
  have h1 : HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.sinh z.im / Real.cosh z.im) z.im :=
    (Real.hasDerivAt_cosh z.im).log (Real.cosh_pos _).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  exact h1.comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
lemma logConformalWarpProduct_eq_add : logConformalWarpProduct hyperbolicPlaneProductMetric = fun y => logFirstFiberWarp hyperbolicPlaneProductMetric y + logSecondFiberWarp hyperbolicPlaneProductMetric y := by
  funext y
  show (0 : ℝ) + Real.log (Real.cosh y.re * Real.cosh y.im) = Real.log (Real.cosh y.re) + Real.log (Real.cosh y.im)
  rw [Real.log_mul (Real.cosh_pos _).ne' (Real.cosh_pos _).ne', zero_add]
lemma hasFDerivAt_logConformalWarpProduct (z : ℂ) : HasFDerivAt (logConformalWarpProduct hyperbolicPlaneProductMetric) (Real.tanh z.re • Complex.reCLM + Real.tanh z.im • Complex.imCLM) z := by
  rw [logConformalWarpProduct_eq_add]; exact (hasFDerivAt_logFirstFiberWarp z).add (hasFDerivAt_logSecondFiberWarp z)
variable (z : ℂ)
lemma derivAlongReal_logFirstFiberWarp : derivAlongReal (logFirstFiberWarp hyperbolicPlaneProductMetric) z = Real.tanh z.re := by simp [derivAlongReal, (hasFDerivAt_logFirstFiberWarp z).fderiv]
lemma derivAlongImag_logFirstFiberWarp : derivAlongImag (logFirstFiberWarp hyperbolicPlaneProductMetric) z = 0 := by simp [derivAlongImag, (hasFDerivAt_logFirstFiberWarp z).fderiv]
lemma derivAlongReal_logSecondFiberWarp : derivAlongReal (logSecondFiberWarp hyperbolicPlaneProductMetric) z = 0 := by simp [derivAlongReal, (hasFDerivAt_logSecondFiberWarp z).fderiv]
lemma derivAlongImag_logSecondFiberWarp : derivAlongImag (logSecondFiberWarp hyperbolicPlaneProductMetric) z = Real.tanh z.im := by simp [derivAlongImag, (hasFDerivAt_logSecondFiberWarp z).fderiv]
lemma derivAlongReal_logConformalWarpProduct : derivAlongReal (logConformalWarpProduct hyperbolicPlaneProductMetric) z = Real.tanh z.re := by simp [derivAlongReal, (hasFDerivAt_logConformalWarpProduct z).fderiv]
lemma derivAlongImag_logConformalWarpProduct : derivAlongImag (logConformalWarpProduct hyperbolicPlaneProductMetric) z = Real.tanh z.im := by simp [derivAlongImag, (hasFDerivAt_logConformalWarpProduct z).fderiv]
end

end LinearizedDbarForm
open LinearizedDbarForm PlanarFieldEquations

theorem linearizationDbarForm_holds [Fact LinearizationCoordFormulas] [Fact InterpolatedMetricFamilyProperties] : LinearizationDbarForm := by
  intro t
  refine ⟨complexStructure, isOrthogonalComplexStructure_complexStructure, zerothOrderTermCLM t, (zerothOrderTermCLM t).contDiff, ?_⟩
  intro e c v z hc hv hlin hg
  have hs : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ := (Fact.out : InterpolatedMetricFamilyProperties).2.2.1
  obtain ⟨-, h2, h3, h4, h5, h6, h7, -⟩ := (Fact.out : LinearizationCoordFormulas) hyperbolicPlaneProductMetric Set.univ hs t c v z (Set.mem_univ z) hc hv
  have hl : linearizedEquations t hyperbolicPlaneProductMetric c v z = fderiv ℝ (e z).eval (c z).snd (v z).snd := sub_eq_zero.1 hlin
  have hgf := congrArg (fun x : DeformationTarget => x.fst.fst) h2
  have hlf := congrArg (fun x : DeformationTarget => x.fst.snd) h2
  have hls := congrArg (fun x : DeformationTarget => x.snd) h2
  simp only [WithLp.add_fst, WithLp.add_snd, deformationMassPart, WithLp.toLp_fst, WithLp.toLp_snd] at hgf hlf hls
  rw [hg] at hgf
  rw [hl] at hlf hls
  have hσ : ∀ y, hyperbolicPlaneProductMetric.logConformalFactor y = 0 := fun _ => rfl
  simp only [hσ, mul_zero, Real.exp_zero, one_smul, adjointCovDerivRe, adjointCovDerivIm, matterCovDerivRe, matterCovDerivIm, scaledChiralOperator,
    derivAlongReal_firstFiberPotential hv, derivAlongImag_firstFiberPotential hv, derivAlongReal_secondFiberPotential hv, derivAlongImag_secondFiberPotential hv, derivAlongReal_spinorField hv, derivAlongImag_spinorField hv, derivAlongReal_logFirstFiberWarp, derivAlongImag_logFirstFiberWarp, derivAlongReal_logSecondFiberWarp, derivAlongImag_logSecondFiberWarp, derivAlongReal_logConformalWarpProduct, derivAlongImag_logConformalWarpProduct,
    potentialRe_hyperbolicPlaneProductMetric, potentialIm_hyperbolicPlaneProductMetric, firstFiberPotential, secondFiberPotential, spinorField, derivAlongReal_fst 0 hv, derivAlongReal_fst 2 hv, derivAlongImag_fst 0 hv, derivAlongImag_fst 2 hv, zero_smul, add_zero, zero_add,
    sub_zero, map_add] at h3 h4 h5 h6 h7
  have hlf0 := congrArg (fun x : SelfDualTensor GaugeAlgebra => x 0) hlf
  have hlf1 := congrArg (fun x : SelfDualTensor GaugeAlgebra => x 1) hlf
  have hlf2 := congrArg (fun x : SelfDualTensor GaugeAlgebra => x 2) hlf
  simp only [PiLp.add_apply, PiLp.smul_apply, QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply, spinorField] at hlf0 hlf1 hlf2
  simp only [spinorField, Fin.sum_univ_four] at hgf hls
  rw [zerothOrderTermCLM_apply]
  apply fieldSpace_ext
  · simp only [dbar, complexStructure_apply, zerothOrderTerm, mkField_fst_zero, WithLp.sub_fst, PiLp.sub_apply]
    linear_combination (norm := module) h3 + hgf
  · simp only [dbar, complexStructure_apply, zerothOrderTerm, mkField_fst_one, WithLp.sub_fst, PiLp.sub_apply]
    linear_combination (norm := module) -h5 - hlf0
  · simp only [dbar, complexStructure_apply, zerothOrderTerm, mkField_fst_two, WithLp.sub_fst, PiLp.sub_apply]
    linear_combination (norm := module) -h4 - hlf1
  · simp only [dbar, complexStructure_apply, zerothOrderTerm, mkField_fst_three, WithLp.sub_fst, PiLp.sub_apply]
    linear_combination (norm := module) -h6 - hlf2
  · simp only [dbar, complexStructure_apply, zerothOrderTerm, mkField_snd, WithLp.sub_snd]
    linear_combination (norm := module) -h7 - hls

instance instFactLinearizationDbarForm [Fact LinearizationCoordFormulas] [Fact InterpolatedMetricFamilyProperties] : Fact LinearizationDbarForm := ⟨linearizationDbarForm_holds⟩
end MonopoleEquations
