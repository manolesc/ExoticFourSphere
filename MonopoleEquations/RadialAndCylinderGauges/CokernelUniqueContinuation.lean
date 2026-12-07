import MonopoleEquations.RadialAndCylinderGauges.AdjointSymbolComplexStructure
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace LinearizationAdjoint
open PlanarFieldEquations

attribute [local irreducible] zerothOrderPart

theorem ae_mem_puncturedPlane : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ puncturedPlane := by
  rw [ae_iff]
  have : {a : ℂ | ¬a ∈ puncturedPlane} = {0} := by ext a; simp [puncturedPlane]
  rw [this]; exact measure_singleton 0

theorem isOpen_puncturedPlane : IsOpen puncturedPlane := isOpen_compl_singleton
theorem isPreconnected_puncturedPlane : IsPreconnected puncturedPlane :=
  (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)).isPreconnected

def fieldOrthonormalBasis : OrthonormalBasis (Fin (Module.finrank ℝ FieldSpace)) ℝ FieldSpace := stdOrthonormalBasis ℝ FieldSpace
def zerothOrderPartAdjoint (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c : ℂ → FieldSpace) (χ : ℂ → EquationSpace) (z : ℂ) : FieldSpace :=
  ∑ i, ⟪zerothOrderPart t m z (c z) (fieldOrthonormalBasis i), χ z⟫ • fieldOrthonormalBasis i

theorem inner_zerothOrderPartAdjoint_right (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c : ℂ → FieldSpace) (χ : ℂ → EquationSpace) (z : ℂ) (w : FieldSpace) :
    ⟪zerothOrderPart t m z (c z) w, χ z⟫ = ⟪w, zerothOrderPartAdjoint t m c χ z⟫ := by
  conv_lhs => rw [← fieldOrthonormalBasis.sum_repr' w]
  simp only [zerothOrderPartAdjoint, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm w]; ring

theorem norm_zerothOrderPartAdjoint_le (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c : ℂ → FieldSpace) (χ : ℂ → EquationSpace) (z : ℂ) :
    ‖zerothOrderPartAdjoint t m c χ z‖ ≤ (∑ i, ‖zerothOrderPart t m z (c z) (fieldOrthonormalBasis i)‖) * ‖χ z‖ := by
  unfold zerothOrderPartAdjoint
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, fieldOrthonormalBasis.orthonormal.1 i, mul_one, Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

theorem continuousOn_sum_smul {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {ι : Type} [Fintype ι] {U : Set ℂ}
    {f : ι → ℂ → ℝ} (hf : ∀ i, ContinuousOn (f i) U) (b : ι → A) :
    ContinuousOn (fun z => ∑ i, f i z • b i) U :=
  continuousOn_finset_sum _ fun i _ => (hf i).smul continuousOn_const

theorem continuousOn_zerothOrderPartAdjoint {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (t : GaugeFactor 2 2 → ℝ) {c : ℂ → FieldSpace} {χ : ℂ → EquationSpace}
    (hc : ContinuousOn c U) (hχ : ContinuousOn χ U) : ContinuousOn (zerothOrderPartAdjoint t m c χ) U := by
  exact continuousOn_sum_smul (f := fun i z => ⟪zerothOrderPart t m z (c z) (fieldOrthonormalBasis i), χ z⟫)
    (fun i => (continuousOn_zerothOrderPart_apply hm t hc (fieldOrthonormalBasis i)).inner hχ) fieldOrthonormalBasis

theorem inner_map_map_of_norm_map (L : EquationSpace →L[ℝ] EquationSpace) (hL : ∀ y, ‖L y‖ = ‖y‖) (a b : EquationSpace) : ⟪L a, L b⟫ = ⟪a, b⟫ :=
  ({ toLinearMap := L.toLinearMap, norm_map' := hL } : EquationSpace →ₗᵢ[ℝ] EquationSpace).inner_map_map a b

theorem contDiff_hasCompactSupport_tsupport_comp_neg (k : FieldSpace →L[ℝ] FieldSpace) {v : ℂ → FieldSpace} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (hvs : tsupport v ⊆ puncturedPlane) : ContDiff ℝ ∞ (fun z => k (v (-z))) ∧ HasCompactSupport (fun z => k (v (-z))) ∧
      tsupport (fun z => k (v (-z))) ⊆ puncturedPlane := by
  refine ⟨k.contDiff.comp (hv.comp contDiff_neg), ?_, ?_⟩
  · exact (hvc.comp_homeomorph (Homeomorph.neg ℂ)).comp_left (map_zero k)
  · intro z hz
    rintro (rfl : z = 0)
    have h0 : v =ᶠ[𝓝 0] 0 := eventuallyEq_zero_of_tsupport_subset_of_notMem hvs (fun h : (0 : ℂ) ∈ puncturedPlane => h rfl)
    have h1 : (fun z => k (v (-z))) =ᶠ[𝓝 0] 0 := by
      have := (continuous_neg.tendsto' (0 : ℂ) 0 neg_zero).eventually h0
      exact this.mono fun x hx => by simp [hx]
    exact notMem_tsupport_iff_eventuallyEq.2 h1 hz

section
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]

theorem contDiffOn_fun_smul {U : Set ℂ} {ρ : ℂ → ℝ} {χ : ℂ → B} (hρ : ContDiffOn ℝ ∞ ρ U) (hχ : ContDiffOn ℝ ∞ χ U) :
    ContDiffOn ℝ ∞ (fun z => ρ z • χ z) U := hρ.smul hχ
theorem continuousOn_fun_smul {U : Set ℂ} {ρ : ℂ → ℝ} {χ : ℂ → B} (hρ : ContinuousOn ρ U) (hχ : ContinuousOn χ U) :
    ContinuousOn (fun z => ρ z • χ z) U := hρ.smul hχ
theorem eq_zero_of_smul_eq_zero_of_ne_zero {r : ℝ} {x : B} (hr : r ≠ 0) (h : r • x = 0) : x = 0 := by
  have := congrArg (fun y => r⁻¹ • y) h
  simpa [smul_smul, inv_mul_cancel₀ hr] using this
theorem norm_smul_eq_abs_mul (r : ℝ) (x : B) : ‖r • x‖ = |r| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]

def adjointIntegrand (Qt Qh : B →L[ℝ] A) (F : ℂ → A) (ψ : ℂ → B) (v : ℂ → A) (z : ℂ) : ℝ :=
  ⟪v z, F z⟫ + ⟪derivAlongReal v z, Qt (ψ z)⟫ + ⟪derivAlongImag v z, Qh (ψ z)⟫

theorem integrable_adjointIntegrand (Qt Qh : B →L[ℝ] A) {U : Set ℂ} (hU : IsOpen U) {F : ℂ → A} {ψ : ℂ → B}
    (hF : ContinuousOn F U) (hψ : ContinuousOn ψ U) {v : ℂ → A} (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) (hvs : tsupport v ⊆ U) : Integrable (adjointIntegrand Qt Qh F ψ v) := by
  have hd : ∀ w : ℂ, Continuous (fun z => fderiv ℝ v z w) := fun w =>
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : ∀ w : ℂ, tsupport (fun z => fderiv ℝ v z w) ⊆ U := fun w =>
    (tsupport_fderiv_apply_subset ℝ w).trans hvs
  have hc : Continuous (adjointIntegrand Qt Qh F ψ v) :=
    ((continuous_inner_of_tsupport_subset hU hv.continuous hvs hF).add (continuous_inner_of_tsupport_subset hU (hd 1) (hs 1) (Qt.continuous.comp_continuousOn hψ))).add
      (continuous_inner_of_tsupport_subset hU (hd Complex.I) (hs Complex.I) (Qh.continuous.comp_continuousOn hψ))
  refine hc.integrable_of_hasCompactSupport (hvc.mono' fun z hz => ?_)
  by_contra hn
  have h0 : v =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hn
  apply hz
  simp [adjointIntegrand, derivAlongReal, derivAlongImag, h0.self_of_nhds, h0.fderiv_eq]

theorem adjointIntegrand_add (Qt Qh : B →L[ℝ] A) (F : ℂ → A) (ψ : ℂ → B) {v w : ℂ → A} (hv : Differentiable ℝ v)
    (hw : Differentiable ℝ w) (z : ℂ) :
    adjointIntegrand Qt Qh F ψ (fun z => v z + w z) z = adjointIntegrand Qt Qh F ψ v z + adjointIntegrand Qt Qh F ψ w z := by
  have hd : fderiv ℝ (fun z => v z + w z) z = fderiv ℝ v z + fderiv ℝ w z :=
    ((hv z).hasFDerivAt.add (hw z).hasFDerivAt).fderiv
  simp only [adjointIntegrand, derivAlongReal, derivAlongImag, hd, ContinuousLinearMap.add_apply, inner_add_left]
  ring
end

end LinearizationAdjoint
open LinearizationAdjoint PlanarFieldEquations

theorem cokernelUniqueContinuation_holds [Fact LinearizationCoordFormulas] [Fact ConformalCoordChangeCovariance] [Fact FrameChangeActionProperties] [Fact InterpolatedMetricFamilyProperties] [Fact DbarIntegralIdentities] [Fact DbarUniqueContinuation] :
    CokernelUniqueContinuation := by
  intro t₀ t' _ _ τ c χ O hτ hc hχ hceq hχeq hint hO hOne hOsub hχO
  obtain ⟨-, -, -, -, -, hMZ, -⟩ := (Fact.out : InterpolatedMetricFamilyProperties)
  obtain ⟨hm, -, -, hchg, -⟩ := hMZ τ hτ
  obtain ⟨hAk, -, -, -, hrotU, -, hzK, -, hnG, -, -, -, -, hXX, -⟩ := (Fact.out : FrameChangeActionProperties)
  have hzKu : negationLift ∈ unitary (SpinGaugeMonoid 2 2) := hzK ▸ hrotU _ _ hnG
  have hYn : ∀ y, ‖equationSymmetryAction negationLift y‖ = ‖y‖ := (hAk negationLift negationLift hzKu hzKu).2.2.2.2.1
  have hcd : ∀ z ∈ puncturedPlane, DifferentiableAt ℝ c z := fun z hz =>
    (hc.differentiableOn (by simp)).differentiableAt (isOpen_puncturedPlane.mem_nhds hz)
  let ρ : ℂ → ℝ := fun z => Real.exp (-(warpedMetric τ).logConformalFactor z) * (warpedMetric τ).volumeDensity z
  have hρ : ContDiffOn ℝ ∞ ρ puncturedPlane := by
    have h1 := hm.contDiffOn_logConformalFactor; have h2 := hm.contDiffOn_firstFiberWarp; have h3 := hm.contDiffOn_secondFiberWarp
    simp only [ρ, WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct]; fun_prop
  have hρpos : ∀ z ∈ puncturedPlane, 0 < ρ z := fun z hz => by
    have := hm.fiberWarps_pos z hz; simp only [ρ, WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct]
    exact mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (mul_pos this.1 this.2))
  let ψ : ℂ → EquationSpace := fun z => ρ z • χ z
  have hψ : ContDiffOn ℝ ∞ ψ puncturedPlane := contDiffOn_fun_smul hρ hχ
  let F : ℂ → FieldSpace := fun z => (warpedMetric τ).volumeDensity z • zerothOrderPartAdjoint (doubletCouplings t₀ t') (warpedMetric τ) c χ z
  have hvolc : ContinuousOn (warpedMetric τ).volumeDensity puncturedPlane := by
    have h1 := hm.contDiffOn_logConformalFactor.continuousOn; have h2 := hm.contDiffOn_firstFiberWarp.continuousOn; have h3 := hm.contDiffOn_secondFiberWarp.continuousOn
    show ContinuousOn (fun z => Real.exp (2 * (warpedMetric τ).logConformalFactor z) * ((warpedMetric τ).firstFiberWarp z * (warpedMetric τ).secondFiberWarp z)) puncturedPlane
    fun_prop
  have hF : ContinuousOn F puncturedPlane := continuousOn_fun_smul hvolc (continuousOn_zerothOrderPartAdjoint hm _ hc.continuousOn hχ.continuousOn)
  have hpt : ∀ v : ℂ → FieldSpace, ContDiff ℝ ∞ v → ∀ z ∈ puncturedPlane,
      ⟪linearizedEquations (doubletCouplings t₀ t') (warpedMetric τ) c v z, χ z⟫ * (warpedMetric τ).volumeDensity z = adjointIntegrand adjointSymbolReal adjointSymbolImag F ψ v z := by
    intro v hv z hz
    rw [linearizedEquations_eq_zerothOrderPart_add_principalPart hm _ hz (hcd z hz) (hv.differentiable (by simp) z)]
    simp only [adjointIntegrand, F, ψ, ρ, inner_add_left, real_inner_smul_left, real_inner_smul_right, inner_zerothOrderPartAdjoint_right, inner_principalPartReal_left,
      inner_principalPartImag_left, map_smul]
    ring
  have hIJ : ∀ v : ℂ → FieldSpace, ContDiff ℝ ∞ v →
      ∫ z, ⟪linearizedEquations (doubletCouplings t₀ t') (warpedMetric τ) c v z, χ z⟫ * (warpedMetric τ).volumeDensity z = ∫ z, adjointIntegrand adjointSymbolReal adjointSymbolImag F ψ v z := fun v hv =>
    integral_congr_ae (ae_mem_puncturedPlane.mono fun z hz => hpt v hv z hz)
  obtain ⟨hpc, hchz⟩ := (Fact.out : ConformalCoordChangeCovariance) puncturedPlane (warpedMetric τ) puncturedPlane (warpedMetric τ) (fun z => -z) (fun _ => -Real.pi) hchg imaginaryUnitGauge hnG c hc
  have hcov : ∀ v : ℂ → FieldSpace, ContDiff ℝ ∞ v → ∀ z ∈ puncturedPlane,
      ⟪linearizedEquations (doubletCouplings t₀ t') (warpedMetric τ) c (fun z => fieldSymmetryAction negationLift (v (-z))) z, χ z⟫ * (warpedMetric τ).volumeDensity z =
        ⟪linearizedEquations (doubletCouplings t₀ t') (warpedMetric τ) c v (-z), χ (-z)⟫ * (warpedMetric τ).volumeDensity (-z) := by
    intro v hv z hz
    obtain ⟨hvol, -, -, -, hlin⟩ := hchz z hz
    have hw : (fun z => fieldSymmetryAction negationLift (v (-z))) =
        fieldPullback (fun z => -z) (fun z => rotationLift ((fun _ : ℂ => -Real.pi) z) imaginaryUnitGauge) v := by
      funext x; simp only [fieldPullback, hzK]
    have hwd : DifferentiableAt ℝ (fun z => fieldSymmetryAction negationLift (v (-z))) z :=
      ((fieldSymmetryAction negationLift).contDiff.comp (hv.comp contDiff_neg)).differentiable (by simp) z
    have hpcd : DifferentiableAt ℝ (fieldPullback (fun z => -z) (fun z => rotationLift ((fun _ : ℂ => -Real.pi) z) imaginaryUnitGauge) c) z :=
      (hpc.differentiableOn (by simp)).differentiableAt (isOpen_puncturedPlane.mem_nhds hz)
    have hpcz : fieldPullback (fun z => -z) (fun z => rotationLift ((fun _ : ℂ => -Real.pi) z) imaginaryUnitGauge) c z = c z := by
      simp only [fieldPullback]; rw [← hzK]; exact (hceq z hz).symm
    have hloc : linearizedEquations (doubletCouplings t₀ t') (warpedMetric τ) c (fun z => fieldSymmetryAction negationLift (v (-z))) z =
        linearizedEquations (doubletCouplings t₀ t') (warpedMetric τ) (fieldPullback (fun z => -z) (fun z => rotationLift ((fun _ : ℂ => -Real.pi) z) imaginaryUnitGauge) c)
          (fun z => fieldSymmetryAction negationLift (v (-z))) z := by
      rw [linearizedEquations_eq_zerothOrderPart_add_principalPart hm _ hz (hcd z hz) hwd, linearizedEquations_eq_zerothOrderPart_add_principalPart hm _ hz hpcd hwd, hpcz]
    rw [hloc, hw, (hlin v hv.contDiffOn t₀ t').1, hχeq z hz, ← hzK, inner_map_map_of_norm_map _ hYn, hvol]
    simp
  have hcovI : ∀ v : ℂ → FieldSpace, ContDiff ℝ ∞ v →
      ∫ z, ⟪linearizedEquations (doubletCouplings t₀ t') (warpedMetric τ) c (fun z => fieldSymmetryAction negationLift (v (-z))) z, χ z⟫ * (warpedMetric τ).volumeDensity z =
        ∫ z, ⟪linearizedEquations (doubletCouplings t₀ t') (warpedMetric τ) c v z, χ z⟫ * (warpedMetric τ).volumeDensity z := by
    intro v hv
    rw [integral_congr_ae (ae_mem_puncturedPlane.mono fun z hz => hcov v hv z hz)]
    exact integral_neg_eq_self (fun z => ⟪linearizedEquations (doubletCouplings t₀ t') (warpedMetric τ) c v z, χ z⟫ * (warpedMetric τ).volumeDensity z) volume
  have hJ0 : ∀ v : ℂ → FieldSpace, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ puncturedPlane →
      ∫ z, adjointIntegrand adjointSymbolReal adjointSymbolImag F ψ v z = 0 := by
    intro v hv hvc hvs
    obtain ⟨hwd, hwc, hws⟩ := contDiff_hasCompactSupport_tsupport_comp_neg (fieldSymmetryAction negationLift) hv hvc hvs
    have hsd : ContDiff ℝ ∞ (fun z => v z + fieldSymmetryAction negationLift (v (-z))) := hv.add hwd
    have heqv : ∀ z, v z + fieldSymmetryAction negationLift (v (-z)) = fieldSymmetryAction negationLift (v (-z) + fieldSymmetryAction negationLift (v (- -z))) := by
      intro z; rw [map_add, neg_neg, hXX, add_comm]
    have h0 := hint (fun z => v z + fieldSymmetryAction negationLift (v (-z))) hsd (hvc.add hwc)
      ((tsupport_add _ _).trans (Set.union_subset hvs hws)) heqv
    rw [hIJ _ hsd] at h0
    have hadd : ∫ z, adjointIntegrand adjointSymbolReal adjointSymbolImag F ψ (fun z => v z + fieldSymmetryAction negationLift (v (-z))) z =
        (∫ z, adjointIntegrand adjointSymbolReal adjointSymbolImag F ψ v z) + ∫ z, adjointIntegrand adjointSymbolReal adjointSymbolImag F ψ (fun z => fieldSymmetryAction negationLift (v (-z))) z := by
      rw [← integral_add (integrable_adjointIntegrand adjointSymbolReal adjointSymbolImag isOpen_puncturedPlane hF hψ.continuousOn hv hvc hvs)
        (integrable_adjointIntegrand adjointSymbolReal adjointSymbolImag isOpen_puncturedPlane hF hψ.continuousOn hwd hwc hws)]
      exact integral_congr_ae (Eventually.of_forall fun z =>
        adjointIntegrand_add adjointSymbolReal adjointSymbolImag F ψ (hv.differentiable (by simp)) (hwd.differentiable (by simp)) z)
    have hsym : ∫ z, adjointIntegrand adjointSymbolReal adjointSymbolImag F ψ (fun z => fieldSymmetryAction negationLift (v (-z))) z = ∫ z, adjointIntegrand adjointSymbolReal adjointSymbolImag F ψ v z := by
      rw [← hIJ _ hwd, ← hIJ _ hv, hcovI v hv]
    rw [hadd, hsym] at h0
    exact add_self_eq_zero.1 h0
  have heq := adjointSymbol_derivAlong_eq_of_integral_inner_eq_zero adjointSymbolReal adjointSymbolImag isOpen_puncturedPlane hF hψ hJ0
  let f : ℂ → FieldSpace := fun z => equationToField (ψ z)
  have hfd : ContDiffOn ℝ ∞ f puncturedPlane := equationToField.contDiff.comp_contDiffOn hψ
  let K : ℂ → ℝ := fun x => Real.exp ((warpedMetric τ).logConformalFactor x) * ∑ i, ‖zerothOrderPart (doubletCouplings t₀ t') (warpedMetric τ) x (c x) (fieldOrthonormalBasis i)‖
  have hK : ContinuousOn K puncturedPlane :=
    (hm.contDiffOn_logConformalFactor.continuousOn.rexp).mul (continuousOn_finset_sum _ fun i _ => (continuousOn_zerothOrderPart_apply hm _ hc.continuousOn (fieldOrthonormalBasis i)).norm)
  have hdb : ∀ x ∈ puncturedPlane, ‖dbar fieldComplexStructure f x‖ ≤ K x * ‖f x‖ := by
    intro x hx
    have hψx : DifferentiableAt ℝ ψ x := (hψ.differentiableOn (by simp)).differentiableAt (isOpen_puncturedPlane.mem_nhds hx)
    have e1 : dbar fieldComplexStructure f x = fieldRearrange (F x) := by
      simp only [dbar, f]; rw [derivAlongReal_clm_comp equationToField hψx, derivAlongImag_clm_comp equationToField hψx, equationToField_sub_fieldComplexStructure_equationToField, heq x hx]
    have hvx : (warpedMetric τ).volumeDensity x = Real.exp ((warpedMetric τ).logConformalFactor x) * ρ x := by
      simp only [ρ]; rw [← mul_assoc, ← Real.exp_add]; simp
    have hfn : ‖f x‖ = ρ x * ‖χ x‖ := by
      simp only [f, norm_equationToField, ψ, norm_smul_eq_abs_mul, abs_of_pos (hρpos x hx)]
    rw [e1, norm_fieldRearrange, norm_smul_eq_abs_mul, hfn, hvx, abs_of_nonneg (by have := hρpos x hx; positivity)]
    calc Real.exp ((warpedMetric τ).logConformalFactor x) * ρ x * ‖zerothOrderPartAdjoint (doubletCouplings t₀ t') (warpedMetric τ) c χ x‖ ≤
        Real.exp ((warpedMetric τ).logConformalFactor x) * ρ x * ((∑ i, ‖zerothOrderPart (doubletCouplings t₀ t') (warpedMetric τ) x (c x) (fieldOrthonormalBasis i)‖) * ‖χ x‖) :=
          mul_le_mul_of_nonneg_left (norm_zerothOrderPartAdjoint_le _ _ _ _ _) (by have := hρpos x hx; positivity)
      _ = K x * (ρ x * ‖χ x‖) := by simp only [K]; ring
  have hbound : ∀ z ∈ puncturedPlane, ∃ C, ∀ᶠ x in 𝓝 z, ‖dbar fieldComplexStructure f x‖ ≤ C * ‖f x‖ := by
    intro z hz
    refine ⟨K z + 1, ?_⟩
    have hKz : ∀ᶠ x in 𝓝 z, K x < K z + 1 :=
      (hK.continuousAt (isOpen_puncturedPlane.mem_nhds hz)).eventually (gt_mem_nhds (lt_add_one (K z)))
    filter_upwards [isOpen_puncturedPlane.mem_nhds hz, hKz] with x hx hKx
    exact (hdb x hx).trans (mul_le_mul_of_nonneg_right hKx.le (norm_nonneg _))
  have hfO : ∀ z ∈ O, f z = 0 := by
    intro z hz; simp only [f, ψ, hχO z hz, smul_zero, map_zero]
  intro z hz
  have hf0 := (Fact.out : DbarUniqueContinuation) FieldSpace fieldComplexStructure fieldComplexStructure_isOrthogonalComplexStructure puncturedPlane O f isOpen_puncturedPlane isPreconnected_puncturedPlane hfd hbound hO hOne hOsub hfO z hz
  have hψ0 : ψ z = 0 := by
    have : ‖equationToField (ψ z)‖ = 0 := by simp only [f] at hf0; rw [hf0, norm_zero]
    rwa [norm_equationToField, norm_eq_zero] at this
  exact eq_zero_of_smul_eq_zero_of_ne_zero (hρpos z hz).ne' hψ0

instance instFactCokernelUniqueContinuation
    [Fact LinearizationCoordFormulas] [Fact ConformalCoordChangeCovariance] [Fact FrameChangeActionProperties] [Fact InterpolatedMetricFamilyProperties] [Fact DbarIntegralIdentities] [Fact DbarUniqueContinuation] : Fact CokernelUniqueContinuation :=
  ⟨cokernelUniqueContinuation_holds⟩

end MonopoleEquations
