import MonopoleEquations.RadialAndCylinderGauges.LinearizationPrincipalPart
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace LinearizationAdjoint
open PlanarFieldEquations

section
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]

theorem eventuallyEq_zero_of_tsupport_subset_of_notMem {U : Set ℂ} {v : ℂ → A} (hs : tsupport v ⊆ U) {z : ℂ} (hz : z ∉ U) : v =ᶠ[𝓝 z] 0 :=
  notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hs h)

theorem continuous_inner_of_tsupport_subset {U : Set ℂ} (hU : IsOpen U) {v : ℂ → A} (hv : Continuous v) (hs : tsupport v ⊆ U)
    {F : ℂ → A} (hF : ContinuousOn F U) : Continuous fun z => ⟪v z, F z⟫ := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ U
  · exact hv.continuousAt.inner (hF.continuousAt (hU.mem_nhds hz))
  · have h0 := eventuallyEq_zero_of_tsupport_subset_of_notMem hs hz
    have : (fun z => ⟪v z, F z⟫) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := h0.mono fun x hx => by simp [hx]
    exact continuousAt_const.congr this.symm

theorem contDiff_inner_clm_of_tsupport_subset {U : Set ℂ} (hU : IsOpen U) {v : ℂ → A} (hv : ContDiff ℝ ∞ v) (hs : tsupport v ⊆ U)
    (Q : B →L[ℝ] A) {ψ : ℂ → B} (hψ : ContDiffOn ℝ ∞ ψ U) : ContDiff ℝ 1 fun z => ⟪v z, Q (ψ z)⟫ := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ U
  · have h1 : ContDiffAt ℝ 1 ψ z := (hψ.contDiffAt (hU.mem_nhds hz)).of_le (by exact_mod_cast le_top)
    exact (hv.contDiffAt.of_le (by exact_mod_cast le_top)).inner ℝ (Q.contDiff.contDiffAt.comp z h1)
  · have h0 := eventuallyEq_zero_of_tsupport_subset_of_notMem hs hz
    have : (fun z => ⟪v z, Q (ψ z)⟫) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := h0.mono fun x hx => by simp [hx]
    exact contDiffAt_const.congr_of_eventuallyEq this

theorem hasCompactSupport_inner_left {v : ℂ → A} (hc : HasCompactSupport v) (G : ℂ → A) : HasCompactSupport fun z => ⟪v z, G z⟫ :=
  hc.mono fun z hz h => hz (by simp [h])

theorem fderiv_inner_clm_of_tsupport_subset {U : Set ℂ} (hU : IsOpen U) {v : ℂ → A} (hv : ContDiff ℝ ∞ v) (hs : tsupport v ⊆ U)
    (Q : B →L[ℝ] A) {ψ : ℂ → B} (hψ : ContDiffOn ℝ ∞ ψ U) (z w : ℂ) :
    fderiv ℝ (fun z => ⟪v z, Q (ψ z)⟫) z w = ⟪fderiv ℝ v z w, Q (ψ z)⟫ + ⟪v z, Q (fderiv ℝ ψ z w)⟫ := by
  by_cases hz : z ∈ U
  · have h1 : DifferentiableAt ℝ ψ z :=
      (hψ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
    have hvd : DifferentiableAt ℝ v z := hv.differentiable (by simp) z
    have hd := (hvd.hasFDerivAt.inner ℝ (Q.hasFDerivAt.comp z h1.hasFDerivAt)).fderiv
    simp only [Function.comp_def] at hd
    rw [hd]
    simp [fderivInnerCLM_apply, add_comm]
  · have h0 := eventuallyEq_zero_of_tsupport_subset_of_notMem hs hz
    have hX : (fun z => ⟪v z, Q (ψ z)⟫) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := h0.mono fun x hx => by simp [hx]
    have hv0 : v z = 0 := h0.self_of_nhds
    rw [hX.fderiv_eq, h0.fderiv_eq]
    simp [hv0]

theorem eq_zero_of_ae_eq_zero_of_continuousOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℝ} (hf : ContinuousOn f U)
    (h : ∀ᵐ x ∂(volume : Measure ℂ), x ∈ U → f x = 0) : ∀ z ∈ U, f z = 0 := by
  intro z hz
  by_contra hne
  have hS : IsOpen (U ∩ f ⁻¹' {0}ᶜ) := hf.isOpen_inter_preimage hU isOpen_compl_singleton
  have hpos := hS.measure_pos (volume : Measure ℂ) ⟨z, hz, hne⟩
  rw [ae_iff] at h
  have : volume (U ∩ f ⁻¹' {0}ᶜ) = 0 :=
    measure_mono_null (t := {a | ¬(a ∈ U → f a = 0)}) (fun x (hx : x ∈ U ∩ f ⁻¹' {0}ᶜ) (hx' : x ∈ U → f x = 0) => hx.2 (hx' hx.1)) h
  exact hpos.ne' this

theorem eq_zero_of_integral_inner_eq_zero {U : Set ℂ} (hU : IsOpen U) {R : ℂ → A} (hR : ContinuousOn R U)
    (h : ∀ v : ℂ → A, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U → ∫ z, ⟪v z, R z⟫ = 0) :
    ∀ z ∈ U, R z = 0 := by
  have key : ∀ e : A, ∀ z ∈ U, ⟪e, R z⟫ = 0 := by
    intro e
    refine eq_zero_of_ae_eq_zero_of_continuousOn hU (continuousOn_const.inner hR) ?_
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((continuousOn_const.inner hR).locallyIntegrableOn hU.measurableSet) fun g hg hgc hgs => ?_
    have := h (fun z => g z • e) (hg.smul contDiff_const) (hgc.smul_right) ((tsupport_smul_subset_left _ _).trans hgs)
    simpa [inner_smul_left] using this
  intro z hz
  have := key (R z) z hz
  exact inner_self_eq_zero.1 this

theorem adjointSymbol_derivAlong_eq_of_integral_inner_eq_zero [Fact DbarIntegralIdentities] (Qt Qh : B →L[ℝ] A) {U : Set ℂ} (hU : IsOpen U) {F : ℂ → A} {ψ : ℂ → B}
    (hF : ContinuousOn F U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (h : ∀ v : ℂ → A, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
      ∫ z, (⟪v z, F z⟫ + ⟪derivAlongReal v z, Qt (ψ z)⟫ + ⟪derivAlongImag v z, Qh (ψ z)⟫) = 0) :
    ∀ z ∈ U, Qt (derivAlongReal ψ z) + Qh (derivAlongImag ψ z) = F z := by
  have hdψ : ∀ w : ℂ, ContinuousOn (fun z => fderiv ℝ ψ z w) U := fun w =>
    ((hψ.continuousOn_fderiv_of_isOpen hU (by exact_mod_cast le_top)).clm_apply continuousOn_const)
  have hRc : ContinuousOn (fun z => F z - (Qt (derivAlongReal ψ z) + Qh (derivAlongImag ψ z))) U :=
    hF.sub ((Qt.continuous.comp_continuousOn (hdψ 1)).add (Qh.continuous.comp_continuousOn (hdψ Complex.I)))
  have hz := eq_zero_of_integral_inner_eq_zero hU hRc fun v hv hvc hvs => by
    have hX := contDiff_inner_clm_of_tsupport_subset hU hv hvs Qt hψ
    have hY := contDiff_inner_clm_of_tsupport_subset hU hv hvs Qh hψ
    have hXc := hasCompactSupport_inner_left hvc (fun z => Qt (ψ z))
    have hYc := hasCompactSupport_inner_left hvc (fun z => Qh (ψ z))
    have hdb := (Fact.out : DbarIntegralIdentities).1 _ _ hX hY hXc hYc
    have e1 : ∀ z, (⟪v z, F z⟫ + ⟪derivAlongReal v z, Qt (ψ z)⟫ + ⟪derivAlongImag v z, Qh (ψ z)⟫) =
        ⟪v z, F z - (Qt (derivAlongReal ψ z) + Qh (derivAlongImag ψ z))⟫ +
          (derivAlongReal (fun z => ⟪v z, Qt (ψ z)⟫) z + derivAlongImag (fun z => ⟪v z, Qh (ψ z)⟫) z) := by
      intro z
      simp only [derivAlongReal, derivAlongImag, fderiv_inner_clm_of_tsupport_subset hU hv hvs Qt hψ, fderiv_inner_clm_of_tsupport_subset hU hv hvs Qh hψ, inner_sub_right, inner_add_right]
      ring
    have hi1 : Integrable fun z => ⟪v z, F z - (Qt (derivAlongReal ψ z) + Qh (derivAlongImag ψ z))⟫ :=
      (continuous_inner_of_tsupport_subset hU hv.continuous hvs hRc).integrable_of_hasCompactSupport (hasCompactSupport_inner_left hvc _)
    have hcX : Continuous (derivAlongReal fun z => ⟪v z, Qt (ψ z)⟫) :=
      (hX.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcY : Continuous (derivAlongImag fun z => ⟪v z, Qh (ψ z)⟫) :=
      (hY.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hi2 : Integrable fun z => derivAlongReal (fun z => ⟪v z, Qt (ψ z)⟫) z + derivAlongImag (fun z => ⟪v z, Qh (ψ z)⟫) z :=
      (hcX.add hcY).integrable_of_hasCompactSupport ((hXc.fderiv_apply (𝕜 := ℝ) 1).add (hYc.fderiv_apply (𝕜 := ℝ) Complex.I))
    have := h v hv hvc hvs
    rw [funext e1, integral_add hi1 hi2, hdb, add_zero] at this
    exact this
  intro z hzU
  exact (sub_eq_zero.1 (hz z hzU)).symm
end

end LinearizationAdjoint
end MonopoleEquations
