import MonopoleEquations.RoundFourSphere.ModuliChartStatements
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
noncomputable section
namespace MonopoleEquations
namespace KernelDimensionBound

section
variable {Sec Hx W Lh E : Type} [AddCommGroup Sec] [Module ℝ Sec] [AddCommGroup Hx] [Module ℝ Hx]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Lh] [Module ℝ Lh] [AddCommGroup E] [Module ℝ E]

def basedGaugeDirections (ι : Sec →ₗ[ℝ] Hx) (Lm : Sec →ₗ[ℝ] W) (d : Lh →ₗ[ℝ] Hx) (ev : Lh →ₗ[ℝ] E) : Submodule ℝ W :=
  Submodule.map (Lm.comp (LinearMap.fst ℝ Sec Lh))
    (LinearMap.ker (((ι.comp (LinearMap.fst ℝ Sec Lh)) - d.comp (LinearMap.snd ℝ Sec Lh)).prod
      (ev.comp (LinearMap.snd ℝ Sec Lh))))

theorem mem_basedGaugeDirections {ι : Sec →ₗ[ℝ] Hx} {Lm : Sec →ₗ[ℝ] W} {d : Lh →ₗ[ℝ] Hx} {ev : Lh →ₗ[ℝ] E} {b : W} :
    b ∈ basedGaugeDirections ι Lm d ev ↔ ∃ w ξ, ι w = d ξ ∧ ev ξ = 0 ∧ Lm w = b := by
  constructor
  · rintro ⟨⟨w, ξ⟩, h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at h
    simp only [LinearMap.prod_apply, Function.prod, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, Prod.mk_eq_zero, sub_eq_zero] at h
    exact ⟨w, ξ, h.1, h.2, rfl⟩
  · rintro ⟨w, ξ, h1, h2, rfl⟩
    refine ⟨⟨w, ξ⟩, ?_, rfl⟩
    simp [h1, h2]

theorem finrank_le_finrank_of_injective (ι : Sec →ₗ[ℝ] Hx) (hι : Function.Injective ι) (Lm : Sec →ₗ[ℝ] W)
    (hL : Function.Injective Lm) (d : Lh →ₗ[ℝ] Hx) (ev : Lh →ₗ[ℝ] E) (K : Submodule ℝ W)
    [FiniteDimensional ℝ K] (H : Submodule ℝ Hx)
    (hH : ∀ a ∈ H, ∃ u, ι u = a ∧ ∃ w ξ, ι w = d ξ ∧ ev ξ = 0 ∧ Lm u + Lm w ∈ K)
    (hinj : ∀ ξ, ev ξ = 0 → d ξ ∈ H → ξ = 0) :
    Module.finrank ℝ H ≤ Module.finrank ℝ K := by
  set D := basedGaugeDirections ι Lm d ev
  set H' := H.comap ι
  set g : Sec →ₗ[ℝ] W ⧸ D := D.mkQ.comp Lm
  have hmap : H'.map ι = H := by
    apply le_antisymm (Submodule.map_comap_le ι H)
    intro a ha
    obtain ⟨u, rfl, -⟩ := hH a ha
    exact ⟨u, ha, rfl⟩
  have e1 : Module.finrank ℝ H' = Module.finrank ℝ H := by
    rw [← hmap]; exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective ι hι H'))
  have ginj : Function.Injective (g.domRestrict H') := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨u, hu⟩ h
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at h
    have h' : Lm u ∈ D := (Submodule.Quotient.mk_eq_zero D).1 h
    obtain ⟨w, ξ, h1, h2, h3⟩ := mem_basedGaugeDirections.1 h'
    have hw : w = u := hL h3
    subst hw
    have hξ : ξ = 0 := hinj ξ h2 (h1 ▸ hu)
    have : ι w = 0 := by rw [h1, hξ, map_zero]
    have : w = 0 := hι (this.trans (map_zero ι).symm)
    simp [this]
  have e2 : Module.finrank ℝ (H'.map g) = Module.finrank ℝ H' := by
    rw [← LinearMap.range_domRestrict]; exact LinearMap.finrank_range_of_inj ginj
  have hle : H'.map g ≤ K.map D.mkQ := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨u', hu', w, ξ, h1, h2, h3⟩ := hH (ι u) hu
    have : u' = u := hι hu'
    subst this
    refine ⟨Lm u' + Lm w, h3, ?_⟩
    have hwD : Lm w ∈ D := mem_basedGaugeDirections.2 ⟨w, ξ, h1, h2, rfl⟩
    simp only [g, LinearMap.comp_apply, Submodule.mkQ_apply, map_add]
    rw [(Submodule.Quotient.mk_eq_zero D).2 hwD, add_zero]
  calc Module.finrank ℝ H = Module.finrank ℝ (H'.map g) := by rw [e2, e1]
    _ ≤ Module.finrank ℝ (K.map D.mkQ) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ K := Submodule.finrank_map_le _ _

end

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {v : TwoChartConnection r s} {T : InversionChartPair X}

def oneFormFlatComponents (Γ : AntiSelfDualGaugeSystem v T) : Γ.smoothConfigSections →ₗ[ℝ] (RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) where
  toFun u := fun y => (roundConformalFactor y)⁻¹ • (u.1 T.originChartIndex y).fst
  map_add' u u' := by
    funext y
    simp [smul_add]
  map_smul' c u := by
    funext y
    simp [smul_comm c]

theorem roundConformalFactor_pos (y : RealFourSpace) : 0 < roundConformalFactor y := by unfold roundConformalFactor; positivity

theorem finiteDimensional_span_codiffSelfDualL2Kernel [Fact CotangentAdjointRepresentationProperties] [Fact ChiralAdjointL2KernelEqKernel] [Fact ChiralOperatorSolvableOrthogonalToKernel] (hv : v.IsSmoothAntiSelfDual) :
    FiniteDimensional ℝ (Submodule.span ℝ v.codiffSelfDualL2Kernel) := by
  have hp := (Fact.out : CotangentAdjointRepresentationProperties) r s
  rw [hp.2.2.2.2.2 v, (Fact.out : ChiralAdjointL2KernelEqKernel) r s (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (cotangentAdjointRepresentation r s) (fun _ => 0) hp.1 v hv]
  exact ((Fact.out : ChiralOperatorSolvableOrthogonalToKernel) r s (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (cotangentAdjointRepresentation r s) (fun _ => 0) hp.1 v hv).1

end KernelDimensionBound
open KernelDimensionBound

theorem harmonicKernelFinrankLe [Fact LinearizationOnSmoothSections] [Fact FiniteIndexLinearConditions] [Fact ZeroSetCorrespondence] [Fact SelfDualClosedFormDecomposition] [Fact CotangentAdjointRepresentationProperties] [Fact ChiralAdjointL2KernelEqKernel]
    [Fact ChiralOperatorSolvableOrthogonalToKernel] : HarmonicKernelFinrankLe := by
  intro X _ _ _ _ _ _ _ T r s v hv Γ H _ hH hinj
  have hK := finiteDimensional_span_codiffSelfDualL2Kernel (v := v) hv
  have tan := (Fact.out : LinearizationOnSmoothSections) X T r s v hv Γ
  have lin := (Fact.out : FiniteIndexLinearConditions) X T r s v hv Γ
  have zer := (Fact.out : ZeroSetCorrespondence) X T r s v hv Γ
  have hL : Function.Injective (oneFormFlatComponents Γ) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    apply tan.2.2.1 u
    intro y
    have := congrFun (LinearMap.mem_ker.1 hu) y
    simp only [oneFormFlatComponents, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero (roundConformalFactor_pos y).ne')
  refine finrank_le_finrank_of_injective Γ.toConfigCompletion zer.2.2.2.2.2 (oneFormFlatComponents Γ) hL (Γ.gaugeSystem.infinitesimalAction 0 0).toLinearMap Γ.evalAtInfinity.toLinearMap
    (Submodule.span ℝ v.codiffSelfDualL2Kernel) H ?_ hinj
  intro a ha
  have h1 := (hH a ha).1
  have h2 := (hH a ha).2
  have h3 := tan.1 a h1 h2
  obtain ⟨u, hu, hdd⟩ := h3
  refine ⟨u, hu, ?_⟩
  have h4 := tan.2.1 u
  have h5 := (Fact.out : SelfDualClosedFormDecomposition) r s v hv _ _ h4 hdd
  obtain ⟨ξ, ξ1, h0, h01, hK'⟩ := h5
  have h6 := tan.2.2.2 ξ ξ1 h0
  obtain ⟨ζ, w, hζ, hdw, hw⟩ := h6
  refine ⟨w, Γ.scaledSystem.infinitesimalScale.toCompletedLevel (7 + 2) ζ, hdw.symm, ?_, ?_⟩
  · have h7 := lin.2.2.2.2.2.2.1 ζ
    show Γ.evalAtInfinity (Γ.scaledSystem.infinitesimalScale.toCompletedLevel (7 + 2) ζ) = 0
    rw [h7, hζ, h01]
  · apply Submodule.subset_span
    convert hK' using 1
    funext y
    simp only [oneFormFlatComponents, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, hw y, sub_eq_add_neg]

instance instFactHarmonicKernelFinrankLe
    [Fact LinearizationOnSmoothSections] [Fact FiniteIndexLinearConditions] [Fact ZeroSetCorrespondence] [Fact SelfDualClosedFormDecomposition] [Fact CotangentAdjointRepresentationProperties] [Fact ChiralAdjointL2KernelEqKernel]
    [Fact ChiralOperatorSolvableOrthogonalToKernel] : Fact HarmonicKernelFinrankLe := ⟨harmonicKernelFinrankLe⟩

end MonopoleEquations
