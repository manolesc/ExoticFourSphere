import MonopoleEquations.ConnectionsAndCurvature.SignTrivializationGluing
open scoped RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace LineBundleSignTrivialization

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {κ : TransitionCocycle 𝒜 W} {π : 𝒜.LocalFamily (W →L[ℝ] W)} {O₀ O₁ : Set X} {g₀ g₁ : ChartBasisIndex 𝒜 W → X → ℝ} {s₀ : ℝ}

open Classical in
def gluedUnitSection (π : 𝒜.LocalFamily (W →L[ℝ] W)) (O₀ : Set X) (g₀ g₁ : ChartBasisIndex 𝒜 W → X → ℝ) (s₀ : ℝ) : 𝒜.LocalFamily W :=
  fun a x => if h : ∃ m, π a x (fiberBasis W m) ≠ 0 then
    gluedSigns O₀ g₀ g₁ s₀ (a, h.choose) ((𝒜.chart a).symm x) • localUnitSection π (a, h.choose) ((𝒜.chart a).symm x) else 0

theorem chart_symm_mem_nonvanishingLocus {a : Fin 𝒜.numCharts} {m} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (hm : π a x (fiberBasis W m) ≠ 0) :
    (𝒜.chart a).symm x ∈ nonvanishingLocus π (a, m) :=
  ⟨(𝒜.chart a).map_target hx, by simp only [(𝒜.chart a).right_inv hx]; exact hm⟩

theorem localUnitSection_chart_symm {a : Fin 𝒜.numCharts} {m} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    localUnitSection π (a, m) ((𝒜.chart a).symm x) = normalizedProjBasisVector π (a, m) x := by
  show normalizedProjBasisVector π (a, m) (𝒜.chart a ((𝒜.chart a).symm x)) = _
  rw [(𝒜.chart a).right_inv hx]

theorem gluedUnitSection_eq (G : SignTrivializationGluing κ π O₀ O₁ g₀ g₁ s₀) (H : IsLineProjectionFamily κ π) {a : Fin 𝒜.numCharts} {m} {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget a) (hm : π a x (fiberBasis W m) ≠ 0) :
    gluedUnitSection π O₀ g₀ g₁ s₀ a x = gluedSigns O₀ g₀ g₁ s₀ (a, m) ((𝒜.chart a).symm x) • localUnitSection π (a, m) ((𝒜.chart a).symm x) := by
  have hex : ∃ m, π a x (fiberBasis W m) ≠ 0 := ⟨m, hm⟩
  rw [gluedUnitSection, dif_pos hex]
  have e := gluedSigns_smul_localUnitSection_eq_cocycle G H (chart_symm_mem_nonvanishingLocus hx hex.choose_spec) (chart_symm_mem_nonvanishingLocus hx hm)
  rw [e]
  have hr : κ a a (𝒜.chart a ((𝒜.chart a).symm x)) = 1 := by
    rw [(𝒜.chart a).right_inv hx]; exact H.isOrthogonalCocycle.apply_self_eq_one a x hx
  simp only [hr, ContinuousLinearMap.one_apply]

theorem norm_gluedUnitSection_and_proj_eq (G : SignTrivializationGluing κ π O₀ O₁ g₀ g₁ s₀) (H : IsLineProjectionFamily κ π) {a : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget a) : ‖gluedUnitSection π O₀ g₀ g₁ s₀ a x‖ = 1 ∧
      ∀ w, π a x w = ⟪gluedUnitSection π O₀ g₀ g₁ s₀ a x, w⟫ • gluedUnitSection π O₀ g₀ g₁ s₀ a x := by
  obtain ⟨m, hm⟩ := exists_fiberBasis_apply_ne_zero H hx
  have hp := chart_symm_mem_nonvanishingLocus hx hm
  rw [gluedUnitSection_eq G H hx hm]
  have hl : IsUnitGeneratorOfProjection (π a x) (localUnitSection π (a, m) ((𝒜.chart a).symm x)) := by
    have := isUnitGeneratorOfProjection_localUnitSection H hp
    simp only [(𝒜.chart a).right_inv hx] at this
    exact this
  have hs := gluedSigns_sq G hp
  have hl' := hl.of_norm_eq_one_of_apply_eq (v := gluedSigns O₀ g₀ g₁ s₀ (a, m) ((𝒜.chart a).symm x) • localUnitSection π (a, m) ((𝒜.chart a).symm x))
    (by rw [norm_smul, hl.1, mul_one, Real.norm_eq_abs, ← sq_eq_sq₀ (abs_nonneg _) zero_le_one,
          sq_abs, hs, one_pow])
    (by rw [map_smul, hl.apply_self_eq])
  exact hl'

theorem isSection_gluedUnitSection (G : SignTrivializationGluing κ π O₀ O₁ g₀ g₁ s₀) (H : IsLineProjectionFamily κ π) : κ.IsSection (gluedUnitSection π O₀ g₀ g₁ s₀) := by
  intro a b x hx
  have hxa : x ∈ 𝒜.chartTarget a := hx.1
  have hpb : (𝒜.chart a).symm x ∈ (𝒜.chart b).source := hx.2
  have hy : 𝒜.transition a b x ∈ 𝒜.chartTarget b := (𝒜.chart b).map_source hpb
  obtain ⟨m, hm⟩ := exists_fiberBasis_apply_ne_zero H hxa
  obtain ⟨m', hm'⟩ := exists_fiberBasis_apply_ne_zero H hy
  rw [gluedUnitSection_eq G H hxa hm, gluedUnitSection_eq G H hy hm']
  have hq : (𝒜.chart b).symm (𝒜.transition a b x) = (𝒜.chart a).symm x := (𝒜.chart b).left_inv hpb
  have hj := chart_symm_mem_nonvanishingLocus hy hm'
  rw [hq] at hj ⊢
  have e := gluedSigns_smul_localUnitSection_eq_cocycle G H (chart_symm_mem_nonvanishingLocus hxa hm) hj
  simp only [(𝒜.chart a).right_inv hxa] at e
  exact e

theorem isSmooth_gluedUnitSection (G : SignTrivializationGluing κ π O₀ O₁ g₀ g₁ s₀) (H : IsLineProjectionFamily κ π) : 𝒜.IsSmooth (gluedUnitSection π O₀ g₀ g₁ s₀) := by
  intro a x₀ hx₀
  obtain ⟨m, hm⟩ := exists_fiberBasis_apply_ne_zero H hx₀
  have hU : 𝒜.chartTarget a ∈ 𝓝 x₀ := (𝒜.chart a).open_target.mem_nhds hx₀
  have hg : ContDiffAt ℝ ∞ (fun x => π a x (fiberBasis W m)) x₀ :=
    ((H.isSmooth a).contDiffAt hU).clm_apply contDiffAt_const
  have hne : ∀ᶠ x in 𝓝 x₀, π a x (fiberBasis W m) ≠ 0 := hg.continuousAt.eventually_ne hm
  have hev : ∀ᶠ x in 𝓝 x₀, gluedSigns O₀ g₀ g₁ s₀ (a, m) ((𝒜.chart a).symm x) =
      gluedSigns O₀ g₀ g₁ s₀ (a, m) ((𝒜.chart a).symm x₀) :=
    ((𝒜.chart a).continuousAt_symm hx₀).eventually (gluedSigns_eventually_eq G H (chart_symm_mem_nonvanishingLocus hx₀ hm))
  have hnv : ContDiffAt ℝ ∞ (fun x => gluedSigns O₀ g₀ g₁ s₀ (a, m) ((𝒜.chart a).symm x₀) •
      (‖π a x (fiberBasis W m)‖⁻¹ • π a x (fiberBasis W m))) x₀ :=
    contDiffAt_const.smul (((hg.norm ℝ hm).inv (norm_ne_zero_iff.mpr hm)).smul hg)
  refine (hnv.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hU, hne, hev] with x hx hxm hxe
  rw [gluedUnitSection_eq G H hx hxm, hxe, localUnitSection_chart_symm hx]
  rfl

end LineBundleSignTrivialization
end MonopoleEquations
