import MonopoleEquations.ConnectionsAndCurvature.UnitGeneratorOfProjection
open scoped RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace LineBundleSignTrivialization

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

structure IsLineProjectionFamily (κ : TransitionCocycle 𝒜 W) (π : 𝒜.LocalFamily (W →L[ℝ] W)) : Prop where
  isOrthogonalCocycle : κ.IsOrthogonalCocycle
  isSmooth : 𝒜.IsSmooth π
  proj_comp_cocycle_eq_cocycle_comp_proj : ∀ a b, ∀ x ∈ 𝒜.overlap a b, π a x ∘L κ a b x = κ a b x ∘L π b (𝒜.transition a b x)
  exists_unit_proj_eq_inner_smul : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ v : W, ‖v‖ = 1 ∧ ∀ w, π a x w = ⟪v, w⟫ • v

variable (W) in
def fiberBasis : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W := Module.finBasis ℝ W

variable (𝒜 W) in
abbrev ChartBasisIndex : Type := Fin 𝒜.numCharts × Fin (Module.finrank ℝ W)

def nonvanishingLocus (π : 𝒜.LocalFamily (W →L[ℝ] W)) (i : ChartBasisIndex 𝒜 W) : Set X :=
  {p | p ∈ (𝒜.chart i.1).source ∧ π i.1 (𝒜.chart i.1 p) (fiberBasis W i.2) ≠ 0}

def normalizedProjBasisVector (π : 𝒜.LocalFamily (W →L[ℝ] W)) (i : ChartBasisIndex 𝒜 W) (x : RealFourSpace) : W :=
  ‖π i.1 x (fiberBasis W i.2)‖⁻¹ • π i.1 x (fiberBasis W i.2)

def localUnitSection (π : 𝒜.LocalFamily (W →L[ℝ] W)) (i : ChartBasisIndex 𝒜 W) (p : X) : W := normalizedProjBasisVector π i (𝒜.chart i.1 p)

def frameSign (κ : TransitionCocycle 𝒜 W) (π : 𝒜.LocalFamily (W →L[ℝ] W)) (i j : ChartBasisIndex 𝒜 W) (p : X) : ℝ :=
  ⟪localUnitSection π i p, κ i.1 j.1 (𝒜.chart i.1 p) (localUnitSection π j p)⟫

variable {κ : TransitionCocycle 𝒜 W} {π : 𝒜.LocalFamily (W →L[ℝ] W)}

theorem chart_mem_overlap {a b : Fin 𝒜.numCharts} {p : X} (ha : p ∈ (𝒜.chart a).source) (hb : p ∈ (𝒜.chart b).source) :
    𝒜.chart a p ∈ 𝒜.overlap a b :=
  ⟨(𝒜.chart a).map_source ha, by simp [(𝒜.chart a).left_inv ha, hb]⟩

theorem transition_chart_eq {a b : Fin 𝒜.numCharts} {p : X} (ha : p ∈ (𝒜.chart a).source) : 𝒜.transition a b (𝒜.chart a p) = 𝒜.chart b p := by
  simp [FiniteAtlas.transition, (𝒜.chart a).left_inv ha]

theorem exists_fiberBasis_apply_ne_zero (H : IsLineProjectionFamily κ π) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    ∃ m, π a x (fiberBasis W m) ≠ 0 := by
  obtain ⟨v, hv1, hv⟩ := H.exists_unit_proj_eq_inner_smul a x hx
  have hl : IsUnitGeneratorOfProjection (π a x) v := ⟨hv1, hv⟩
  by_contra hcon
  push_neg at hcon
  have h0 : ((π a x : W →L[ℝ] W) : W →ₗ[ℝ] W) = 0 := (fiberBasis W).ext fun m => by simpa using hcon m
  have h1 : π a x v = 0 := by simpa using congrArg (fun f : W →ₗ[ℝ] W => f v) h0
  rw [hl.apply_self_eq] at h1
  simp [h1] at hv1

theorem isUnitGeneratorOfProjection_localUnitSection (H : IsLineProjectionFamily κ π) {i : ChartBasisIndex 𝒜 W} {p : X} (hp : p ∈ nonvanishingLocus π i) :
    IsUnitGeneratorOfProjection (π i.1 (𝒜.chart i.1 p)) (localUnitSection π i p) := by
  obtain ⟨v, hv1, hv⟩ := H.exists_unit_proj_eq_inner_smul i.1 _ ((𝒜.chart i.1).map_source hp.1)
  exact IsUnitGeneratorOfProjection.inv_norm_smul_apply (p := π i.1 (𝒜.chart i.1 p)) ⟨hv1, hv⟩ hp.2

theorem isOpen_nonvanishingLocus (H : IsLineProjectionFamily κ π) (i : ChartBasisIndex 𝒜 W) : IsOpen (nonvanishingLocus π i) := by
  have hc : ContinuousOn (fun x => π i.1 x (fiberBasis W i.2)) (𝒜.chartTarget i.1) :=
    (H.isSmooth i.1).continuousOn.clm_apply continuousOn_const
  have hO := hc.isOpen_inter_preimage (𝒜.chart i.1).open_target (isOpen_compl_singleton (x := (0 : W)))
  have e : nonvanishingLocus π i = (𝒜.chart i.1).source ∩ (𝒜.chart i.1) ⁻¹'
      (𝒜.chartTarget i.1 ∩ (fun x => π i.1 x (fiberBasis W i.2)) ⁻¹' {0}ᶜ) := by
    ext p
    simp only [nonvanishingLocus, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact ⟨fun h => ⟨h.1, (𝒜.chart i.1).map_source h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [e]
  exact (𝒜.chart i.1).continuousOn.isOpen_inter_preimage (𝒜.chart i.1).open_source hO

theorem continuousOn_localUnitSection (H : IsLineProjectionFamily κ π) (i : ChartBasisIndex 𝒜 W) : ContinuousOn (localUnitSection π i) (nonvanishingLocus π i) := by
  have hc : ContinuousOn (fun p => π i.1 (𝒜.chart i.1 p) (fiberBasis W i.2)) (nonvanishingLocus π i) :=
    ((H.isSmooth i.1).continuousOn.comp ((𝒜.chart i.1).continuousOn.mono fun p hp => hp.1)
      fun p hp => (𝒜.chart i.1).map_source hp.1).clm_apply continuousOn_const
  exact (hc.norm.inv₀ fun p hp => norm_ne_zero_iff.mpr hp.2).smul hc

theorem cocycle_localUnitSection_eq_frameSign_smul (H : IsLineProjectionFamily κ π) {i j : ChartBasisIndex 𝒜 W} {p : X} (hi : p ∈ nonvanishingLocus π i) (hj : p ∈ nonvanishingLocus π j) :
    κ i.1 j.1 (𝒜.chart i.1 p) (localUnitSection π j p) = frameSign κ π i j p • localUnitSection π i p ∧ frameSign κ π i j p ^ 2 = 1 := by
  have hx := chart_mem_overlap hi.1 hj.1
  have hli := isUnitGeneratorOfProjection_localUnitSection H hi
  have hlj := isUnitGeneratorOfProjection_localUnitSection H hj
  have h1 : ‖κ i.1 j.1 (𝒜.chart i.1 p) (localUnitSection π j p)‖ = 1 := by rw [H.isOrthogonalCocycle.norm_apply_eq _ _ _ hx, hlj.1]
  have h2 : π i.1 (𝒜.chart i.1 p) (κ i.1 j.1 (𝒜.chart i.1 p) (localUnitSection π j p)) =
      κ i.1 j.1 (𝒜.chart i.1 p) (localUnitSection π j p) := by
    have := congrArg (fun L : W →L[ℝ] W => L (localUnitSection π j p)) (H.proj_comp_cocycle_eq_cocycle_comp_proj _ _ _ hx)
    simp only [ContinuousLinearMap.comp_apply, transition_chart_eq hi.1] at this
    rw [this, hlj.apply_self_eq]
  exact ⟨hli.eq_inner_smul_of_apply_eq h2, hli.inner_sq_eq_one_of_apply_eq h1 h2⟩

theorem continuousOn_frameSign (H : IsLineProjectionFamily κ π) (i j : ChartBasisIndex 𝒜 W) : ContinuousOn (frameSign κ π i j) (nonvanishingLocus π i ∩ nonvanishingLocus π j) := by
  have hk : ContinuousOn (fun p => κ i.1 j.1 (𝒜.chart i.1 p)) (nonvanishingLocus π i ∩ nonvanishingLocus π j) :=
    (H.isOrthogonalCocycle.contDiffOn i.1 j.1).continuousOn.comp ((𝒜.chart i.1).continuousOn.mono fun p hp => hp.1.1)
      fun p hp => chart_mem_overlap hp.1.1 hp.2.1
  exact ((continuousOn_localUnitSection H i).mono Set.inter_subset_left).inner
    (hk.clm_apply ((continuousOn_localUnitSection H j).mono Set.inter_subset_right))

theorem frameSign_mul_frameSign (H : IsLineProjectionFamily κ π) {i j k : ChartBasisIndex 𝒜 W} {p : X} (hi : p ∈ nonvanishingLocus π i) (hj : p ∈ nonvanishingLocus π j)
    (hk : p ∈ nonvanishingLocus π k) : frameSign κ π i j p * frameSign κ π j k p = frameSign κ π i k p := by
  have e1 := (cocycle_localUnitSection_eq_frameSign_smul H hi hj).1
  have e2 := (cocycle_localUnitSection_eq_frameSign_smul H hj hk).1
  have hc := H.isOrthogonalCocycle.mul_comp_eq i.1 j.1 k.1 (𝒜.chart i.1 p) ⟨chart_mem_overlap hi.1 hj.1, chart_mem_overlap hi.1 hk.1⟩
  rw [transition_chart_eq hi.1] at hc
  have e3 : κ i.1 k.1 (𝒜.chart i.1 p) (localUnitSection π k p) = (frameSign κ π j k p * frameSign κ π i j p) • localUnitSection π i p := by
    rw [← hc, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, e2, map_smul, e1, smul_smul]
  show _ = ⟪localUnitSection π i p, κ i.1 k.1 (𝒜.chart i.1 p) (localUnitSection π k p)⟫
  rw [e3, real_inner_smul_right, real_inner_self_eq_norm_sq, (isUnitGeneratorOfProjection_localUnitSection H hi).1]
  ring

end LineBundleSignTrivialization
end MonopoleEquations
