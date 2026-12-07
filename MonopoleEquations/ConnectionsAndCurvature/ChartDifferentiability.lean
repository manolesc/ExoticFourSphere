import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped RealInnerProductSpace ContDiff Manifold Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace MetricAtlasIndependence

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]

theorem contDiffOn_chart_comp_symm {φ φ' : OpenPartialHomeomorph X RealFourSpace} (h : φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X)
    (h' : φ' ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X) :
    ContDiffOn ℝ ∞ (φ' ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' φ'.source) := by
  have hc := IsManifold.compatible_of_mem_maximalAtlas h h'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hc
  have h1 := hc.1
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    range_id, preimage_id, inter_univ, Function.id_comp, Function.comp_id] at h1
  convert h1 using 1
  · rfl
  · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]

theorem mdifferentiableAt_chart {φ : OpenPartialHomeomorph X RealFourSpace} (h : φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X)
    {p : X} (hp : p ∈ φ.source) : MDifferentiableAt (𝓡 4) (𝓡 4) φ p :=
  ((contMDiffOn_of_mem_maximalAtlas h).mdifferentiableOn (by simp)).mdifferentiableAt
    (φ.open_source.mem_nhds hp)

theorem mdifferentiableAt_chart_symm {φ : OpenPartialHomeomorph X RealFourSpace} (h : φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X)
    {x : RealFourSpace} (hx : x ∈ φ.target) : MDifferentiableAt (𝓡 4) (𝓡 4) φ.symm x :=
  ((contMDiffOn_symm_of_mem_maximalAtlas h).mdifferentiableOn (by simp)).mdifferentiableAt
    (φ.open_target.mem_nhds hx)

theorem mfderiv_chart_eq_fderiv_comp_symm {φ φ' : OpenPartialHomeomorph X RealFourSpace} (h : φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X)
    (h' : φ' ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X) {p : X} (hp : p ∈ φ.source) (hp' : p ∈ φ'.source)
    (v : RealFourSpace) : mfderiv (𝓡 4) (𝓡 4) φ' p v =
      fderiv ℝ (φ' ∘ φ.symm) (φ p) (mfderiv (𝓡 4) (𝓡 4) φ p v) := by
  have hmem : φ p ∈ φ.target ∩ φ.symm ⁻¹' φ'.source :=
    ⟨φ.map_source hp, by simp only [mem_preimage, φ.left_inv hp]; exact hp'⟩
  have hopen : IsOpen (φ.target ∩ φ.symm ⁻¹' φ'.source) :=
    φ.isOpen_inter_preimage_symm φ'.open_source
  have hg : MDifferentiableAt (𝓡 4) (𝓡 4) (φ' ∘ φ.symm) (φ p) :=
    ((((contDiffOn_chart_comp_symm h h').differentiableOn (by simp)).differentiableAt
      (hopen.mem_nhds hmem))).mdifferentiableAt
  have heq : (φ' : X → RealFourSpace) =ᶠ[𝓝 p] (φ' ∘ φ.symm) ∘ φ :=
    Filter.eventually_of_mem (φ.open_source.mem_nhds hp) fun q hq => by
      simp only [Function.comp_apply, φ.left_inv hq]
  rw [heq.mfderiv_eq, mfderiv_comp p hg (mdifferentiableAt_chart h hp), mfderiv_eq_fderiv]
  rfl

theorem exists_mfderiv_chart_eq {φ : OpenPartialHomeomorph X RealFourSpace} (h : φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X)
    {p : X} (hp : p ∈ φ.source) (w : RealFourSpace) :
    ∃ v : RealFourSpace, mfderiv (𝓡 4) (𝓡 4) φ p v = w := by
  have hc := mfderiv_comp_of_eq (mdifferentiableAt_chart h hp) (mdifferentiableAt_chart_symm h (φ.map_source hp)) (φ.left_inv hp)
  have heq : (φ ∘ φ.symm : RealFourSpace → RealFourSpace) =ᶠ[𝓝 (φ p)] id :=
    Filter.eventually_of_mem (φ.open_target.mem_nhds (φ.map_source hp)) fun y hy => by
      simp only [Function.comp_apply, φ.right_inv hy, id]
  rw [heq.mfderiv_eq, mfderiv_id] at hc
  have := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L w) hc
  change w = mfderiv (𝓡 4) (𝓡 4) φ (φ.symm (φ p)) (mfderiv (𝓡 4) (𝓡 4) φ.symm (φ p) w) at this
  generalize hq : φ.symm (φ p) = q at this
  have e : q = p := hq ▸ φ.left_inv hp
  subst e
  exact ⟨_, this.symm⟩

theorem inner_apply_apply_of_norm_apply {O : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v, ‖O v‖ = ‖v‖) (v w : RealFourSpace) : ⟪O v, O w⟫ = ⟪v, w⟫ := by
  let L : RealFourSpace →ₗᵢ[ℝ] RealFourSpace := { toLinearMap := O.toLinearMap, norm_map' := h }
  exact L.inner_map_map v w

end MetricAtlasIndependence
end MonopoleEquations
