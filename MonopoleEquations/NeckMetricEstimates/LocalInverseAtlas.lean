import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace ParametrizationAtlas

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {ι : Type}

theorem frameChangeDerivative_congr_of_eventuallyEq {e e' : Frame} {φ ψ : RealFourSpace → RealFourSpace} {u : RealFourSpace} (h : φ =ᶠ[𝓝 u] ψ) :
    frameChangeDerivative e e' φ u = frameChangeDerivative e e' ψ u := by
  simp only [frameChangeDerivative, h.eq_of_nhds, h.fderiv_eq]

theorem frame_isSmoothOn_domain (F : LocalFrameSystem X ι) (s : ℝ) (i : ι) : (F.frame i s).IsSmoothOn (F.domain i) := by
  refine ⟨F.isOpen_domain i, ?_, F.frame_isInvertible i s⟩
  exact (F.contDiffOn_frame i).comp (f := fun x : RealFourSpace => ((s, x) : ℝ × RealFourSpace)) (s := F.domain i)
    ((contDiffOn_const).prodMk contDiffOn_id) (fun x hx => ⟨mem_univ _, hx⟩)

theorem isSmoothOn_mono {e : Frame} {U V : Set RealFourSpace} (h : e.IsSmoothOn U) (hV : IsOpen V) (hVU : V ⊆ U) :
    e.IsSmoothOn V := ⟨hV, h.contDiffOn.mono hVU, fun x hx => h.isInvertible x (hVU hx)⟩

theorem continuousAt_parametrization (F : LocalFrameSystem X ι) (i : ι) {u : RealFourSpace} (hu : u ∈ F.domain i) : ContinuousAt (F.parametrization i) u :=
  (F.isLocalDiffeomorphAt i u hu).contMDiffAt.continuousAt

theorem continuousOn_parametrization (F : LocalFrameSystem X ι) (i : ι) : ContinuousOn (F.parametrization i) (F.domain i) :=
  fun _ hu => (continuousAt_parametrization F i hu).continuousWithinAt

theorem continuousAt_of_isSmoothNear {φ : RealFourSpace → RealFourSpace} {u : RealFourSpace} (h : IsSmoothNear φ u) : ContinuousAt φ u :=
  h.self_of_nhds.continuousAt

structure LocalInverseAtlas (F : LocalFrameSystem X ι) where
  numCharts : ℕ
  index : Fin numCharts → ι
  chart : Fin numCharts → OpenPartialHomeomorph X RealFourSpace
  chart_mem_maximalAtlas : ∀ a, chart a ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X
  exists_mem_chart_source : ∀ p, ∃ a, p ∈ (chart a).source
  chart_target_subset : ∀ a, (chart a).target ⊆ F.domain (index a)
  chart_symm_eq_parametrization : ∀ a, ∀ y ∈ (chart a).target, (chart a).symm y = F.parametrization (index a) y

theorem exists_chart_inverse_parametrization [IsManifold (𝓡 4) ∞ X] (F : LocalFrameSystem X ι) (p : X) :
    ∃ (i : ι) (c : OpenPartialHomeomorph X RealFourSpace), c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X ∧
      p ∈ c.source ∧ c.target ⊆ F.domain i ∧ ∀ y ∈ c.target, c.symm y = F.parametrization i y := by
  obtain ⟨i, u, hu, rfl⟩ := F.exists_mem_domain_eq p
  obtain ⟨Φ, huΦ, hEq⟩ := F.isLocalDiffeomorphAt i u hu
  let e := Φ.toOpenPartialHomeomorph.restrOpen (F.domain i) (F.isOpen_domain i)
  have hes : e.source = Φ.source ∩ F.domain i := by
    simp [e, PartialDiffeomorph.toOpenPartialHomeomorph]
  have hcoe : ∀ y, e y = Φ y := fun _ => rfl
  have hcoe' : ∀ q, e.symm q = Φ.symm q := fun _ => rfl
  refine ⟨i, e.symm, ?_, ?_, ?_, ?_⟩
  · rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    constructor
    · exact Φ.contMDiffOn_invFun.mono (fun q hq => by
        simp [e, PartialDiffeomorph.toOpenPartialHomeomorph] at hq; exact hq.1)
    · rw [OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.symm_target]
      exact Φ.contMDiffOn_toFun.mono (fun q hq => by rw [hes] at hq; exact hq.1)
  · rw [OpenPartialHomeomorph.symm_source, hEq huΦ, ← hcoe]
    exact e.map_source (by rw [hes]; exact ⟨huΦ, hu⟩)
  · rw [OpenPartialHomeomorph.symm_target, hes]; exact inter_subset_right
  · intro y hy
    rw [OpenPartialHomeomorph.symm_target, hes] at hy
    rw [OpenPartialHomeomorph.symm_symm, hcoe, hEq hy.1]

theorem nonempty_localInverseAtlas [CompactSpace X] [IsManifold (𝓡 4) ∞ X] (F : LocalFrameSystem X ι) : Nonempty (LocalInverseAtlas F) := by
  choose i c hmem hp hsub heq using exists_chart_inverse_parametrization F
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p => (c p).source)
    (fun p => (c p).open_source) (fun p _ => mem_iUnion.2 ⟨p, hp p⟩)
  let q : Fin t.card → X := fun a => (t.equivFin.symm a : X)
  refine ⟨⟨t.card, fun a => i (q a), fun a => c (q a), fun a => hmem _, ?_, fun a => hsub _,
    fun a => heq _⟩⟩
  intro p
  obtain ⟨r, hr, hpr⟩ := mem_iUnion₂.1 (ht (mem_univ p))
  exact ⟨t.equivFin ⟨r, hr⟩, by simpa [q] using hpr⟩

theorem eventuallyEq_chart_comp_of_comp_eventuallyEq {c : OpenPartialHomeomorph X RealFourSpace} {π' π : RealFourSpace → X} (hc : ∀ y ∈ c.target, c.symm y = π' y)
    {φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} (hφ : ContinuousAt φ x) (hx : φ x ∈ c.target) (h : π' ∘ φ =ᶠ[𝓝 x] π) :
    φ =ᶠ[𝓝 x] (c ∘ π) := by
  filter_upwards [hφ.preimage_mem_nhds (c.open_target.mem_nhds hx), h] with y hy hy'
  simp only [Function.comp_apply] at hy' ⊢
  rw [← hy', ← hc _ hy, c.right_inv hy]

theorem isOrientedOrthogonalNormalizingIf_frameChangeDerivative {F : LocalFrameSystem X ι} {Ω : Set X} (hC : F.IsCompatible Ω) {c : OpenPartialHomeomorph X RealFourSpace}
    {j : ι} (hsub : c.target ⊆ F.domain j) (hc : ∀ y ∈ c.target, c.symm y = F.parametrization j y) (s : ℝ) (i : ι)
    {x : RealFourSpace} (hx : x ∈ F.domain i) (hxc : F.parametrization i x ∈ c.source) :
    IsOrientedOrthogonalNormalizingIf (frameChangeDerivative (F.frame i s) (F.frame j s) (c ∘ F.parametrization i) x) (F.parametrization i x ∈ Ω) := by
  have hy : c (F.parametrization i x) ∈ c.target := c.map_source hxc
  have hπ : F.parametrization i x = F.parametrization j (c (F.parametrization i x)) := by rw [← hc _ hy, c.left_inv hxc]
  obtain ⟨-, -, φ, hφx, hsm, hπφ, hlin⟩ := hC i j x hx _ (hsub hy) hπ
  have hy' : φ x ∈ c.target := by rw [hφx]; exact hy
  have h := eventuallyEq_chart_comp_of_comp_eventuallyEq hc (continuousAt_of_isSmoothNear hsm) hy' hπφ
  rw [← frameChangeDerivative_congr_of_eventuallyEq h]
  exact hlin s

theorem contDiffAt_chart_comp_parametrization [IsManifold (𝓡 4) ∞ X] (F : LocalFrameSystem X ι) {c : OpenPartialHomeomorph X RealFourSpace}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X) (i : ι) {x : RealFourSpace} (hx : x ∈ F.domain i)
    (hxc : F.parametrization i x ∈ c.source) : ContDiffAt ℝ ∞ (c ∘ F.parametrization i) x := by
  have h := (contMDiffAt_of_mem_maximalAtlas hc hxc).comp x (F.isLocalDiffeomorphAt i x hx).contMDiffAt
  exact contMDiffAt_iff_contDiffAt.1 h

theorem isLocalIsometry_chart_comp_parametrization [IsManifold (𝓡 4) ∞ X] {F : LocalFrameSystem X ι} {Ω : Set X} (hC : F.IsCompatible Ω) (D : LocalInverseAtlas F)
    (s : ℝ) (i : ι) (b : Fin D.numCharts) :
    (F.frame i s).IsLocalIsometry (F.domain i ∩ F.parametrization i ⁻¹' (D.chart b).source) (F.frame (D.index b) s) (D.chart b).target
      (D.chart b ∘ F.parametrization i) (fun x => frameChangeDerivative (F.frame i s) (F.frame (D.index b) s) (D.chart b ∘ F.parametrization i) x) where
  source_smoothOn := isSmoothOn_mono (frame_isSmoothOn_domain F s i) ((continuousOn_parametrization F i).isOpen_inter_preimage (F.isOpen_domain i) (D.chart b).open_source)
    inter_subset_left
  target_smoothOn := isSmoothOn_mono (frame_isSmoothOn_domain F s _) (D.chart b).open_target (D.chart_target_subset b)
  contDiffOn := fun x hx => (contDiffAt_chart_comp_parametrization F (D.chart_mem_maximalAtlas b) i hx.1 hx.2).contDiffWithinAt
  mapsTo := fun x hx => (D.chart b).map_source hx.2
  norm_frameChange_apply := fun x hx v => (isOrientedOrthogonalNormalizingIf_frameChangeDerivative hC (D.chart_target_subset b) (D.chart_symm_eq_parametrization b) s i hx.1 hx.2).1 v
  fderiv_comp_frame_eq := fun x hx => by
    have hy : (D.chart b ∘ F.parametrization i) x ∈ F.domain (D.index b) := D.chart_target_subset b ((D.chart b).map_source hx.2)
    simp only [frameChangeDerivative, Frame.coframe]
    rw [← ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.IsInvertible.self_comp_inverse (F.frame_isInvertible _ s _ hy),
      ContinuousLinearMap.id_comp]

theorem isLocalIsometry_congr_of_eqOn {e e' : Frame} {U U' V : Set RealFourSpace} {ψ ψ0 : RealFourSpace → RealFourSpace} {O O0 : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
    (h : e.IsLocalIsometry U e' U' ψ0 O0) (hV : IsOpen V) (hVU : V ⊆ U) (hψ : EqOn ψ ψ0 V)
    (hO : EqOn O O0 V) : e.IsLocalIsometry V e' U' ψ O where
  source_smoothOn := isSmoothOn_mono h.source_smoothOn hV hVU
  target_smoothOn := h.target_smoothOn
  contDiffOn := (h.contDiffOn.mono hVU).congr hψ
  mapsTo := fun x hx => by rw [hψ hx]; exact h.mapsTo (hVU hx)
  norm_frameChange_apply := fun x hx v => by rw [hO hx]; exact h.norm_frameChange_apply x (hVU hx) v
  fderiv_comp_frame_eq := fun x hx => by
    have hev : ψ =ᶠ[𝓝 x] ψ0 := eventuallyEq_of_mem (hV.mem_nhds hx) hψ
    rw [hev.fderiv_eq, hψ hx, hO hx]; exact h.fderiv_comp_frame_eq x (hVU hx)

def LocalInverseAtlas.toFiniteAtlas {F : LocalFrameSystem X ι} (D : LocalInverseAtlas F) : FiniteAtlas X := ⟨D.numCharts, D.chart, D.chart_mem_maximalAtlas, D.exists_mem_chart_source⟩

theorem eqOn_transition_chart_comp {F : LocalFrameSystem X ι} (D : LocalInverseAtlas F) (a b : Fin D.numCharts) :
    EqOn (D.toFiniteAtlas.transition a b) (D.chart b ∘ F.parametrization (D.index a)) (D.toFiniteAtlas.overlap a b) := by
  intro x hx
  simp only [FiniteAtlas.transition, Function.comp_apply, LocalInverseAtlas.toFiniteAtlas]
  rw [D.chart_symm_eq_parametrization a x hx.1]

theorem overlap_subset {F : LocalFrameSystem X ι} (D : LocalInverseAtlas F) (a b : Fin D.numCharts) :
    D.toFiniteAtlas.overlap a b ⊆ F.domain (D.index a) ∩ F.parametrization (D.index a) ⁻¹' (D.chart b).source := by
  intro x hx
  refine ⟨D.chart_target_subset a hx.1, ?_⟩
  have h2 := hx.2
  simp only [mem_preimage, LocalInverseAtlas.toFiniteAtlas] at h2 ⊢
  rwa [D.chart_symm_eq_parametrization a x hx.1] at h2

theorem isOpen_overlap {F : LocalFrameSystem X ι} (D : LocalInverseAtlas F) (a b : Fin D.numCharts) : IsOpen (D.toFiniteAtlas.overlap a b) :=
  (D.chart a).isOpen_inter_preimage_symm (D.chart b).open_source

theorem transition_eventuallyEq_chart_comp {F : LocalFrameSystem X ι} (D : LocalInverseAtlas F) (a b : Fin D.numCharts) {x : RealFourSpace} (hx : x ∈ D.toFiniteAtlas.overlap a b) :
    D.toFiniteAtlas.transition a b =ᶠ[𝓝 x] (D.chart b ∘ F.parametrization (D.index a)) :=
  eventuallyEq_of_mem ((isOpen_overlap D a b).mem_nhds hx) (eqOn_transition_chart_comp D a b)

def LocalInverseAtlas.frameMetric [IsManifold (𝓡 4) ∞ X] {F : LocalFrameSystem X ι} {Ω : Set X} (D : LocalInverseAtlas F) (hC : F.IsCompatible Ω)
    (s : ℝ) : OrthonormalFrameMetric D.toFiniteAtlas where
  frame a := F.frame (D.index a) s
  transitionRotation a b x := frameChangeDerivative (F.frame (D.index a) s) (F.frame (D.index b) s) (D.toFiniteAtlas.transition a b) x
  frame_isSmoothOn a := isSmoothOn_mono (frame_isSmoothOn_domain F s _) (D.chart a).open_target (D.chart_target_subset a)
  frame_isLocalIsometry a b := isLocalIsometry_congr_of_eqOn (isLocalIsometry_chart_comp_parametrization hC D s (D.index a) b) (isOpen_overlap D a b) (overlap_subset D a b) (eqOn_transition_chart_comp D a b)
    (fun _ hx => frameChangeDerivative_congr_of_eventuallyEq (transition_eventuallyEq_chart_comp D a b hx))

end ParametrizationAtlas

open ParametrizationAtlas in
theorem exists_frameMetricPath_of_system : ExistsFrameMetricPathOfSystem := by
  intro X _ _ _ _ _ ι F Ω hC
  obtain ⟨D⟩ := nonempty_localInverseAtlas F
  refine ⟨D.toFiniteAtlas, fun s => D.frameMetric hC s, ?_, ?_, ?_⟩
  · intro a
    exact (F.contDiffOn_frame (D.index a)).mono (prod_mono subset_rfl (D.chart_target_subset a))
  · intro s a b x hx
    have h := isOrientedOrthogonalNormalizingIf_frameChangeDerivative hC (D.chart_target_subset b) (D.chart_symm_eq_parametrization b) s (D.index a) (overlap_subset D a b hx).1 (overlap_subset D a b hx).2
    rw [← frameChangeDerivative_congr_of_eventuallyEq (transition_eventuallyEq_chart_comp D a b hx)] at h
    have hp : (D.toFiniteAtlas.chart a).symm x = F.parametrization (D.index a) x := D.chart_symm_eq_parametrization a x hx.1
    rw [hp]
    exact h
  · intro s i
    refine ⟨fun b x => frameChangeDerivative (F.frame i s) (F.frame (D.index b) s) (D.chart b ∘ F.parametrization i) x,
      ⟨continuousOn_parametrization F i, frame_isSmoothOn_domain F s i, fun b => isLocalIsometry_chart_comp_parametrization hC D s i b, ?_, ?_⟩⟩
    · intro b x hx
      exact (isOrientedOrthogonalNormalizingIf_frameChangeDerivative hC (D.chart_target_subset b) (D.chart_symm_eq_parametrization b) s i hx.1 hx.2).2.1
    · intro b x hx
      exact (isOrientedOrthogonalNormalizingIf_frameChangeDerivative hC (D.chart_target_subset b) (D.chart_symm_eq_parametrization b) s i hx.1 hx.2.1).2.2 hx.2.2

instance instFactExistsFrameMetricPathOfSystem : Fact ExistsFrameMetricPathOfSystem := ⟨exists_frameMetricPath_of_system⟩

end MonopoleEquations
