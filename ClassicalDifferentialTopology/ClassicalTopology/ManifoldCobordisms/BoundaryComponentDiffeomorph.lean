import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.Basic
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.FirstCoordinateEquiv
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.CollarOpenDiffeomorph
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.LocalDiffeomorphism
import Mathlib.Geometry.Manifold.LocalDiffeomorph
set_option backward.isDefEq.respectTransparency false

open scoped Manifold ContDiff Topology
open Set Function
open Fact.Manifold

noncomputable section

namespace Manifold.IsImmersionAt

universe u
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} {E'' : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E'' G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N] {f : M → N} {x : M}

theorem mfderiv_injective (h : IsImmersionAt I J n f x) (hn : n ≠ 0)
    (hf : MDifferentiableAt I J f x) : Injective (mfderiv I J f x) := by
  set φ := h.domChart with hφ_def
  set ψ := h.codChart with hψ_def
  have hφ : φ.MDifferentiable I I :=
    ⟨(contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mdifferentiableOn hn,
      (contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mdifferentiableOn hn⟩
  have hψ : ψ.MDifferentiable J J :=
    ⟨(contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).mdifferentiableOn hn,
      (contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).mdifferentiableOn hn⟩
  have hxφ : x ∈ φ.source := h.mem_domChart_source
  have hfxψ : f x ∈ ψ.source := h.mem_codChart_source
  let ℓ : E →L[𝕜] E'' :=
    (h.equiv : (E × h.complement) →L[𝕜] E'').comp (ContinuousLinearMap.inl 𝕜 E h.complement)
  have hℓ : Injective ℓ := h.equiv.injective.comp (Prod.mk_left_injective 0)
  have heq : (fun y => J (ψ (f y))) =ᶠ[𝓝 x] fun y => ℓ (I (φ y)) := by
    filter_upwards [φ.open_source.mem_nhds hxφ] with y hy
    have hy' : y ∈ (φ.extend I).source := by rwa [φ.extend_source]
    have key := h.writtenInCharts ((φ.extend I).map_source hy')
    rw [← hφ_def, ← hψ_def] at key
    simp only [comp_apply] at key
    rw [(φ.extend I).left_inv hy'] at key
    exact key
  have h1 : HasMFDerivAt I 𝓘(𝕜, E'') (fun y => J (ψ (f y))) x
      ((ContinuousLinearMap.id 𝕜 (TangentSpace J (ψ (f x)))).comp
        ((mfderiv J J ψ (f x)).comp (mfderiv I J f x))) :=
    HasMFDerivAt.comp x J.hasMFDerivAt
      (HasMFDerivAt.comp x (hψ.mdifferentiableAt hfxψ).hasMFDerivAt hf.hasMFDerivAt)
  have h2 : HasMFDerivAt I 𝓘(𝕜, E'') (fun y => ℓ (I (φ y))) x
      (ℓ.comp ((ContinuousLinearMap.id 𝕜 (TangentSpace I (φ x))).comp (mfderiv I I φ x))) :=
    HasMFDerivAt.comp x ℓ.hasFDerivAt.hasMFDerivAt
      (HasMFDerivAt.comp x I.hasMFDerivAt (hφ.mdifferentiableAt hxφ).hasMFDerivAt)
  have h12 : mfderiv I 𝓘(𝕜, E'') (fun y => J (ψ (f y))) x =
      mfderiv I 𝓘(𝕜, E'') (fun y => ℓ (I (φ y))) x := heq.mfderiv_eq
  rw [h1.mfderiv, h2.mfderiv] at h12
  have hinj : Injective (ℓ.comp ((ContinuousLinearMap.id 𝕜 (TangentSpace I (φ x))).comp
      (mfderiv I I φ x))) := by
    change Injective (ℓ ∘ (_root_.id ∘ mfderiv I I φ x))
    exact hℓ.comp (injective_id.comp (hφ.mfderiv_injective hxφ))
  rw [← h12] at hinj
  change Injective (_root_.id ∘ (mfderiv J J ψ (f x) ∘ mfderiv I J f x)) at hinj
  exact hinj.of_comp.of_comp

end Manifold.IsImmersionAt

namespace ClassicalDifferentialTopology.ClassicalTopology

section

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] {m : WithTop ℕ∞}

omit [CompleteSpace E] in
lemma extChartAt_self_eq_chartAt (x : M) : extChartAt 𝓘(ℝ, E) x = (chartAt E x).toPartialEquiv := by
  rw [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl]

theorem isLocalDiffeomorphAt_of_mfderiv_bijective [IsManifold 𝓘(ℝ, E) m M]
    [IsManifold 𝓘(ℝ, E') m N] {f : M → N} {s : Set M} {x : M} (hs : IsOpen s) (hx : x ∈ s)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') m f s) (hm : 1 ≤ m)
    (hf' : Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E') m f x := by
  have hm0 : m ≠ 0 := by
    rintro rfl; exact absurd hm (by norm_num)
  set e := chartAt E x with he_def
  set e' := chartAt E' (f x) with he'_def
  set U : Set E := e.target ∩ e.symm ⁻¹' (s ∩ f ⁻¹' e'.source) with hU_def
  have hsf : IsOpen (s ∩ f ⁻¹' e'.source) := hf.continuousOn.isOpen_inter_preimage hs e'.open_source
  have hU : IsOpen U := e.continuousOn_symm.isOpen_inter_preimage e.open_target hsf
  have hxe : x ∈ e.source := mem_chart_source E x
  have hfxe' : f x ∈ e'.source := mem_chart_source E' (f x)
  have hxU : e x ∈ U := by
    refine ⟨e.map_source hxe, ?_⟩
    rw [mem_preimage, e.left_inv hxe]
    exact ⟨hx, hfxe'⟩
  set g : E → E' := e' ∘ f ∘ e.symm with hg_def
  have hg : ContDiffOn ℝ m g U := by
    have key := (contMDiffOn_iff.1 hf).2 x (f x)
    rw [extChartAt_self_eq_chartAt, extChartAt_self_eq_chartAt] at key
    exact key
  have hfx : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x :=
    (hf.contMDiffAt (hs.mem_nhds hx)).mdifferentiableAt hm0
  have hderiv : HasFDerivAt g (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x) (e x) := by
    have hd : DifferentiableAt ℝ g (e x) :=
      (hg.differentiableOn hm0).differentiableAt (hU.mem_nhds hxU)
    have hmf := hfx.mfderiv
    rw [writtenInExtChartAt, extChartAt_self_eq_chartAt, extChartAt_self_eq_chartAt, ModelWithCorners.range_eq_univ,
      fderivWithin_univ] at hmf
    rw [hmf]
    exact hd.hasFDerivAt
  set L : E ≃L[ℝ] E' := ContinuousLinearEquiv.ofBijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x)
    (LinearMap.ker_eq_bot.2 hf'.1) (LinearMap.range_eq_top.2 hf'.2) with hL_def
  have hL : HasFDerivAt g (L : E →L[ℝ] E') (e x) := by
    rw [hL_def, ContinuousLinearEquiv.coe_ofBijective]; exact hderiv
  obtain ⟨ψ, hψg, hxψ, hψU, -, hψsymm, -⟩ :=
    CriticalPointTheory.exists_openPartialHomeomorph_contDiffOn_symm_fderiv_equiv hU hxU hg hm L hL
  set Ψ : OpenPartialHomeomorph M N := e.trans (ψ.trans e'.symm) with hΨ_def
  have hΨsource : ∀ {y}, y ∈ Ψ.source ↔ y ∈ e.source ∧ e y ∈ ψ.source ∧ ψ (e y) ∈ e'.target := by
    intro y
    simp only [hΨ_def, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage]
  have hΨtarget : ∀ {z}, z ∈ Ψ.target ↔ z ∈ e'.source ∧ e' z ∈ ψ.target ∧ ψ.symm (e' z) ∈ e.target := by
    intro z
    simp only [hΨ_def, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.symm_symm, mem_inter_iff, mem_preimage, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.coe_trans, comp_apply]
    tauto
  have hmemU : ∀ {y}, y ∈ Ψ.source → y ∈ s ∧ f y ∈ e'.source := by
    intro y hy
    have h1 := (hψU (hΨsource.1 hy).2.1).2
    rwa [mem_preimage, e.left_inv (hΨsource.1 hy).1] at h1
  have hEq : EqOn f Ψ Ψ.source := by
    intro y hy
    obtain ⟨hy1, hy2, hy3⟩ := hΨsource.1 hy
    change f y = e'.symm (ψ (e y))
    rw [hψg, hg_def, comp_apply, comp_apply, e.left_inv hy1, e'.left_inv (hmemU hy).2]
  have hto : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') m Ψ Ψ.source :=
    (hf.mono fun y hy => (hmemU hy).1).congr fun y hy => (hEq hy).symm
  have h3 : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) m (fun z => e.symm (ψ.symm (e' z))) Ψ.target := by
    refine ContMDiffOn.comp (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := x)) ?_
      (fun z hz => (hΨtarget.1 hz).2.2)
    exact ContMDiffOn.comp hψsymm.contMDiffOn
      ((contMDiffOn_chart (I := 𝓘(ℝ, E')) (x := f x)).mono (fun z hz => (hΨtarget.1 hz).1))
      (fun z hz => (hΨtarget.1 hz).2.1)
  have hinv : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) m Ψ.symm Ψ.target := h3.congr fun z _ => rfl
  have hxΨ : x ∈ Ψ.source := by
    refine hΨsource.2 ⟨hxe, hxψ, ?_⟩
    rw [hψg, hg_def, comp_apply, comp_apply, e.left_inv hxe]
    exact e'.map_source hfxe'
  exact ⟨{ toPartialEquiv := Ψ.toPartialEquiv
           open_source := Ψ.open_source
           open_target := Ψ.open_target
           contMDiffOn_toFun := hto
           contMDiffOn_invFun := hinv }, hxΨ, hEq⟩

theorem isLocalDiffeomorphAt_of_mfderiv_injective [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ, E) m M] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) m N] {f : M → N} {s : Set M} {x : M} (hs : IsOpen s) (hx : x ∈ s)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) m f s) (hm : 1 ≤ m)
    (hf' : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) m f x := by
  refine isLocalDiffeomorphAt_of_mfderiv_bijective hs hx hf hm ⟨hf', ?_⟩
  let A : E →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x).toLinearMap
  exact (LinearMap.injective_iff_surjective (f := A)).1 hf'

end

section

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {m : WithTop ℕ∞} {f : M → N}

def _root_.IsLocalDiffeomorph.toImage (hf : IsLocalDiffeomorph I J m f) : M → hf.image :=
  fun x => ⟨f x, mem_range_self x⟩

@[simp] lemma _root_.IsLocalDiffeomorph.toImage_coe (hf : IsLocalDiffeomorph I J m f) (x : M) :
    (hf.toImage x : N) = f x := rfl

theorem _root_.IsLocalDiffeomorph.isLocalDiffeomorph_toImage (hf : IsLocalDiffeomorph I J m f) :
    IsLocalDiffeomorph I J m hf.toImage := by
  intro x
  obtain ⟨Φ, hxΦ, heq⟩ := hf x
  refine ⟨{ toFun := hf.toImage
            invFun := fun u => Φ.toPartialEquiv.symm u.1
            source := Φ.source
            target := Subtype.val ⁻¹' Φ.target
            map_source' := fun y hy => by
              change f y ∈ Φ.target
              rw [heq hy]; exact Φ.map_source hy
            map_target' := fun u hu => Φ.map_target hu
            left_inv' := fun y hy => by
              change Φ.toPartialEquiv.symm (f y) = y
              rw [heq hy]; exact Φ.left_inv hy
            right_inv' := fun u hu => Subtype.ext (by
              change f (Φ.toPartialEquiv.symm u.1) = u.1
              rw [heq (Φ.map_target hu)]; exact Φ.right_inv hu)
            open_source := Φ.open_source
            open_target := Φ.open_target.preimage continuous_subtype_val
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, hxΦ, fun y _ => rfl⟩
  · exact ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar.ContMDiffOn.codRestrict_opens (fun y => mem_range_self y)
      (Φ.contMDiffOn_toFun.congr heq)
  · exact Φ.contMDiffOn_invFun.comp contMDiff_subtype_val.contMDiffOn fun u hu => hu

lemma _root_.IsLocalDiffeomorph.bijective_toImage (hf : IsLocalDiffeomorph I J m f)
    (hinj : Injective f) : Bijective hf.toImage :=
  ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩

def _root_.IsLocalDiffeomorph.diffeomorphImage (hf : IsLocalDiffeomorph I J m f)
    (hinj : Injective f) : Diffeomorph I J M hf.image m :=
  hf.isLocalDiffeomorph_toImage.diffeomorphOfBijective (hf.bijective_toImage hinj)

@[simp] lemma _root_.IsLocalDiffeomorph.diffeomorphImage_coe (hf : IsLocalDiffeomorph I J m f)
    (hinj : Injective f) (x : M) : (hf.diffeomorphImage hinj x : N) = f x := rfl

end

namespace ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

universe u
variable {n : ℕ} (C : ManifoldTriad.{u} n)

def incomingInclusionBoundary (v : C.bottom) : ManifoldBoundary n C.total := ⟨C.incomingInclusion v, C.range_incomingInclusion_subset_boundary ⟨v, rfl⟩⟩

@[simp] lemma incomingInclusionBoundary_coe (v : C.bottom) : (C.incomingInclusionBoundary v : C.total) = C.incomingInclusion v := rfl

lemma val_comp_incomingInclusionBoundary : Subtype.val ∘ C.incomingInclusionBoundary = C.incomingInclusion := rfl

lemma injective_incomingInclusionBoundary : Injective C.incomingInclusionBoundary :=
  fun _ _ h => C.injective_incomingInclusion (congrArg Subtype.val h)

theorem contMDiff_incomingInclusionBoundary : ContMDiff (𝓡 n) (𝓡 n) ∞ C.incomingInclusionBoundary :=
  ContMDiff.codRestrict_boundary _ C.contMDiff_incomingInclusion

theorem mfderiv_incomingInclusionBoundary_injective (v : C.bottom) : Injective (mfderiv (𝓡 n) (𝓡 n) C.incomingInclusionBoundary v) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 : Injective (mfderiv (𝓡 n) (𝓡∂ (n + 1)) C.incomingInclusion v) :=
    (C.isSmoothEmbedding_incomingInclusion.isImmersion.isImmersionAt v).mfderiv_injective hne
      (C.contMDiff_incomingInclusion.mdifferentiableAt hne)
  rw [← C.val_comp_incomingInclusionBoundary, mfderiv_comp v ((contMDiff_manifoldBoundary_val (W := C.total)).mdifferentiableAt hne)
    (C.contMDiff_incomingInclusionBoundary.mdifferentiableAt hne)] at h1
  change Injective (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : ManifoldBoundary n C.total → C.total) (C.incomingInclusionBoundary v) ∘
    mfderiv (𝓡 n) (𝓡 n) C.incomingInclusionBoundary v) at h1
  exact h1.of_comp

theorem isLocalDiffeomorph_incomingInclusionBoundary : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ C.incomingInclusionBoundary := fun v =>
  isLocalDiffeomorphAt_of_mfderiv_injective (m := ∞) isOpen_univ (mem_univ v)
    C.contMDiff_incomingInclusionBoundary.contMDiffOn (mod_cast le_top) (C.mfderiv_incomingInclusionBoundary_injective v)

def incomingBoundaryOpens : TopologicalSpace.Opens (ManifoldBoundary n C.total) := C.isLocalDiffeomorph_incomingInclusionBoundary.image

lemma coe_incomingBoundaryOpens : (C.incomingBoundaryOpens : Set (ManifoldBoundary n C.total)) = range C.incomingInclusionBoundary := rfl

lemma mem_incomingBoundaryOpens_iff (x : ManifoldBoundary n C.total) : x ∈ C.incomingBoundaryOpens ↔ (x : C.total) ∈ range C.incomingInclusion := by
  change x ∈ range C.incomingInclusionBoundary ↔ _
  exact ⟨fun ⟨v, hv⟩ => ⟨v, hv ▸ rfl⟩, fun ⟨v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩

def incomingDiffeomorph : C.bottom ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ C.incomingBoundaryOpens :=
  C.isLocalDiffeomorph_incomingInclusionBoundary.diffeomorphImage C.injective_incomingInclusionBoundary

@[simp] lemma incomingDiffeomorph_coe (v : C.bottom) : ((C.incomingDiffeomorph v : ManifoldBoundary n C.total) : C.total) = C.incomingInclusion v := rfl

def outgoingInclusionBoundary : C.outgoing → ManifoldBoundary n C.total := C.symm.incomingInclusionBoundary

@[simp] lemma outgoingInclusionBoundary_coe (v : C.outgoing) : (C.outgoingInclusionBoundary v : C.total) = C.outgoingInclusion v := rfl

def outgoingBoundaryOpens : TopologicalSpace.Opens (ManifoldBoundary n C.total) := C.symm.incomingBoundaryOpens

def outgoingDiffeomorph : C.outgoing ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ C.outgoingBoundaryOpens := C.symm.incomingDiffeomorph

@[simp] lemma outgoingDiffeomorph_coe (v : C.outgoing) : ((C.outgoingDiffeomorph v : ManifoldBoundary n C.total) : C.total) = C.outgoingInclusion v := rfl

end ManifoldTriad

end ClassicalDifferentialTopology.ClassicalTopology

end
