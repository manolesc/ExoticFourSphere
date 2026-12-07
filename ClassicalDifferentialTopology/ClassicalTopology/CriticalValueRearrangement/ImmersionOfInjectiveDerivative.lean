import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped Manifold Topology ContDiff
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {n : WithTop ℕ∞}

theorem extend_modelWithCornersSelf {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M E') :
    e.extend 𝓘(𝕜, E') = e.toPartialEquiv := by
  rw [OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl]

theorem mem_contDiffGroupoid_of_contDiffOn {Θ : OpenPartialHomeomorph E' E'}
    (h₁ : ContDiffOn 𝕜 n Θ Θ.source) (h₂ : ContDiffOn 𝕜 n Θ.symm Θ.target) :
    Θ ∈ contDiffGroupoid n 𝓘(𝕜, E') := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    CompTriple.comp_eq, preimage_id_eq, id_eq, range_id, inter_univ]
  exact ⟨h₁, h₂⟩

variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (G : StructureGroupoid H)

theorem trans_mem_maximalAtlas_of_mem_groupoid {e : OpenPartialHomeomorph M H}
    (he : e ∈ G.maximalAtlas M) {φ : OpenPartialHomeomorph H H} (hφ : φ ∈ G) :
    e ≫ₕ φ ∈ G.maximalAtlas M := by
  rw [mem_maximalAtlas_iff]
  intro e' he'
  obtain ⟨h₁, h₂⟩ := mem_maximalAtlas_iff.mp he e' he'
  refine ⟨?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact G.trans (G.symm hφ) h₁
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact G.trans h₂ hφ

end

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']

theorem exists_prodEquiv_of_injective (L : E →L[𝕜] E') (hL : Injective L) :
    ∃ Φ : (E × (Fin (Module.finrank 𝕜 E' - Module.finrank 𝕜 E) → 𝕜)) ≃L[𝕜] E',
      ∀ e, Φ (e, 0) = L e := by
  obtain ⟨C, hC⟩ := (LinearMap.range (L : E →ₗ[𝕜] E')).exists_isCompl
  have hrank : Module.finrank 𝕜 C =
      Module.finrank 𝕜 (Fin (Module.finrank 𝕜 E' - Module.finrank 𝕜 E) → 𝕜) := by
    rw [Module.finrank_fin_fun, ← Submodule.finrank_add_eq_of_isCompl hC,
      LinearMap.finrank_range_of_inj hL]
    simp
  let eC : C ≃ₗ[𝕜] (Fin (Module.finrank 𝕜 E' - Module.finrank 𝕜 E) → 𝕜) :=
    LinearEquiv.ofFinrankEq _ _ hrank
  let Ψ : (E × C) ≃ₗ[𝕜] E' :=
    ((LinearEquiv.ofInjective (L : E →ₗ[𝕜] E') hL).prodCongr (LinearEquiv.refl 𝕜 C)).trans
      (Submodule.prodEquivOfIsCompl _ C hC)
  refine ⟨(((LinearEquiv.refl 𝕜 E).prodCongr eC.symm).trans Ψ).toContinuousLinearEquiv,
    fun e ↦ ?_⟩
  simp [Ψ]

end

section

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {n : WithTop ℕ∞}

theorem exists_localNormalForm_of_contDiffOn {g : E → E'} {U : Set E} (hU : IsOpen U) {u₀ : E}
    (hu₀ : u₀ ∈ U) (hg : ContDiffOn 𝕜 n g U) (hn : 1 ≤ n) (Φ : (E × F) ≃L[𝕜] E')
    (hΦ : ∀ e, Φ (e, 0) = fderiv 𝕜 g u₀ e) :
    ∃ Θ : OpenPartialHomeomorph E' E', Θ ∈ contDiffGroupoid n 𝓘(𝕜, E') ∧ g u₀ ∈ Θ.source ∧
      ∃ V : Set E, IsOpen V ∧ u₀ ∈ V ∧ V ⊆ U ∧ ∀ e ∈ V, g e ∈ Θ.source ∧ Θ (g e) = Φ (e, 0) := by
  have hn0 : n ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hn
  have hUo : IsOpen (U ×ˢ (univ : Set F)) := hU.prod isOpen_univ
  set G : E × F → E' := fun p ↦ g p.1 + Φ (0, p.2)
  have hGU : ContDiffOn 𝕜 n G (U ×ˢ univ) := by
    apply ContDiffOn.add
    · exact hg.comp contDiff_fst.contDiffOn fun p hp ↦ (mem_prod.1 hp).1
    · exact (Φ.contDiff.comp (contDiff_const.prodMk contDiff_snd)).contDiffOn
  have hG0 : ContDiffAt 𝕜 n G (u₀, 0) := hGU.contDiffAt (hUo.mem_nhds ⟨hu₀, mem_univ _⟩)
  have hg0 : HasFDerivAt g (fderiv 𝕜 g u₀) u₀ :=
    ((hg.contDiffAt (hU.mem_nhds hu₀)).differentiableAt hn0).hasFDerivAt
  have hGd : HasFDerivAt G (Φ : E × F →L[𝕜] E') (u₀, 0) := by
    have h1 : HasFDerivAt (fun p : E × F ↦ g p.1)
        ((fderiv 𝕜 g u₀).comp (ContinuousLinearMap.fst 𝕜 E F)) (u₀, 0) :=
      HasFDerivAt.comp _ hg0 hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : E × F ↦ Φ (0, p.2))
        ((Φ : E × F →L[𝕜] E').comp ((ContinuousLinearMap.inr 𝕜 E F).comp
          (ContinuousLinearMap.snd 𝕜 E F))) (u₀, 0) :=
      (Φ : E × F →L[𝕜] E').hasFDerivAt.comp _
        (((ContinuousLinearMap.inr 𝕜 E F).comp (ContinuousLinearMap.snd 𝕜 E F)).hasFDerivAt)
    have hsplit : ∀ p : E × F, Φ p = fderiv 𝕜 g u₀ p.1 + Φ (0, p.2) := fun p ↦ by
      rw [← hΦ, ← map_add]
      simp
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simpa using (hsplit p).symm
  let Ξ := hG0.toOpenPartialHomeomorph G hGd hn0
  set S : Set (E × F) := (U ×ˢ univ) ∩
    fderiv 𝕜 G ⁻¹' (range ((↑) : ((E × F) ≃L[𝕜] E') → (E × F) →L[𝕜] E'))
  have hSo : IsOpen S :=
    (hGU.continuousOn_fderiv_of_isOpen hUo hn).isOpen_inter_preimage hUo
      ContinuousLinearEquiv.isOpen
  have h0S : (u₀, (0 : F)) ∈ S := ⟨⟨hu₀, mem_univ _⟩, ⟨Φ, hGd.fderiv.symm⟩⟩
  let Ξ' := Ξ.restrOpen S hSo
  have hΞ'src : (u₀, (0 : F)) ∈ Ξ'.source :=
    ⟨hG0.mem_toOpenPartialHomeomorph_source hGd hn0, h0S⟩
  have hΞ'S : Ξ'.source ⊆ S := inter_subset_right
  have hc1 : ContDiffOn 𝕜 n Ξ' Ξ'.source := hGU.mono fun p hp ↦ (hΞ'S hp).1
  have hc2 : ContDiffOn 𝕜 n Ξ'.symm Ξ'.target := by
    intro a ha
    have hp : Ξ'.symm a ∈ Ξ'.source := Ξ'.map_target ha
    obtain ⟨e, he⟩ := (hΞ'S hp).2
    have hGp : ContDiffAt 𝕜 n G (Ξ'.symm a) :=
      hGU.contDiffAt (Filter.mem_of_superset (hSo.mem_nhds (hΞ'S hp)) inter_subset_left)
    have hGp' : HasFDerivAt Ξ' (e : (E × F) →L[𝕜] E') (Ξ'.symm a) := by
      rw [he]; exact (hGp.differentiableAt hn0).hasFDerivAt
    exact (Ξ'.contDiffAt_symm ha hGp' hGp).contDiffWithinAt
  let Θ := Ξ'.symm.transHomeomorph Φ.toHomeomorph
  have hGe : ∀ e, G (e, 0) = g e := fun e ↦ by simp [G]
  have hΞ'coe : (Ξ' : E × F → E') = G := rfl
  refine ⟨Θ, ?_, ?_, {e | (e, (0 : F)) ∈ Ξ'.source}, ?_, hΞ'src, fun e he ↦ (hΞ'S he).1.1,
    fun e he ↦ ⟨?_, ?_⟩⟩
  · apply mem_contDiffGroupoid_of_contDiffOn
    · simpa [Θ] using Φ.contDiff.comp_contDiffOn hc2
    · simpa [Θ] using hc1.comp (Φ.symm.contDiff.contDiffOn (s := Φ.symm ⁻¹' Ξ'.source))
        (fun _ h ↦ h)
  · simpa [Θ, hΞ'coe, hGe] using Ξ'.map_source hΞ'src
  · exact Ξ'.open_source.preimage (continuous_id.prodMk continuous_const)
  · simpa [Θ, hΞ'coe, hGe] using Ξ'.map_source he
  · have := Ξ'.left_inv he
    rw [hΞ'coe, hGe] at this
    rw [OpenPartialHomeomorph.transHomeomorph_apply, comp_apply, this]
    simp

end

section

universe u
variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {E'' : Type u} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E'' N]
  {n : WithTop ℕ∞} {f : M → N} {x : M}

theorem isImmersionAtOfComplement_of_prodEquiv [IsManifold 𝓘(𝕜, E) n M]
    [IsManifold 𝓘(𝕜, E'') n N] (hn : 1 ≤ n)
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E'') n f y)
    (Φ : (E × F) ≃L[𝕜] E'') (hΦ : ∀ v, Φ (v, 0) = mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') f x v) :
    Manifold.IsImmersionAtOfComplement F 𝓘(𝕜, E) 𝓘(𝕜, E'') n f x := by
  have hn0 : n ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hn
  have hfx : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E'') n f x := hf.self_of_nhds
  obtain ⟨O, hOsub, hOo, hxO⟩ : ∃ O ⊆ {y | ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E'') n f y} ∩
      (chartAt E x).source ∩ f ⁻¹' (chartAt E'' (f x)).source, IsOpen O ∧ x ∈ O :=
    mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem hf (chart_source_mem_nhds E x))
      (hfx.continuousAt.preimage_mem_nhds (chart_source_mem_nhds E'' (f x))))
  have hfO : ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, E'') n f O := fun y hy ↦ (hOsub hy).1.1.contMDiffWithinAt
  let g : E → E'' := (chartAt E'' (f x)) ∘ f ∘ (chartAt E x).symm
  let U : Set E := (chartAt E x).target ∩ (chartAt E x).symm ⁻¹' O
  have hUo : IsOpen U := (chartAt E x).isOpen_inter_preimage_symm hOo
  have hxU : chartAt E x x ∈ U := ⟨mem_chart_target _ _, by simp [hxO]⟩
  have hgU : ContDiffOn 𝕜 n g U := by
    have := (contMDiffOn_iff.1 hfO).2 x (f x)
    simp only [extChartAt, mfld_simps] at this
    exact this.mono fun u hu ↦ ⟨hu.1, hu.2, (hOsub hu.2).2⟩
  have hmf : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') f x = fderiv 𝕜 g (chartAt E x x) := by
    rw [(hfx.mdifferentiableAt hn0).mfderiv]
    simp only [writtenInExtChartAt, extChartAt, mfld_simps, fderivWithin_univ]
    rfl
  obtain ⟨Θ, hΘ, hΘ₀, V, hVo, hxV, -, hV⟩ :=
    exists_localNormalForm_of_contDiffOn hUo hxU hgU hn Φ fun v ↦ by
      rw [hΦ]; exact congrFun (congrArg DFunLike.coe hmf) v
  have hWo : IsOpen ((chartAt E x).source ∩ chartAt E x ⁻¹' V) :=
    (chartAt E x).isOpen_inter_preimage hVo
  have hgx : g (chartAt E x x) = chartAt E'' (f x) (f x) := by simp [g]
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hfx.continuousAt Φ
    ((chartAt E x).restr ((chartAt E x).source ∩ chartAt E x ⁻¹' V)) (chartAt E'' (f x) ≫ₕ Θ)
    ?_ ?_ ?_ ?_ ?_
  · rw [(chartAt E x).restr_source' _ hWo]
    exact ⟨mem_chart_source _ _, mem_chart_source _ _, hxV⟩
  · simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    exact ⟨mem_chart_source _ _, hgx ▸ hΘ₀⟩
  · exact restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) hWo
  · exact trans_mem_maximalAtlas_of_mem_groupoid _ (IsManifold.chart_mem_maximalAtlas (f x)) hΘ
  · intro u hu
    rw [extend_modelWithCornersSelf] at hu
    change u ∈ ((chartAt E x).restr _).target at hu
    rw [OpenPartialHomeomorph.restr_target, hWo.interior_eq] at hu
    obtain ⟨hu₁, hu₂, hu₃⟩ := hu
    have huV : u ∈ V := by rwa [mem_preimage, (chartAt E x).right_inv hu₁] at hu₃
    obtain ⟨-, hΘu⟩ := hV u huV
    simpa [extend_modelWithCornersSelf, g] using hΘu

end

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

universe u
variable {𝕜 : Type*} [RCLike 𝕜] {n : WithTop ℕ∞}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {E'' : Type u} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [FiniteDimensional 𝕜 E'']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(𝕜, E) n M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E'' N] [IsManifold 𝓘(𝕜, E'') n N]
  {f : M → N} {x : M}

open Manifold Module Topology

theorem isImmersionAtOfComplement_of_injective_mfderiv (hn : 1 ≤ n)
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E'') n f y)
    (hinj : Injective (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') f x)) :
    IsImmersionAtOfComplement (Fin (finrank 𝕜 E'' - finrank 𝕜 E) → 𝕜) 𝓘(𝕜, E) 𝓘(𝕜, E'')
      n f x := by
  haveI := FiniteDimensional.complete 𝕜 E
  obtain ⟨Φ, hΦ⟩ :=
    exists_prodEquiv_of_injective (E := E) (E' := E'') (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') f x) hinj
  exact isImmersionAtOfComplement_of_prodEquiv hn hf Φ hΦ

theorem isImmersionOfComplement_of_injective_mfderiv (hn : 1 ≤ n)
    (hf : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E'') n f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') f x)) :
    IsImmersionOfComplement (Fin (finrank 𝕜 E'' - finrank 𝕜 E) → 𝕜) 𝓘(𝕜, E) 𝓘(𝕜, E'') n f :=
  fun x ↦ isImmersionAtOfComplement_of_injective_mfderiv hn
    (Filter.Eventually.of_forall fun y ↦ hf y) (hinj x)

theorem isImmersion_of_injective_mfderiv (hn : 1 ≤ n) (hf : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E'') n f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') f x)) :
    IsImmersion 𝓘(𝕜, E) 𝓘(𝕜, E'') n f :=
  (isImmersionOfComplement_of_injective_mfderiv hn hf hinj).isImmersion

theorem isSmoothEmbedding_of_injective_mfderiv (hn : 1 ≤ n)
    (hf : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E'') n f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') f x)) (hemb : IsEmbedding f) :
    IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, E'') n f :=
  ⟨isImmersion_of_injective_mfderiv hn hf hinj, hemb⟩

theorem isSmoothEmbedding_of_injective_mfderiv_of_compactSpace [CompactSpace M] [T2Space N]
    (hn : 1 ≤ n) (hf : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E'') n f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') f x)) (hfi : Injective f) :
    IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, E'') n f :=
  isSmoothEmbedding_of_injective_mfderiv hn hf hinj
    (hf.continuous.isClosedEmbedding hfi).isEmbedding

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology
