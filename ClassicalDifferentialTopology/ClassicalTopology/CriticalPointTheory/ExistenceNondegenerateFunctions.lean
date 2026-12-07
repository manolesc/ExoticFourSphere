import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.GenericHeightFunctionEmbedded
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace Topology Manifold ContDiff
open Set Filter MeasureTheory Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : M → F} {p x : M} {n : WithTop ℕ∞}

section

variable [I.Boundaryless]

lemma contDiffAt_comp_extChartAt_symm [IsManifold I n M] (he : ContMDiffAt I 𝓘(ℝ, F) n e x)
    (hp : x ∈ (extChartAt I p).source) :
    ContDiffAt ℝ n (e ∘ (extChartAt I p).symm) (extChartAt I p x) := by
  rw [extChartAt_source] at hp
  have := (contMDiffAt_iff_of_mem_source (I := I) (I' := 𝓘(ℝ, F)) (x := p) (y := e x) hp
    (mem_chart_source F (e x))).1 he |>.2
  rwa [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at this

lemma contDiffOn_comp_extChartAt_symm [IsManifold I n M] (he : ContMDiff I 𝓘(ℝ, F) n e) (p : M) :
    ContDiffOn ℝ n (e ∘ (extChartAt I p).symm) (extChartAt I p).target := by
  intro u hu
  have hx : (extChartAt I p).symm u ∈ (extChartAt I p).source := (extChartAt I p).map_target hu
  have := contDiffAt_comp_extChartAt_symm (he ((extChartAt I p).symm u)) hx
  rw [(extChartAt I p).right_inv hu] at this
  exact this.contDiffWithinAt

lemma mfderiv_eq_fderiv_comp_extChartAt_symm (he : MDifferentiableAt I 𝓘(ℝ, F) e x) :
    mfderiv I 𝓘(ℝ, F) e x = (fderiv ℝ (e ∘ (extChartAt I x).symm) (extChartAt I x x) :) := by
  rw [he.mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma comp_extChartAt_symm_eventuallyEq (hp : x ∈ (extChartAt I p).source) :
    e ∘ (extChartAt I p).symm =ᶠ[𝓝 (extChartAt I p x)]
      (e ∘ (extChartAt I x).symm) ∘ (extChartAt I x ∘ (extChartAt I p).symm) := by
  have h1 : ∀ᶠ y in 𝓝 (extChartAt I p x), y ∈ (extChartAt I p).target :=
    extChartAt_target_mem_nhds' ((extChartAt I p).map_source hp)
  have h2 : ∀ᶠ y in 𝓝 (extChartAt I p x), (extChartAt I p).symm y ∈ (extChartAt I x).source := by
    have hc : ContinuousAt (extChartAt I p).symm (extChartAt I p x) :=
      continuousAt_extChartAt_symm' hp
    apply hc.preimage_mem_nhds
    rw [extChartAt_symm_apply_extChartAt hp]
    exact extChartAt_source_mem_nhds' (mem_extChartAt_source x)
  filter_upwards [h1, h2] with y hy1 hy2
  simp only [Function.comp_apply, (extChartAt I x).left_inv hy2]

lemma fderiv_comp_extChartAt_symm_eq_comp_tangentCoordChange [IsManifold I 1 M]
    (he : ContMDiffAt I 𝓘(ℝ, F) 1 e x) (hp : x ∈ (extChartAt I p).source) :
    fderiv ℝ (e ∘ (extChartAt I p).symm) (extChartAt I p x) =
      (fderiv ℝ (e ∘ (extChartAt I x).symm) (extChartAt I x x)).comp (tangentCoordChange I p x x) := by
  rw [(comp_extChartAt_symm_eventuallyEq hp).fderiv_eq]
  have hτ := (contDiffAt_extChartAt_comp_symm (n := 1) hp (mem_extChartAt_source x)).differentiableAt
    one_ne_zero
  have hg : DifferentiableAt ℝ (e ∘ (extChartAt I x).symm)
      ((extChartAt I x ∘ (extChartAt I p).symm) (extChartAt I p x)) := by
    rw [Function.comp_apply, extChartAt_symm_apply_extChartAt hp]
    exact (contDiffAt_comp_extChartAt_symm he (mem_extChartAt_source x)).differentiableAt
      one_ne_zero
  rw [fderiv_comp _ hg hτ, fderiv_extChartAt_comp_symm]
  simp only [Function.comp_apply, extChartAt_symm_apply_extChartAt hp]

lemma injective_fderiv_comp_extChartAt_symm [IsManifold I 1 M]
    (he : ContMDiffAt I 𝓘(ℝ, F) 1 e x) (hinj : Injective (mfderiv I 𝓘(ℝ, F) e x))
    (hp : x ∈ (extChartAt I p).source) :
    Injective (fderiv ℝ (e ∘ (extChartAt I p).symm) (extChartAt I p x)) := by
  rw [mfderiv_eq_fderiv_comp_extChartAt_symm (he.mdifferentiableAt one_ne_zero)] at hinj
  rw [fderiv_comp_extChartAt_symm_eq_comp_tangentCoordChange he hp,
    ← coe_tangentCoordChangeEquiv hp (mem_extChartAt_source x), ContinuousLinearMap.coe_comp']
  exact hinj.comp (tangentCoordChangeEquiv hp (mem_extChartAt_source x)).injective

end

section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem ae_forall_isNondegenerate_inner_comp [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {e : E → F} {V : Set E} (hV : IsOpen V)
    (he : ContDiffOn ℝ 2 e V) (hinj : ∀ u ∈ V, Injective (fderiv ℝ e u)) :
    ∀ᵐ a ∂(volume : Measure F), ∀ u ∈ V, fderiv ℝ (fun x => ⟪a, e x⟫_ℝ) u = 0 →
      IsNondegenerate (fderiv ℝ (fderiv ℝ (fun x => ⟪a, e x⟫_ℝ)) u) := by
  have h := ae_forall_isNondegenerate_add_inner_comp (g := fun _ => (0 : ℝ)) hV contDiffOn_const
    he hinj
  simpa only [zero_add] using h

variable {e : M → F}

lemma contMDiff_inner_comp [CompleteSpace F] (he : ContMDiff I 𝓘(ℝ, F) n e) (a : F) :
    ContMDiff I 𝓘(ℝ, ℝ) n (fun x => ⟪a, e x⟫_ℝ) :=
  (toDualContinuousLinearEquiv a : F →L[ℝ] ℝ).contDiff.comp_contMDiff he

variable [I.Boundaryless]

theorem ae_hasNondegenerateCriticalPoints_inner_comp [FiniteDimensional ℝ E] [IsManifold I 2 M] [CompactSpace M]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (he : ContMDiff I 𝓘(ℝ, F) 2 e) (hinj : ∀ x, Injective (mfderiv I 𝓘(ℝ, F) e x)) :
    ∀ᵐ a ∂(volume : Measure F), HasNondegenerateCriticalPoints I (fun x => ⟪a, e x⟫_ℝ) := by
  have hloc : ∀ p : M, ∀ᵐ a ∂(volume : Measure F), ∀ u ∈ (extChartAt I p).target,
      fderiv ℝ (fun u => ⟪a, (e ∘ (extChartAt I p).symm) u⟫_ℝ) u = 0 →
        IsNondegenerate (fderiv ℝ (fderiv ℝ (fun u => ⟪a, (e ∘ (extChartAt I p).symm) u⟫_ℝ)) u) :=
    fun p => ae_forall_isNondegenerate_inner_comp (isOpen_extChartAt_target p)
      (contDiffOn_comp_extChartAt_symm he p) fun u hu => by
        rw [← (extChartAt I p).right_inv hu]
        exact injective_fderiv_comp_extChartAt_symm ((he _).of_le one_le_two) (hinj _)
          ((extChartAt I p).map_target hu)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun p : M => (extChartAt I p).source)
    fun p => extChartAt_source_mem_nhds p
  have hae : ∀ᵐ a ∂(volume : Measure F), ∀ p ∈ t, ∀ u ∈ (extChartAt I p).target,
      fderiv ℝ (fun u => ⟪a, (e ∘ (extChartAt I p).symm) u⟫_ℝ) u = 0 →
        IsNondegenerate (fderiv ℝ (fderiv ℝ (fun u => ⟪a, (e ∘ (extChartAt I p).symm) u⟫_ℝ)) u) :=
    (eventually_all_finset t).2 fun p _ => hloc p
  filter_upwards [hae] with a ha x hcrit
  have hx : x ∈ ⋃ p ∈ t, (extChartAt I p).source := by rw [ht]; trivial
  obtain ⟨p, hp, hpx⟩ := mem_iUnion₂.1 hx
  have hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun x => ⟪a, e x⟫_ℝ) x := (contMDiff_inner_comp he a) x
  have hcrit' : fderiv ℝ (writtenInChart I (fun x => ⟪a, e x⟫_ℝ) p) (extChartAt I p x) = 0 :=
    (isCriticalPoint_iff_fderiv_writtenInChart_eq_zero (hf.of_le one_le_two) hpx).1 hcrit
  rw [isNondegenerate_secondDeriv_iff_of_mem_source hf hcrit hpx]
  exact ha p hp (extChartAt I p x) ((extChartAt I p).map_source hpx) hcrit'

end

theorem exists_contMDiff_hasNondegenerateCriticalPoints [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ HasNondegenerateCriticalPoints I f := by
  obtain ⟨n, e, he, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have hae := ae_hasNondegenerateCriticalPoints_inner_comp (I := I) (he.of_le ENat.LEInfty.out) hinj
  obtain ⟨a, ha⟩ := hae.exists
  exact ⟨fun x => ⟪a, e x⟫_ℝ, contMDiff_inner_comp he a, ha⟩

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
