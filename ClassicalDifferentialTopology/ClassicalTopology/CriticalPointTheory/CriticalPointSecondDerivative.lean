import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.Bilinear
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff
open Set Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def writtenInChart (f : M → ℝ) (q : M) : E → ℝ := f ∘ (extChartAt I q).symm

def IsCriticalPoint (f : M → ℝ) (p : M) : Prop := mfderiv I 𝓘(ℝ, ℝ) f p = 0

def secondDerivInChart (f : M → ℝ) (q p : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (writtenInChart I f q)) (extChartAt I q p)

def secondDeriv (f : M → ℝ) (p : M) : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  (secondDerivInChart I f p p :)

lemma secondDeriv_def (f : M → ℝ) (p : M) : secondDeriv I f p = (secondDerivInChart I f p p :) := rfl

section

variable {I} [I.Boundaryless] {f : M → ℝ} {p q q' : M} {n : WithTop ℕ∞}

omit [I.Boundaryless] in
lemma extChartAt_symm_apply_extChartAt (h : p ∈ (extChartAt I q).source) :
    (extChartAt I q).symm (extChartAt I q p) = p := (extChartAt I q).left_inv h

lemma writtenInChart_eventuallyEq_comp (hq : p ∈ (extChartAt I q).source)
    (hq' : p ∈ (extChartAt I q').source) :
    writtenInChart I f q =ᶠ[𝓝 (extChartAt I q p)]
      writtenInChart I f q' ∘ (extChartAt I q' ∘ (extChartAt I q).symm) := by
  have h1 : ∀ᶠ y in 𝓝 (extChartAt I q p), y ∈ (extChartAt I q).target :=
    extChartAt_target_mem_nhds' ((extChartAt I q).map_source hq)
  have h2 : ∀ᶠ y in 𝓝 (extChartAt I q p), (extChartAt I q).symm y ∈ (extChartAt I q').source := by
    have hc : ContinuousAt (extChartAt I q).symm (extChartAt I q p) :=
      continuousAt_extChartAt_symm' hq
    apply hc.preimage_mem_nhds
    rw [extChartAt_symm_apply_extChartAt hq]
    exact extChartAt_source_mem_nhds' hq'
  filter_upwards [h1, h2] with y hy1 hy2
  simp only [writtenInChart, Function.comp_apply, (extChartAt I q').left_inv hy2]

lemma contDiffAt_extChartAt_comp_symm [IsManifold I n M] (hq : p ∈ (extChartAt I q).source)
    (hq' : p ∈ (extChartAt I q').source) :
    ContDiffAt ℝ n (extChartAt I q' ∘ (extChartAt I q).symm) (extChartAt I q p) := by
  have := contDiffWithinAt_ext_coord_change (I := I) (n := n) q' q (y := extChartAt I q p) ?_
  · rwa [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] at this
  · rw [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff, mem_preimage,
      extChartAt_symm_apply_extChartAt hq]
    exact ⟨(extChartAt I q).map_source hq, hq'⟩

lemma fderiv_extChartAt_comp_symm [IsManifold I 1 M] :
    fderiv ℝ (extChartAt I q' ∘ (extChartAt I q).symm) (extChartAt I q p) =
      tangentCoordChange I q q' p := by
  rw [tangentCoordChange_def, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]

lemma contDiffAt_writtenInChart [IsManifold I n M] (hf : ContMDiffAt I 𝓘(ℝ, ℝ) n f p) (hq : p ∈ (extChartAt I q).source) :
    ContDiffAt ℝ n (writtenInChart I f q) (extChartAt I q p) := by
  rw [extChartAt_source] at hq
  have := (contMDiffAt_iff_of_mem_source (I := I) (I' := 𝓘(ℝ, ℝ)) (x := q) (y := f p) hq
    (mem_chart_source ℝ (f p))).1 hf |>.2
  rwa [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at this

theorem fderiv_writtenInChart_eq_comp_tangentCoordChange [IsManifold I 1 M]
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f p)
    (hq : p ∈ (extChartAt I q).source) (hq' : p ∈ (extChartAt I q').source) :
    fderiv ℝ (writtenInChart I f q) (extChartAt I q p) =
      (fderiv ℝ (writtenInChart I f q') (extChartAt I q' p)).comp (tangentCoordChange I q q' p) := by
  rw [(writtenInChart_eventuallyEq_comp hq hq').fderiv_eq]
  have hτ := (contDiffAt_extChartAt_comp_symm (n := 1) hq hq').differentiableAt one_ne_zero
  have hg : DifferentiableAt ℝ (writtenInChart I f q')
      ((extChartAt I q' ∘ (extChartAt I q).symm) (extChartAt I q p)) := by
    rw [Function.comp_apply, extChartAt_symm_apply_extChartAt hq]
    exact (contDiffAt_writtenInChart hf hq').differentiableAt one_ne_zero
  rw [fderiv_comp _ hg hτ, fderiv_extChartAt_comp_symm]
  simp only [Function.comp_apply, extChartAt_symm_apply_extChartAt hq]

theorem isCriticalPoint_iff_fderiv_writtenInChart_self_eq_zero (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) :
    IsCriticalPoint I f p ↔ fderiv ℝ (writtenInChart I f p) (extChartAt I p p) = 0 := by
  have : mfderiv I 𝓘(ℝ, ℝ) f p = (fderiv ℝ (writtenInChart I f p) (extChartAt I p p) :) := by
    rw [hf.mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
    rfl
  rw [IsCriticalPoint, this]

theorem fderiv_writtenInChart_eq_zero_iff [IsManifold I 1 M] (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f p)
    (hq : p ∈ (extChartAt I q).source) (hq' : p ∈ (extChartAt I q').source) :
    fderiv ℝ (writtenInChart I f q) (extChartAt I q p) = 0 ↔
      fderiv ℝ (writtenInChart I f q') (extChartAt I q' p) = 0 := by
  constructor <;> intro h
  · rw [fderiv_writtenInChart_eq_comp_tangentCoordChange hf hq' hq, h, ContinuousLinearMap.zero_comp]
  · rw [fderiv_writtenInChart_eq_comp_tangentCoordChange hf hq hq', h, ContinuousLinearMap.zero_comp]

theorem isCriticalPoint_iff_fderiv_writtenInChart_eq_zero [IsManifold I 1 M]
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f p) (hq : p ∈ (extChartAt I q).source) :
    IsCriticalPoint I f p ↔ fderiv ℝ (writtenInChart I f q) (extChartAt I q p) = 0 := by
  rw [isCriticalPoint_iff_fderiv_writtenInChart_self_eq_zero (hf.mdifferentiableAt one_ne_zero),
    fderiv_writtenInChart_eq_zero_iff hf (mem_extChartAt_source p) hq]

theorem secondDerivInChart_apply_eq_of_fderiv_eq_zero [IsManifold I 2 M]
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p)
    (hq : p ∈ (extChartAt I q).source) (hq' : p ∈ (extChartAt I q').source)
    (hcrit : fderiv ℝ (writtenInChart I f q') (extChartAt I q' p) = 0) (v w : E) :
    secondDerivInChart I f q p v w =
      secondDerivInChart I f q' p (tangentCoordChange I q q' p v) (tangentCoordChange I q q' p w) := by
  set x₁ := extChartAt I q p with hx₁
  set τ := extChartAt I q' ∘ (extChartAt I q).symm with hτdef
  set g₂ := writtenInChart I f q' with hg₂
  have hτx : τ x₁ = extChartAt I q' p := by
    simp only [hτdef, hx₁, Function.comp_apply, extChartAt_symm_apply_extChartAt hq]
  have hτ : ContDiffAt ℝ 2 τ x₁ := contDiffAt_extChartAt_comp_symm hq hq'
  have hg : ContDiffAt ℝ 2 g₂ (τ x₁) := hτx ▸ contDiffAt_writtenInChart hf hq'
  have e1 : fderiv ℝ (fderiv ℝ (writtenInChart I f q)) x₁ = fderiv ℝ (fderiv ℝ (g₂ ∘ τ)) x₁ :=
    (writtenInChart_eventuallyEq_comp hq hq').fderiv.fderiv_eq
  have hτd : ∀ᶠ y in 𝓝 x₁, DifferentiableAt ℝ τ y :=
    (hτ.eventually (by simp)).mono fun y hy => hy.differentiableAt two_ne_zero
  have hgd : ∀ᶠ y in 𝓝 x₁, DifferentiableAt ℝ g₂ (τ y) :=
    hτ.continuousAt.eventually
      ((hg.eventually (by simp)).mono fun z hz => hz.differentiableAt two_ne_zero)
  have e2 : fderiv ℝ (g₂ ∘ τ) =ᶠ[𝓝 x₁] fun y => (fderiv ℝ g₂ (τ y)).comp (fderiv ℝ τ y) := by
    filter_upwards [hτd, hgd] with y hy1 hy2 using fderiv_comp y hy2 hy1
  have hc : DifferentiableAt ℝ (fun y => fderiv ℝ g₂ (τ y)) x₁ := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ g₂) (τ x₁) :=
      (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    exact h1.comp x₁ (hτ.differentiableAt two_ne_zero)
  have hd : DifferentiableAt ℝ (fderiv ℝ τ) x₁ :=
    (hτ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have e3 : fderiv ℝ (fun y => fderiv ℝ g₂ (τ y)) x₁ =
      (fderiv ℝ (fderiv ℝ g₂) (τ x₁)).comp (fderiv ℝ τ x₁) :=
    fderiv_comp x₁ ((hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
      (hτ.differentiableAt two_ne_zero)
  have hcrit' : fderiv ℝ g₂ (τ x₁) = 0 := by rw [hτx]; exact hcrit
  have hL : fderiv ℝ τ x₁ = tangentCoordChange I q q' p := fderiv_extChartAt_comp_symm
  unfold secondDerivInChart
  rw [← hx₁, e1, e2.fderiv_eq, fderiv_clm_comp hc hd, e3, hcrit']
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.zero_comp, zero_add, hτx, hL]
  rfl

theorem secondDerivInChart_apply_eq_of_isCriticalPoint [IsManifold I 2 M]
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p) (hp : IsCriticalPoint I f p)
    (hq : p ∈ (extChartAt I q).source) (hq' : p ∈ (extChartAt I q').source) (v w : E) :
    secondDerivInChart I f q p v w =
      secondDerivInChart I f q' p (tangentCoordChange I q q' p v) (tangentCoordChange I q q' p w) :=
  secondDerivInChart_apply_eq_of_fderiv_eq_zero hf hq hq'
    ((isCriticalPoint_iff_fderiv_writtenInChart_eq_zero (hf.of_le one_le_two) hq').1 hp) v w

theorem secondDerivInChart_symm [IsManifold I 2 M] (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p)
    (hq : p ∈ (extChartAt I q).source) (v w : E) :
    secondDerivInChart I f q p v w = secondDerivInChart I f q p w v :=
  (contDiffAt_writtenInChart hf hq).isSymmSndFDerivAt (by simp) v w

end

section

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] [IsTopologicalAddGroup V]
  [ContinuousConstSMul ℝ V]

def IsNondegenerate (B : V →L[ℝ] V →L[ℝ] ℝ) : Prop := ∀ v, (∀ w, B v w = 0) → v = 0

def IsNegDefOn (B : V →L[ℝ] V →L[ℝ] ℝ) (W : Submodule ℝ V) : Prop := ∀ v ∈ W, v ≠ 0 → B v v < 0

def negativeIndex (B : V →L[ℝ] V →L[ℝ] ℝ) : ℕ :=
  sSup {n | ∃ W : Submodule ℝ V, IsNegDefOn B W ∧ Module.finrank ℝ W = n}

end

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (B : E →L[ℝ] E →L[ℝ] ℝ) (L : F ≃L[ℝ] E)

theorem isNondegenerate_bilinearComp_iff :
    IsNondegenerate (B.bilinearComp (L : F →L[ℝ] E) (L : F →L[ℝ] E)) ↔ IsNondegenerate B := by
  constructor
  · intro h v hv
    have : L.symm v = 0 := h (L.symm v) fun w => by
      simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, hv]
    simpa using congrArg L this
  · intro h v hv
    have : L v = 0 := h (L v) fun w => by
      simpa only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply] using hv (L.symm w)
    simpa using this

end

section

variable {I} [I.Boundaryless] {f : M → ℝ} {p q q' : M}

def tangentCoordChangeEquiv [IsManifold I 1 M] (hq : p ∈ (extChartAt I q).source)
    (hq' : p ∈ (extChartAt I q').source) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (tangentCoordChange I q q' p) (tangentCoordChange I q' q p)
    (fun v => by rw [tangentCoordChange_comp ⟨⟨hq, hq'⟩, hq⟩, tangentCoordChange_self hq])
    (fun v => by rw [tangentCoordChange_comp ⟨⟨hq', hq⟩, hq'⟩, tangentCoordChange_self hq'])

omit [I.Boundaryless] in
@[simp] lemma coe_tangentCoordChangeEquiv [IsManifold I 1 M] (hq : p ∈ (extChartAt I q).source)
    (hq' : p ∈ (extChartAt I q').source) :
    (tangentCoordChangeEquiv hq hq' : E →L[ℝ] E) = tangentCoordChange I q q' p := rfl

theorem secondDerivInChart_eq_bilinearComp [IsManifold I 2 M]
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p) (hp : IsCriticalPoint I f p)
    (hq : p ∈ (extChartAt I q).source) (hq' : p ∈ (extChartAt I q').source) :
    secondDerivInChart I f q p = (secondDerivInChart I f q' p).bilinearComp
      (tangentCoordChangeEquiv hq hq' : E →L[ℝ] E) (tangentCoordChangeEquiv hq hq' : E →L[ℝ] E) := by
  ext v w
  rw [ContinuousLinearMap.bilinearComp_apply, coe_tangentCoordChangeEquiv]
  exact secondDerivInChart_apply_eq_of_isCriticalPoint hf hp hq hq' v w

theorem isNondegenerate_secondDerivInChart_iff [IsManifold I 2 M]
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p) (hp : IsCriticalPoint I f p)
    (hq : p ∈ (extChartAt I q).source) (hq' : p ∈ (extChartAt I q').source) :
    IsNondegenerate (secondDerivInChart I f q p) ↔ IsNondegenerate (secondDerivInChart I f q' p) := by
  rw [secondDerivInChart_eq_bilinearComp hf hp hq hq', isNondegenerate_bilinearComp_iff]

omit [I.Boundaryless] in
theorem isNondegenerate_secondDeriv_iff :
    IsNondegenerate (secondDeriv I f p) ↔ IsNondegenerate (secondDerivInChart I f p p) := Iff.rfl

omit [I.Boundaryless] in
theorem negativeIndex_secondDeriv : negativeIndex (secondDeriv I f p) = negativeIndex (secondDerivInChart I f p p) := rfl

theorem isNondegenerate_secondDeriv_iff_of_mem_source [IsManifold I 2 M]
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p) (hp : IsCriticalPoint I f p)
    (hq : p ∈ (extChartAt I q).source) :
    IsNondegenerate (secondDeriv I f p) ↔ IsNondegenerate (secondDerivInChart I f q p) :=
  isNondegenerate_secondDeriv_iff.trans <|
    isNondegenerate_secondDerivInChart_iff (E := E) hf hp (mem_extChartAt_source p) hq

variable (I) in
def HasNondegenerateCriticalPoints (f : M → ℝ) : Prop := ∀ p, IsCriticalPoint I f p → IsNondegenerate (secondDeriv I f p)

variable (I) in
def HasNondegenerateCriticalPoints.InjOnCriticalPoints (f : M → ℝ) : Prop := Set.InjOn f {p | IsCriticalPoint I f p}

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
