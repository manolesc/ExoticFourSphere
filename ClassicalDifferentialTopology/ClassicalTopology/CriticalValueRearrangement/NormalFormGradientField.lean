import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.QuadraticNormalFormChart
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.DistinctCriticalValues
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.PartialSumsOfSquares
import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.TransverseVectorField
import Mathlib.Geometry.Manifold.VectorField.Pullback
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter VectorField

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

section

variable {d : ℕ}

def normalFormField (lam : ℕ) (y : Fin d → ℝ) : Fin d → ℝ := fun i => normalFormSign lam i * y i

@[simp] lemma normalFormField_apply (lam : ℕ) (y : Fin d → ℝ) (i : Fin d) :
    normalFormField lam y i = normalFormSign lam i * y i := rfl

@[simp] lemma normalFormField_zero (lam : ℕ) : normalFormField lam (0 : Fin d → ℝ) = 0 := by
  ext i; simp [normalFormField]

lemma normalFormSign_mul_self (lam : ℕ) (i : Fin d) : normalFormSign lam i * normalFormSign lam i = 1 := by
  unfold normalFormSign; split_ifs <;> norm_num

def normalFormFieldCLM (lam : ℕ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i => (normalFormSign lam i) • ContinuousLinearMap.proj i

@[simp] lemma normalFormFieldCLM_apply (lam : ℕ) (y : Fin d → ℝ) : normalFormFieldCLM lam y = normalFormField lam y := by
  ext i; simp [normalFormFieldCLM, normalFormField]

lemma contDiff_normalFormField (lam : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (normalFormField (d := d) lam) := by
  have : (normalFormField (d := d) lam) = normalFormFieldCLM lam := by ext y i; simp
  rw [this]; exact (normalFormFieldCLM lam).contDiff

def normalFormQuadratic (lam : ℕ) (y : Fin d → ℝ) : ℝ := ∑ i, normalFormSign lam i * y i ^ 2

lemma normalFormQuadratic_eq_weightedSumSq (lam : ℕ) : normalFormQuadratic (d := d) lam = weightedSumSq (fun i => normalFormSign lam i) := by
  ext y; rfl

@[simp] lemma normalFormQuadratic_zero (lam : ℕ) : normalFormQuadratic lam (0 : Fin d → ℝ) = 0 := by simp [normalFormQuadratic]

lemma hasFDerivAt_normalFormQuadratic (lam : ℕ) (y : Fin d → ℝ) :
    HasFDerivAt (normalFormQuadratic lam) (weightedSumSqDeriv (fun i => normalFormSign lam i) y) y := by
  rw [normalFormQuadratic_eq_weightedSumSq]; exact hasFDerivAt_weightedSumSq _ y

lemma fderiv_normalFormQuadratic_apply (lam : ℕ) (y v : Fin d → ℝ) :
    fderiv ℝ (normalFormQuadratic lam) y v = ∑ i, 2 * normalFormSign lam i * y i * v i := by
  rw [(hasFDerivAt_normalFormQuadratic lam y).fderiv, weightedSumSqDeriv_apply]

lemma fderiv_normalFormQuadratic_normalFormField (lam : ℕ) (y : Fin d → ℝ) :
    fderiv ℝ (normalFormQuadratic lam) y (normalFormField lam y) = 2 * ∑ i, y i ^ 2 := by
  rw [fderiv_normalFormQuadratic_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [normalFormField_apply]
  have := normalFormSign_mul_self lam i
  calc 2 * normalFormSign lam i * y i * (normalFormSign lam i * y i)
      = 2 * (normalFormSign lam i * normalFormSign lam i) * (y i * y i) := by ring
    _ = 2 * y i ^ 2 := by rw [this]; ring

lemma sum_sq_pos_of_ne_zero {y : Fin d → ℝ} (hy : y ≠ 0) : 0 < ∑ i, y i ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h; push Not at h; exact hy (funext h)
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun j _ => sq_nonneg (y j))
    (Finset.mem_univ i))

lemma fderiv_normalFormQuadratic_eq_zero_iff (lam : ℕ) (y : Fin d → ℝ) :
    fderiv ℝ (normalFormQuadratic lam) y = 0 ↔ y = 0 := by
  constructor
  · intro h
    by_contra hy
    have h1 := fderiv_normalFormQuadratic_normalFormField lam y
    rw [h, ContinuousLinearMap.zero_apply] at h1
    linarith [sum_sq_pos_of_ne_zero hy]
  · rintro rfl
    ext v; rw [fderiv_normalFormQuadratic_apply]; simp

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def tangentDeriv (F : M → ℝ) (x : M) (v : TangentSpace I x) : ℝ := mfderiv I 𝓘(ℝ, ℝ) F x v

lemma directionalDeriv_eq_mfderiv (F : M → ℝ) (x : M) (v : TangentSpace I x) : tangentDeriv I F x v = mfderiv I 𝓘(ℝ, ℝ) F x v := rfl

lemma directionalDeriv_add (F : M → ℝ) (x : M) (v w : TangentSpace I x) : tangentDeriv I F x (v + w) = tangentDeriv I F x v + tangentDeriv I F x w := by
  unfold tangentDeriv; rw [map_add]

lemma directionalDeriv_smul (F : M → ℝ) (x : M) (a : ℝ) (v : TangentSpace I x) : tangentDeriv I F x (a • v) = a * tangentDeriv I F x v := by
  unfold tangentDeriv; rw [map_smul]; rfl

@[simp] lemma directionalDeriv_zero (F : M → ℝ) (x : M) : tangentDeriv I F x 0 = 0 := by unfold tangentDeriv; rw [map_zero]

variable {I} in
lemma directionalDeriv_eq_zero_of_isCriticalPoint {F : M → ℝ} {x : M} (h : IsCriticalPoint I F x) (v : TangentSpace I x) :
    tangentDeriv I F x v = 0 := by
  unfold tangentDeriv; rw [show mfderiv I 𝓘(ℝ, ℝ) F x = 0 from h]; rfl

structure QuadraticFormChart (F : M → ℝ) (p : M) (lam : ℕ) where
  chart : OpenPartialHomeomorph M (Fin (Module.finrank ℝ E) → ℝ)
  mem_source : p ∈ chart.source
  apply_eq_zero : chart p = 0
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞ chart chart.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) I ∞ chart.symm chart.target
  eq_add_normalFormQuadratic : ∀ x ∈ chart.source, F x = F p + normalFormQuadratic lam (chart x)

namespace QuadraticFormChart

variable {I} {F : M → ℝ} {p : M} {lam : ℕ}

theorem exists_of_isNondegenerate [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
    (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) (hp : IsCriticalPoint I F p) (hH : IsNondegenerate (secondDeriv I F p)) :
    Nonempty (QuadraticFormChart I F p (negativeIndex (secondDeriv I F p))) := by
  obtain ⟨Φ, hpΦ, hΦp, hsm, hsymm, hquad⟩ := exists_chart_eq_sum_sq hF hp hH
  exact ⟨⟨Φ, hpΦ, hΦp, hsm, hsymm, fun x hx => by rw [hquad x hx]; rfl⟩⟩

variable (Ψ : QuadraticFormChart I F p lam)

lemma zero_mem_target : (0 : (Fin (Module.finrank ℝ E) → ℝ)) ∈ Ψ.chart.target :=
  Ψ.apply_eq_zero ▸ Ψ.chart.map_source Ψ.mem_source

lemma isOpen_source : IsOpen Ψ.chart.source := Ψ.chart.open_source

lemma source_mem_nhds : Ψ.chart.source ∈ 𝓝 p := Ψ.isOpen_source.mem_nhds Ψ.mem_source

def restrOpen (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) : QuadraticFormChart I F p lam where
  chart := Ψ.chart.restrOpen U hU
  mem_source := by rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨Ψ.mem_source, hpU⟩
  apply_eq_zero := Ψ.apply_eq_zero
  contMDiffOn := Ψ.contMDiffOn.mono (by
    rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_subset_left)
  contMDiffOn_symm := Ψ.contMDiffOn_symm.mono
    (fun y (hy : y ∈ Ψ.chart.target ∩ Ψ.chart.symm ⁻¹' U) => hy.1)
  eq_add_normalFormQuadratic x hx := Ψ.eq_add_normalFormQuadratic x (by
    rw [OpenPartialHomeomorph.restrOpen_source] at hx; exact hx.1)

@[simp] lemma restrOpen_chart_coe (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) :
    ⇑(Ψ.restrOpen U hU hpU).chart = Ψ.chart := rfl

lemma restrOpen_chart_source (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) :
    (Ψ.restrOpen U hU hpU).chart.source = Ψ.chart.source ∩ U :=
  OpenPartialHomeomorph.restrOpen_source _ U hU

lemma mdifferentiable : Ψ.chart.MDifferentiable I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) :=
  ⟨Ψ.contMDiffOn.mdifferentiableOn (by simp), Ψ.contMDiffOn_symm.mdifferentiableOn (by simp)⟩

lemma contMDiffAt {x : M} (hx : x ∈ Ψ.chart.source) :
    ContMDiffAt I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞ Ψ.chart x :=
  (Ψ.contMDiffOn x hx).contMDiffAt (Ψ.isOpen_source.mem_nhds hx)

lemma mdifferentiableAt_chart {x : M} (hx : x ∈ Ψ.chart.source) :
    MDifferentiableAt I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) Ψ.chart x :=
  (Ψ.contMDiffAt hx).mdifferentiableAt (by simp)

lemma isInvertible_mfderiv_chart {x : M} (hx : x ∈ Ψ.chart.source) :
    (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) Ψ.chart x).IsInvertible := by
  have h1 := Ψ.mdifferentiable.symm_comp_deriv hx
  have h2 := Ψ.mdifferentiable.comp_symm_deriv (Ψ.chart.map_source hx)
  rw [Ψ.chart.left_inv hx] at h2
  exact ContinuousLinearMap.IsInvertible.of_inverse h2 h1

lemma injective_mfderiv_chart {x : M} (hx : x ∈ Ψ.chart.source) :
    Injective (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) Ψ.chart x) :=
  Ψ.mdifferentiable.mfderiv_injective hx

lemma eventuallyEq_normalFormQuadratic_comp_chart {x : M} (hx : x ∈ Ψ.chart.source) :
    F =ᶠ[𝓝 x] (fun y => F p + normalFormQuadratic lam y) ∘ Ψ.chart := by
  filter_upwards [Ψ.isOpen_source.mem_nhds hx] with z hz
  exact Ψ.eq_add_normalFormQuadratic z hz

theorem hasMFDerivAt_normalFormQuadratic_comp_chart {x : M} (hx : x ∈ Ψ.chart.source) :
    HasMFDerivAt I 𝓘(ℝ, ℝ) F x
      ((fderiv ℝ (normalFormQuadratic lam) (Ψ.chart x)).comp
        (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) Ψ.chart x)) := by
  have hq := (hasFDerivAt_normalFormQuadratic lam (Ψ.chart x)).const_add (F p)
  rw [← (hasFDerivAt_normalFormQuadratic lam (Ψ.chart x)).fderiv] at hq
  exact (hq.hasMFDerivAt.comp x (Ψ.mdifferentiableAt_chart hx).hasMFDerivAt).congr_of_eventuallyEq
    (Ψ.eventuallyEq_normalFormQuadratic_comp_chart hx)

theorem mfderiv_eq_fderiv_comp_mfderiv_chart {x : M} (hx : x ∈ Ψ.chart.source) :
    mfderiv I 𝓘(ℝ, ℝ) F x = (fderiv ℝ (normalFormQuadratic lam) (Ψ.chart x)).comp
      (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) Ψ.chart x) :=
  (Ψ.hasMFDerivAt_normalFormQuadratic_comp_chart hx).mfderiv

theorem directionalDeriv_eq_fderiv_mfderiv_chart {x : M} (hx : x ∈ Ψ.chart.source) (v : TangentSpace I x) :
    tangentDeriv I F x v = fderiv ℝ (normalFormQuadratic lam) (Ψ.chart x)
      (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) Ψ.chart x v) := by
  rw [tangentDeriv, Ψ.mfderiv_eq_fderiv_comp_mfderiv_chart hx]; rfl

theorem isCriticalPoint_iff_eq {x : M} (hx : x ∈ Ψ.chart.source) : IsCriticalPoint I F x ↔ x = p := by
  constructor
  · intro h
    have hzero : fderiv ℝ (normalFormQuadratic lam) (Ψ.chart x) = 0 := by
      ext w
      obtain ⟨v, rfl⟩ := Ψ.mdifferentiable.mfderiv_surjective hx w
      have := Ψ.directionalDeriv_eq_fderiv_mfderiv_chart hx v
      rw [directionalDeriv_eq_zero_of_isCriticalPoint h] at this
      exact this.symm
    rw [fderiv_normalFormQuadratic_eq_zero_iff, ← Ψ.apply_eq_zero] at hzero
    exact Ψ.chart.injOn hx Ψ.mem_source hzero
  · rintro rfl
    unfold IsCriticalPoint
    rw [Ψ.mfderiv_eq_fderiv_comp_mfderiv_chart Ψ.mem_source, Ψ.apply_eq_zero, (fderiv_normalFormQuadratic_eq_zero_iff lam 0).2 rfl,
      ContinuousLinearMap.zero_comp]

lemma isCriticalPoint (Ψ : QuadraticFormChart I F p lam) : IsCriticalPoint I F p :=
  (Ψ.isCriticalPoint_iff_eq Ψ.mem_source).2 rfl

def modelField : (x : M) → TangentSpace I x :=
  mpullback I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) Ψ.chart
    (fun y : (Fin (Module.finrank ℝ E) → ℝ) => (normalFormField lam y : (Fin (Module.finrank ℝ E) → ℝ)))

theorem mfderiv_chart_modelField {x : M} (hx : x ∈ Ψ.chart.source) :
    mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) Ψ.chart x (Ψ.modelField x) = normalFormField lam (Ψ.chart x) := by
  obtain ⟨e, he⟩ := Ψ.isInvertible_mfderiv_chart hx
  rw [modelField, mpullback_apply, ← he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply _

theorem directionalDeriv_modelField {x : M} (hx : x ∈ Ψ.chart.source) :
    tangentDeriv I F x (Ψ.modelField x) = 2 * ∑ i, (Ψ.chart x i) ^ 2 := by
  rw [Ψ.directionalDeriv_eq_fderiv_mfderiv_chart hx, Ψ.mfderiv_chart_modelField hx, fderiv_normalFormQuadratic_normalFormField]

theorem directionalDeriv_modelField_pos {x : M} (hx : x ∈ Ψ.chart.source) (hxp : x ≠ p) :
    0 < tangentDeriv I F x (Ψ.modelField x) := by
  rw [Ψ.directionalDeriv_modelField hx]
  have hne : Ψ.chart x ≠ 0 := fun h => hxp (Ψ.chart.injOn hx Ψ.mem_source (h.trans Ψ.apply_eq_zero.symm))
  have := sum_sq_pos_of_ne_zero hne
  positivity

theorem contMDiffOn_modelField [FiniteDimensional ℝ E] [IsManifold I ∞ M] :
    CMDiff[Ψ.chart.source] ∞ (T% Ψ.modelField) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro x hx
  have hV : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)
      𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).tangent ∞
      (fun y : (Fin (Module.finrank ℝ E) → ℝ) =>
        (⟨y, normalFormField lam y⟩ : TangentBundle 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)
          (Fin (Module.finrank ℝ E) → ℝ))) :=
    contMDiff_vectorSpace_iff_contDiff.2 (contDiff_normalFormField lam)
  have h := ContMDiffAt.mpullback_vectorField_preimage (hV (Ψ.chart x))
    (Ψ.contMDiffAt hx) (Ψ.isInvertible_mfderiv_chart hx) (by simp)
  exact h.contMDiffWithinAt

end QuadraticFormChart

structure IsGradientAdaptedField (F : M → ℝ) (ξ : (x : M) → TangentSpace I x) : Prop where
  directionalDeriv_pos : ∀ x, ¬ IsCriticalPoint I F x → 0 < tangentDeriv I F x (ξ x)
  exists_normalFormChart : ∀ p, IsCriticalPoint I F p →
    ∃ Ψ : QuadraticFormChart I F p (negativeIndex (secondDeriv I F p)), ∀ x ∈ Ψ.chart.source,
      mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) Ψ.chart x (ξ x) =
        normalFormField (negativeIndex (secondDeriv I F p)) (Ψ.chart x)

namespace IsGradientAdaptedField

variable {I} {F : M → ℝ} {ξ : (x : M) → TangentSpace I x} (h : IsGradientAdaptedField I F ξ)
include h

lemma eq_zero_of_isCriticalPoint {p : M} (hp : IsCriticalPoint I F p) : ξ p = 0 := by
  obtain ⟨Ψ, hΨ⟩ := h.exists_normalFormChart p hp
  apply Ψ.injective_mfderiv_chart Ψ.mem_source
  rw [hΨ p Ψ.mem_source, Ψ.apply_eq_zero, normalFormField_zero, map_zero]

lemma directionalDeriv_nonneg (x : M) : 0 ≤ tangentDeriv I F x (ξ x) := by
  by_cases hx : IsCriticalPoint I F x
  · rw [directionalDeriv_eq_zero_of_isCriticalPoint hx]
  · exact (h.directionalDeriv_pos x hx).le

lemma directionalDeriv_eq_zero_iff (x : M) : tangentDeriv I F x (ξ x) = 0 ↔ IsCriticalPoint I F x := by
  refine ⟨fun h0 => ?_, fun hx => directionalDeriv_eq_zero_of_isCriticalPoint hx _⟩
  by_contra hx
  exact (h.directionalDeriv_pos x hx).ne' h0

lemma eventually_not_isCriticalPoint_of_ne {p : M} (hp : IsCriticalPoint I F p) :
    ∀ᶠ x in 𝓝 p, x ≠ p → ¬ IsCriticalPoint I F x := by
  obtain ⟨Ψ, -⟩ := h.exists_normalFormChart p hp
  filter_upwards [Ψ.source_mem_nhds] with x hx hxp hcrit
  exact hxp ((Ψ.isCriticalPoint_iff_eq hx).1 hcrit)

end IsGradientAdaptedField

section
variable {I}

def QuadraticFormChart.congrAddConst {F G : M → ℝ} {p : M} {lam : ℕ} (Ψ : QuadraticFormChart I F p lam) {c : ℝ}
    (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) (hG : ∀ x ∈ U, G x = F x + c) :
    QuadraticFormChart I G p lam where
  chart := (Ψ.restrOpen U hU hpU).chart
  mem_source := (Ψ.restrOpen U hU hpU).mem_source
  apply_eq_zero := Ψ.apply_eq_zero
  contMDiffOn := (Ψ.restrOpen U hU hpU).contMDiffOn
  contMDiffOn_symm := (Ψ.restrOpen U hU hpU).contMDiffOn_symm
  eq_add_normalFormQuadratic x hx := by
    rw [Ψ.restrOpen_chart_source] at hx
    rw [QuadraticFormChart.restrOpen_chart_coe, hG x hx.2, hG p hpU, Ψ.eq_add_normalFormQuadratic x hx.1]; ring

@[simp] lemma QuadraticFormChart.congrAddConst_coe_chart {F G : M → ℝ} {p : M} {lam : ℕ} (Ψ : QuadraticFormChart I F p lam)
    {c : ℝ} (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) (hG : ∀ x ∈ U, G x = F x + c) :
    ⇑(Ψ.congrAddConst U hU hpU hG).chart = Ψ.chart := rfl

lemma QuadraticFormChart.congrAddConst_chart_source {F G : M → ℝ} {p : M} {lam : ℕ} (Ψ : QuadraticFormChart I F p lam)
    {c : ℝ} (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) (hG : ∀ x ∈ U, G x = F x + c) :
    (Ψ.congrAddConst U hU hpU hG).chart.source = Ψ.chart.source ∩ U :=
  Ψ.restrOpen_chart_source U hU hpU

end

section

variable {I} [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {F : M → ℝ}

theorem exists_isGradientLike (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) (hM : HasNondegenerateCriticalPoints I F)
    (hfin : {x | IsCriticalPoint I F x}.Finite) :
    ∃ ξ : (x : M) → TangentSpace I x, CMDiff ∞ (T% ξ) ∧ IsGradientAdaptedField I F ξ := by
  classical
  set S : Set M := {x | IsCriticalPoint I F x} with hS
  haveI : Finite S := hfin.to_subtype
  obtain ⟨U, hU, hdisj⟩ := hfin.t2_separation
  have hchart : ∀ p : S, ∃ Ψ : QuadraticFormChart I F p.1 (negativeIndex (secondDeriv I F p.1)),
      Ψ.chart.source ⊆ U p.1 := by
    intro p
    obtain ⟨Ψ⟩ := QuadraticFormChart.exists_of_isNondegenerate hF p.2 (hM p.1 p.2)
    exact ⟨Ψ.restrOpen (U p.1) (hU p.1).2 (hU p.1).1, by
      rw [Ψ.restrOpen_chart_source]; exact inter_subset_right⟩
  choose Ψ hΨU using hchart
  have huniq : ∀ (p q : S) (x : M), x ∈ (Ψ p).chart.source → x ∈ (Ψ q).chart.source → p = q := by
    intro p q x hp hq
    by_contra hne
    have hne' : (p : M) ≠ q := fun e => hne (Subtype.ext e)
    exact Set.disjoint_left.1 (hdisj p.2 q.2 hne') (hΨU p hp) (hΨU q hq)
  have hrad : ∀ p : S, ∃ r > (0 : ℝ),
      Metric.closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) r ⊆ (Ψ p).chart.target := by
    intro p
    obtain ⟨r, hr, hball⟩ :=
      Metric.mem_nhds_iff.1 ((Ψ p).chart.open_target.mem_nhds (Ψ p).zero_mem_target)
    exact ⟨r / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hball⟩
  choose r hr hrt using hrad
  let N : S → Set M := fun p => (Ψ p).chart.symm '' Metric.closedBall 0 (r p)
  have hNsrc : ∀ p : S, N p ⊆ (Ψ p).chart.source := by
    rintro p _ ⟨y, hy, rfl⟩; exact (Ψ p).chart.map_target (hrt p hy)
  have hNclosed : ∀ p : S, IsClosed (N p) := by
    intro p
    refine (IsCompact.image_of_continuousOn (isCompact_closedBall _ _) ?_).isClosed
    exact (Ψ p).chart.continuousOn_symm.mono (hrt p)
  have hKclosed : IsClosed (⋃ p : S, N p) := isClosed_iUnion_of_finite hNclosed
  let t : (x : M) → Set (TangentSpace I x) := fun x =>
    {v | (x ∉ S → 0 < tangentDeriv I F x v) ∧ ∀ p : S, x ∈ N p → v = (Ψ p).modelField x}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x v hv w hw a b ha hb hab
    refine ⟨fun hx => ?_, fun p hp => ?_⟩
    · rw [directionalDeriv_add, directionalDeriv_smul, directionalDeriv_smul]
      have h1 := hv.1 hx
      have h2 := hw.1 hx
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab; rw [hab, zero_mul, zero_add, one_mul]; exact h2
      · have : 0 ≤ b * tangentDeriv I F x w := mul_nonneg hb h2.le
        nlinarith
    · rw [hv.2 p hp, hw.2 p hp, ← add_smul, hab, one_smul]
  have Hloc : ∀ x₀ : M, ∃ V ∈ 𝓝 x₀, ∃ s : (x : M) → TangentSpace I x,
      CMDiff[V] ∞ (T% s) ∧ ∀ y ∈ V, s y ∈ t y := by
    intro x₀
    by_cases hx₀ : ∃ p : S, x₀ ∈ (Ψ p).chart.source
    · obtain ⟨p, hp⟩ := hx₀
      refine ⟨(Ψ p).chart.source, (Ψ p).isOpen_source.mem_nhds hp, (Ψ p).modelField,
        (Ψ p).contMDiffOn_modelField, fun y hy => ⟨fun hyS => ?_, fun q hq => ?_⟩⟩
      · have hyp : y ≠ (p : M) := fun e => hyS (e ▸ p.2)
        exact (Ψ p).directionalDeriv_modelField_pos hy hyp
      · have := huniq p q y hy (hNsrc q hq); subst this; rfl
    · have hx₀K : x₀ ∉ ⋃ p : S, N p := by
        rw [mem_iUnion]; rintro ⟨p, hp⟩; exact hx₀ ⟨p, hNsrc p hp⟩
      have hx₀S : ¬ IsCriticalPoint I F x₀ := by
        intro hS'
        exact hx₀ ⟨⟨x₀, hS'⟩, (Ψ ⟨x₀, hS'⟩).mem_source⟩
      obtain ⟨V, hV, hx₀V, Y, hY, hY1⟩ :=
        ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.exists_local_vectorField_mfderiv_eq_one hF hx₀S
      refine ⟨V ∩ (⋃ p : S, N p)ᶜ,
        Filter.inter_mem (hV.mem_nhds hx₀V) (hKclosed.isOpen_compl.mem_nhds hx₀K),
        Y, hY.mono inter_subset_left, fun y hy => ⟨fun _ => ?_, fun q hq => ?_⟩⟩
      · rw [tangentDeriv, hY1 y hy.1]; exact one_pos
      · exact absurd (mem_iUnion.2 ⟨q, hq⟩) hy.2
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (TangentSpace I)
    (F_fiber := E) (n := (⊤ : ℕ∞)) t ht Hloc
  refine ⟨s, s.contMDiff, ⟨fun x hx => (hs x).1 hx, fun p hp => ?_⟩⟩
  let p' : S := ⟨p, hp⟩
  let B : Set M := (Ψ p').chart.source ∩ (Ψ p').chart ⁻¹' Metric.ball 0 (r p')
  have hB : IsOpen B :=
    (Ψ p').chart.continuousOn.isOpen_inter_preimage (Ψ p').isOpen_source Metric.isOpen_ball
  have hpB : p ∈ B := ⟨(Ψ p').mem_source, by
    rw [mem_preimage, (Ψ p').apply_eq_zero]; exact Metric.mem_ball_self (hr p')⟩
  refine ⟨(Ψ p').restrOpen B hB hpB, fun x hx => ?_⟩
  rw [QuadraticFormChart.restrOpen_chart_source] at hx
  have hxN : x ∈ N p' :=
    ⟨(Ψ p').chart x, Metric.ball_subset_closedBall hx.2.2, (Ψ p').chart.left_inv hx.1⟩
  rw [QuadraticFormChart.restrOpen_chart_coe]
  change mfderiv I _ (Ψ p').chart x (s x) = _
  rw [(hs x).2 p' hxN, (Ψ p').mfderiv_chart_modelField hx.1]

end

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
