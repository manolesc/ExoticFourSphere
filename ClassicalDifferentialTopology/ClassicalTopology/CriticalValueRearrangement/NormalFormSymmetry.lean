import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.NormalFormLocalFlow
import Mathlib.LinearAlgebra.Matrix.DotProduct

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

section

variable {d : ℕ}

def hyperplaneReflectionLinearMap (u : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x := x - (2 * (x ⬝ᵥ u) / (u ⬝ᵥ u)) • u
  map_add' x y := by
    rw [add_dotProduct, mul_add, add_div, add_smul]; abel
  map_smul' c x := by
    rw [smul_dotProduct, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]
    congr 2; ring

lemma hyperplaneReflectionLinearMap_apply (u x : Fin d → ℝ) :
    hyperplaneReflectionLinearMap u x = x - (2 * (x ⬝ᵥ u) / (u ⬝ᵥ u)) • u := rfl

lemma hyperplaneReflectionLinearMap_dotProduct (u x : Fin d → ℝ) : hyperplaneReflectionLinearMap u x ⬝ᵥ u = - (x ⬝ᵥ u) := by
  rw [hyperplaneReflectionLinearMap_apply, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  by_cases hu : u ⬝ᵥ u = 0
  · have : u = 0 := dotProduct_self_eq_zero.1 hu
    simp [this]
  · field_simp; ring

lemma hyperplaneReflectionLinearMap_involutive (u : Fin d → ℝ) : Involutive (hyperplaneReflectionLinearMap u) := by
  intro x
  rw [hyperplaneReflectionLinearMap_apply u (hyperplaneReflectionLinearMap u x), hyperplaneReflectionLinearMap_dotProduct, hyperplaneReflectionLinearMap_apply]
  rw [mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]

def hyperplaneReflection (u : Fin d → ℝ) : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
  (LinearEquiv.ofInvolutive (hyperplaneReflectionLinearMap u) (hyperplaneReflectionLinearMap_involutive u)).toContinuousLinearEquiv

@[simp] lemma hyperplaneReflection_apply (u x : Fin d → ℝ) :
    hyperplaneReflection u x = x - (2 * (x ⬝ᵥ u) / (u ⬝ᵥ u)) • u := rfl

lemma normalFormField_dotProduct {lam : ℕ} {u : Fin d → ℝ} {s : ℝ}
    (hs : ∀ i, normalFormSign lam i * u i = s * u i)
    (y : Fin d → ℝ) : normalFormField lam y ⬝ᵥ u = s * (y ⬝ᵥ u) := by
  unfold dotProduct
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [normalFormField_apply]; linear_combination (y i) * hs i

lemma normalFormQuadratic_sub_smul {lam : ℕ} {u : Fin d → ℝ} {s : ℝ}
    (hs : ∀ i, normalFormSign lam i * u i = s * u i)
    (x : Fin d → ℝ) (c : ℝ) :
    normalFormQuadratic lam (x - c • u) = normalFormQuadratic lam x - 2 * c * s * (x ⬝ᵥ u) + c ^ 2 * s * (u ⬝ᵥ u) := by
  unfold normalFormQuadratic dotProduct
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-2 * c * x i + c ^ 2 * u i) * hs i

structure NormalFormSymmetry (lam d : ℕ) where
  linearEquiv : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)
  normalFormQuadratic_apply_eq : ∀ y, normalFormQuadratic lam (linearEquiv y) = normalFormQuadratic lam y
  apply_normalFormField : ∀ y, linearEquiv (normalFormField lam y) = normalFormField lam (linearEquiv y)

namespace NormalFormSymmetry

variable {lam : ℕ}

variable (O : NormalFormSymmetry lam d)

@[simp] lemma normalFormQuadratic_map (y : Fin d → ℝ) : normalFormQuadratic lam (O.linearEquiv y) = normalFormQuadratic lam y :=
  O.normalFormQuadratic_apply_eq y

lemma map_normalFormField (y : Fin d → ℝ) : O.linearEquiv (normalFormField lam y) = normalFormField lam (O.linearEquiv y) :=
  O.apply_normalFormField y

@[simp] lemma apply_zero_eq_zero : O.linearEquiv (0 : Fin d → ℝ) = 0 := O.linearEquiv.map_zero

protected def refl (lam d : ℕ) : NormalFormSymmetry lam d where
  linearEquiv := ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)
  normalFormQuadratic_apply_eq _ := rfl
  apply_normalFormField _ := rfl

@[simp] lemma refl_apply (y : Fin d → ℝ) : (NormalFormSymmetry.refl lam d).linearEquiv y = y := rfl

protected def symm : NormalFormSymmetry lam d where
  linearEquiv := O.linearEquiv.symm
  normalFormQuadratic_apply_eq y := by
    conv_rhs => rw [← O.linearEquiv.apply_symm_apply y]
    exact (O.normalFormQuadratic_apply_eq _).symm
  apply_normalFormField y := by
    apply O.linearEquiv.injective
    rw [O.linearEquiv.apply_symm_apply]
    exact ((O.apply_normalFormField (O.linearEquiv.symm y)).trans (by rw [O.linearEquiv.apply_symm_apply])).symm

@[simp] lemma symm_apply_apply (y : Fin d → ℝ) : O.symm.linearEquiv (O.linearEquiv y) = y := O.linearEquiv.symm_apply_apply y

@[simp] lemma apply_symm_apply (y : Fin d → ℝ) : O.linearEquiv (O.symm.linearEquiv y) = y := O.linearEquiv.apply_symm_apply y

lemma symm_linearEquiv : O.symm.linearEquiv = O.linearEquiv.symm := rfl

def hyperplaneReflection (lam : ℕ) (u : Fin d → ℝ) (s : ℝ) (hs : ∀ i, normalFormSign lam i * u i = s * u i) :
    NormalFormSymmetry lam d where
  linearEquiv := CriticalValueRearrangement.hyperplaneReflection u
  normalFormQuadratic_apply_eq y := by
    rw [hyperplaneReflection_apply, normalFormQuadratic_sub_smul hs]
    by_cases hu : u ⬝ᵥ u = 0
    · rw [hu]; simp
    · field_simp; ring
  apply_normalFormField y := by
    ext i
    rw [hyperplaneReflection_apply, hyperplaneReflection_apply, normalFormField_dotProduct hs, Pi.sub_apply, normalFormField_apply,
      normalFormField_apply, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    linear_combination (2 * (y ⬝ᵥ u) / (u ⬝ᵥ u)) * hs i

@[simp] lemma hyperplaneReflection_apply_eq_sub_smul (lam : ℕ) (u : Fin d → ℝ) (s : ℝ)
    (hs : ∀ i, normalFormSign lam i * u i = s * u i)
    (x : Fin d → ℝ) :
    (NormalFormSymmetry.hyperplaneReflection lam u s hs).linearEquiv x = x - (2 * (x ⬝ᵥ u) / (u ⬝ᵥ u)) • u := rfl

end NormalFormSymmetry

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace QuadraticFormChart

variable {F : M → ℝ} {p : M} {lam : ℕ} (Ψ : QuadraticFormChart I F p lam)
  (O : NormalFormSymmetry lam (Module.finrank ℝ E))

def transSymmetry : QuadraticFormChart I F p lam where
  chart := Ψ.chart.transHomeomorph O.linearEquiv.toHomeomorph
  mem_source := by
    rw [OpenPartialHomeomorph.transHomeomorph_source]; exact Ψ.mem_source
  apply_eq_zero := by
    rw [OpenPartialHomeomorph.transHomeomorph_apply, comp_apply, Ψ.apply_eq_zero,
      ContinuousLinearEquiv.coe_toHomeomorph, map_zero]
  contMDiffOn := by
    rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.transHomeomorph_apply,
      ContinuousLinearEquiv.coe_toHomeomorph]
    exact (O.linearEquiv : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).contMDiff.comp_contMDiffOn
      Ψ.contMDiffOn
  contMDiffOn_symm := by
    rw [OpenPartialHomeomorph.transHomeomorph_target, OpenPartialHomeomorph.transHomeomorph_symm_apply,
      ContinuousLinearEquiv.coe_symm_toHomeomorph]
    exact Ψ.contMDiffOn_symm.comp
      (O.linearEquiv.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).contMDiff.contMDiffOn
      fun _ hy => hy
  eq_add_normalFormQuadratic x hx := by
    rw [OpenPartialHomeomorph.transHomeomorph_source] at hx
    rw [OpenPartialHomeomorph.transHomeomorph_apply, comp_apply, ContinuousLinearEquiv.coe_toHomeomorph,
      O.normalFormQuadratic_map]
    exact Ψ.eq_add_normalFormQuadratic x hx

@[simp] lemma transSymmetry_chart_apply (x : M) : (Ψ.transSymmetry O).chart x = O.linearEquiv (Ψ.chart x) := rfl

lemma coe_transSymmetry_chart : ⇑(Ψ.transSymmetry O).chart = O.linearEquiv ∘ Ψ.chart := rfl

@[simp] lemma transSymmetry_chart_source : (Ψ.transSymmetry O).chart.source = Ψ.chart.source := rfl

lemma transSymmetry_chart_target : (Ψ.transSymmetry O).chart.target = O.linearEquiv.symm ⁻¹' Ψ.chart.target := rfl

@[simp] lemma transSymmetry_chart_symm_apply (y : Fin (Module.finrank ℝ E) → ℝ) :
    (Ψ.transSymmetry O).chart.symm y = Ψ.chart.symm (O.symm.linearEquiv y) := rfl

theorem mfderiv_transSymmetry_chart {x : M} (hx : x ∈ Ψ.chart.source) :
    mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) (Ψ.transSymmetry O).chart x =
      (O.linearEquiv : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).comp
        (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) Ψ.chart x) := by
  rw [coe_transSymmetry_chart]
  exact (O.linearEquiv.hasMFDerivAt.comp x (Ψ.mdifferentiableAt_chart hx).hasMFDerivAt).mfderiv

theorem mfderiv_transSymmetry_chart_apply {x : M} (hx : x ∈ Ψ.chart.source) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) (Ψ.transSymmetry O).chart x v =
      O.linearEquiv (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) Ψ.chart x v) := by
  rw [Ψ.mfderiv_transSymmetry_chart O hx]; rfl

theorem mfderiv_transSymmetry_chart_eq_normalFormField {ξ : (x : M) → TangentSpace I x}
    (hΨ : ∀ x ∈ Ψ.chart.source,
      mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) Ψ.chart x (ξ x) = normalFormField lam (Ψ.chart x))
    {x : M} (hx : x ∈ Ψ.chart.source) :
    mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) (Ψ.transSymmetry O).chart x (ξ x) =
      normalFormField lam ((Ψ.transSymmetry O).chart x) := by
  rw [Ψ.mfderiv_transSymmetry_chart_apply O hx, hΨ x hx, transSymmetry_chart_apply, O.map_normalFormField]

end QuadraticFormChart

namespace GradientSlabData

variable [IsManifold I ∞ M] (S : GradientSlabData I M) {p : M} {lam : ℕ}

namespace AdaptedChart

variable {S} (Ψ : S.AdaptedChart p lam) (O : NormalFormSymmetry lam (Module.finrank ℝ E))

def transSymmetry : S.AdaptedChart p lam where
  toQuadraticFormChart := Ψ.toQuadraticFormChart.transSymmetry O
  mfderiv_vectorField_eq _ hx := Ψ.toQuadraticFormChart.mfderiv_transSymmetry_chart_eq_normalFormField O Ψ.mfderiv_vectorField_eq hx
  source_subset_preimage_Icc := Ψ.source_subset_preimage_Icc

@[simp] lemma transSymmetry_chart_apply (x : M) : (Ψ.transSymmetry O).chart x = O.linearEquiv (Ψ.chart x) := rfl

lemma coe_transSymmetry_chart : ⇑(Ψ.transSymmetry O).chart = O.linearEquiv ∘ Ψ.chart := rfl

@[simp] lemma transSymmetry_chart_source : (Ψ.transSymmetry O).chart.source = Ψ.chart.source := rfl

lemma transSymmetry_chart_target : (Ψ.transSymmetry O).chart.target = O.linearEquiv.symm ⁻¹' Ψ.chart.target := rfl

@[simp] lemma transSymmetry_chart_symm_apply (y : Fin (Module.finrank ℝ E) → ℝ) :
    (Ψ.transSymmetry O).chart.symm y = Ψ.chart.symm (O.symm.linearEquiv y) := rfl

lemma transSymmetry_toNormalFormChart : (Ψ.transSymmetry O).toQuadraticFormChart = Ψ.toQuadraticFormChart.transSymmetry O := rfl

end AdaptedChart

end GradientSlabData

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
