import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.Module.FiniteDimension
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.ParametricIntervalIntegral

open scoped Topology ContDiff
open Set Filter MeasureTheory intervalIntegral

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}

def integralRemainderCoeff (g : E → ℝ) (x₀ x v w : E) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) * fderiv ℝ (fderiv ℝ g) (x₀ + t • (x - x₀)) v w

lemma continuous_fderiv_fderiv (hg : ContDiff ℝ 2 g) : Continuous (fderiv ℝ (fderiv ℝ g)) :=
  (hg.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero

lemma continuous_integralRemainderIntegrand (hg : ContDiff ℝ 2 g) (x₀ x v w : E) :
    Continuous fun t : ℝ => (1 - t) * fderiv ℝ (fderiv ℝ g) (x₀ + t • (x - x₀)) v w := by
  have h2 := continuous_fderiv_fderiv hg
  fun_prop

lemma intervalIntegrable_integralRemainderIntegrand (hg : ContDiff ℝ 2 g) (x₀ x v w : E) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => (1 - t) * fderiv ℝ (fderiv ℝ g) (x₀ + t • (x - x₀)) v w)
      volume a b :=
  (continuous_integralRemainderIntegrand hg x₀ x v w).intervalIntegrable a b

section

variable (hg : ContDiff ℝ 2 g) (x₀ x : E)
include hg

lemma integralRemainderCoeff_add_left (v₁ v₂ w : E) :
    integralRemainderCoeff g x₀ x (v₁ + v₂) w = integralRemainderCoeff g x₀ x v₁ w + integralRemainderCoeff g x₀ x v₂ w := by
  unfold integralRemainderCoeff
  rw [← intervalIntegral.integral_add (intervalIntegrable_integralRemainderIntegrand hg _ _ _ _ _ _)
    (intervalIntegrable_integralRemainderIntegrand hg _ _ _ _ _ _)]
  congr 1; ext t
  simp only [map_add, ContinuousLinearMap.add_apply]
  ring

omit hg in
lemma integralRemainderCoeff_smul_left (c : ℝ) (v w : E) :
    integralRemainderCoeff g x₀ x (c • v) w = c • integralRemainderCoeff g x₀ x v w := by
  unfold integralRemainderCoeff
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  congr 1; ext t
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma integralRemainderCoeff_add_right (v w₁ w₂ : E) :
    integralRemainderCoeff g x₀ x v (w₁ + w₂) = integralRemainderCoeff g x₀ x v w₁ + integralRemainderCoeff g x₀ x v w₂ := by
  unfold integralRemainderCoeff
  rw [← intervalIntegral.integral_add (intervalIntegrable_integralRemainderIntegrand hg _ _ _ _ _ _)
    (intervalIntegrable_integralRemainderIntegrand hg _ _ _ _ _ _)]
  congr 1; ext t
  simp only [map_add]
  ring

omit hg in
lemma integralRemainderCoeff_smul_right (c : ℝ) (v w : E) :
    integralRemainderCoeff g x₀ x v (c • w) = c • integralRemainderCoeff g x₀ x v w := by
  unfold integralRemainderCoeff
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  congr 1; ext t
  simp only [map_smul, smul_eq_mul]
  ring

variable [FiniteDimensional ℝ E]

def integralRemainderForm : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (integralRemainderCoeff g x₀ x) (integralRemainderCoeff_add_left hg x₀ x)
        (integralRemainderCoeff_smul_left x₀ x) (integralRemainderCoeff_add_right hg x₀ x)
        (integralRemainderCoeff_smul_right x₀ x))

@[simp] lemma integralRemainderForm_apply (v w : E) : integralRemainderForm hg x₀ x v w = integralRemainderCoeff g x₀ x v w := rfl

end

variable [FiniteDimensional ℝ E]

theorem eq_add_fderiv_add_integralRemainderForm (hg : ContDiff ℝ 2 g) (x₀ x : E) :
    g x = g x₀ + fderiv ℝ g x₀ (x - x₀) + integralRemainderForm hg x₀ x (x - x₀) (x - x₀) := by
  rw [integralRemainderForm_apply, integralRemainderCoeff]
  set v := x - x₀ with hv
  have hγ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x₀ + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
  have hd1 : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hd2 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hh : ∀ t : ℝ, HasDerivAt (fun t : ℝ => g (x₀ + t • v)) (fderiv ℝ g (x₀ + t • v) v) t :=
    fun t => (hd1 _).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hh' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => fderiv ℝ g (x₀ + t • v) v)
      (fderiv ℝ (fderiv ℝ g) (x₀ + t • v) v v) t := fun t => by
    have := ((hd2 _).hasFDerivAt.comp_hasDerivAt t (hγ t)).clm_apply (hasDerivAt_const t v)
    simpa using this
  have hk : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => g (x₀ + t • v) + (1 - t) * fderiv ℝ g (x₀ + t • v) v)
      ((1 - t) * fderiv ℝ (fderiv ℝ g) (x₀ + t • v) v v) t := fun t => by
    have h1t : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := (hasDerivAt_id t).const_sub 1
    exact ((hh t).add (h1t.mul (hh' t))).congr_deriv (by ring)
  have hftc := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) (fun t _ => hk t)
    (intervalIntegrable_integralRemainderIntegrand hg x₀ x v v 0 1)
  simp only [zero_smul, add_zero, one_smul, sub_self, zero_mul, sub_zero, one_mul] at hftc
  rw [hftc]
  have : x₀ + v = x := by rw [hv]; abel
  rw [this]
  ring

theorem integralRemainderForm_self (hg : ContDiff ℝ 2 g) (x₀ : E) :
    integralRemainderForm hg x₀ x₀ = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ g) x₀ := by
  ext v w
  simp only [integralRemainderForm_apply, integralRemainderCoeff, sub_self, smul_zero, add_zero,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
    _root_.intervalIntegrable_const (continuous_id'.intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  norm_num

theorem integralRemainderForm_symm (hg : ContDiff ℝ 2 g) (x₀ x v w : E) :
    integralRemainderForm hg x₀ x v w = integralRemainderForm hg x₀ x w v := by
  simp only [integralRemainderForm_apply, integralRemainderCoeff]
  congr 1; ext t
  rw [(hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w]

theorem contDiff_integralRemainderForm {n : ℕ∞} (hg : ContDiff ℝ (n + 2) g) (x₀ : E) :
    ContDiff ℝ n (fun x => integralRemainderForm (hg.of_le (by simp)) x₀ x) := by
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_clm_apply_iff]
  intro w
  change ContDiff ℝ n fun x => integralRemainderCoeff g x₀ x v w
  unfold integralRemainderCoeff
  apply contDiff_intervalIntegral_of_contDiff_uncurry
  have h2 : ContDiff ℝ n (fderiv ℝ (fderiv ℝ g)) := by
    have := (hg.fderiv_right (m := n + 1) (by rw [add_assoc, one_add_one_eq_two])).fderiv_right
      (m := n) le_rfl
    exact this
  have : ContDiff ℝ n (Function.uncurry fun (x : E) (t : ℝ) =>
      (1 - t) * fderiv ℝ (fderiv ℝ g) (x₀ + t • (x - x₀)) v w) := by
    have hlin : ContDiff ℝ n (fun p : E × ℝ => x₀ + p.2 • (p.1 - x₀)) := by fun_prop
    have := ((h2.comp hlin).clm_apply (contDiff_const (c := v))).clm_apply
      (contDiff_const (c := w))
    exact (contDiff_const.sub contDiff_snd).mul this
  exact this

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
