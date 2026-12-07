import MonopoleEquations.RoundFourSphere.UnitaryClutchingActions
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChiralAdjointL2Kernel

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def ContinuousSqIntegrable (u : RealFourSpace → V) : Prop := Continuous u ∧ Integrable fun y => ‖u y‖ ^ 2

theorem continuousSqIntegrable_zero : ContinuousSqIntegrable (0 : RealFourSpace → V) := ⟨continuous_const, by simpa using integrable_zero RealFourSpace ℝ volume⟩

theorem continuousSqIntegrable_add_smul {u u' : RealFourSpace → V} (hu : ContinuousSqIntegrable u) (hu' : ContinuousSqIntegrable u') (c : ℝ) :
    ContinuousSqIntegrable fun y => u y + c • u' y := by
  refine ⟨hu.1.add (hu'.1.const_smul c), ?_⟩
  refine ((hu.2.const_mul 2).add (hu'.2.const_mul (2 * c ^ 2))).mono'
    ((hu.1.add (hu'.1.const_smul c)).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := norm_add_le (u y) (c • u' y)
  rw [norm_smul, Real.norm_eq_abs] at h1
  have h2 : 0 ≤ ‖u y + c • u' y‖ := norm_nonneg _
  have h3 : |c| ^ 2 = c ^ 2 := sq_abs c
  show ‖u y + c • u' y‖ ^ 2 ≤ 2 * ‖u y‖ ^ 2 + 2 * c ^ 2 * ‖u' y‖ ^ 2
  nlinarith [sq_nonneg (‖u y‖ - |c| * ‖u' y‖), norm_nonneg (u y), norm_nonneg (u' y), abs_nonneg c,
    mul_nonneg (abs_nonneg c) (norm_nonneg (u' y))]

theorem integral_mul_inner_add_smul_right {w : RealFourSpace → ℝ} (hw : Continuous w) {M : ℝ} (hM : ∀ y, |w y| ≤ M) {g u u' : RealFourSpace → V}
    (hg : ContinuousSqIntegrable g) (hu : ContinuousSqIntegrable u) (hu' : ContinuousSqIntegrable u') (c : ℝ) :
    ∫ y, w y * ⟪g y, u y + c • u' y⟫ = (∫ y, w y * ⟪g y, u y⟫) + c * ∫ y, w y * ⟪g y, u' y⟫ := by
  have i1 := integrable_mul_inner hw.aestronglyMeasurable hM hg.1.aestronglyMeasurable
    hu.1.aestronglyMeasurable hg.2 hu.2
  have i2 := (integrable_mul_inner hw.aestronglyMeasurable hM hg.1.aestronglyMeasurable
    hu'.1.aestronglyMeasurable hg.2 hu'.2).const_mul c
  rw [← integral_const_mul, ← integral_add i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [inner_add_right, real_inner_smul_right]
  ring

theorem integral_mul_inner_add_smul_left {w : RealFourSpace → ℝ} (hw : Continuous w) {M : ℝ} (hM : ∀ y, |w y| ≤ M) {g u u' : RealFourSpace → V}
    (hg : ContinuousSqIntegrable g) (hu : ContinuousSqIntegrable u) (hu' : ContinuousSqIntegrable u') (c : ℝ) :
    ∫ y, w y * ⟪u y + c • u' y, g y⟫ = (∫ y, w y * ⟪u y, g y⟫) + c * ∫ y, w y * ⟪u' y, g y⟫ := by
  simpa only [real_inner_comm (g _)] using integral_mul_inner_add_smul_right hw hM hg hu hu' c

theorem apply_eq_zero_of_integral_eq_zero {f : RealFourSpace → ℝ} (hc : Continuous f) (h0 : ∀ y, 0 ≤ f y) (hi : Integrable f)
    (h : ∫ y, f y = 0) (y : RealFourSpace) : f y = 0 := by
  have h1 := (integral_eq_zero_iff_of_nonneg (fun y => h0 y) hi).1 h
  have h2 := (Continuous.ae_eq_iff_eq (μ := volume) hc continuous_zero).1 h1
  exact congrFun h2 y

theorem roundConformalFactor_pos (y : RealFourSpace) : 0 < roundConformalFactor y := by unfold roundConformalFactor; positivity
theorem continuous_roundConformalFactor_inv : Continuous fun y : RealFourSpace => (roundConformalFactor y)⁻¹ :=
  (((continuous_const.add (continuous_norm.pow 2)).div_const 2)).inv₀ fun y => (roundConformalFactor_pos y).ne'
theorem abs_roundConformalFactor_inv_le_two (y : RealFourSpace) : |(roundConformalFactor y)⁻¹| ≤ 2 := by
  rw [abs_of_pos (inv_pos.2 (roundConformalFactor_pos y))]
  unfold roundConformalFactor
  rw [inv_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖y‖]

def weightedInnerDual (Zs : Submodule ℝ (RealFourSpace → V)) (hZ : ∀ k ∈ Zs, ContinuousSqIntegrable k) (w : RealFourSpace → ℝ) (hw : Continuous w) (M : ℝ)
    (hM : ∀ y, |w y| ≤ M) (g : RealFourSpace → V) (hg : ContinuousSqIntegrable g) : Module.Dual ℝ Zs where
  toFun k := ∫ y, w y * ⟪g y, (k : RealFourSpace → V) y⟫
  map_add' k k' := by
    have := integral_mul_inner_add_smul_right hw hM hg (hZ k k.2) (hZ k' k'.2) 1
    simpa using this
  map_smul' c k := by
    have := integral_mul_inner_add_smul_right hw hM hg continuousSqIntegrable_zero (hZ k k.2) c
    simpa using this

theorem weightedInnerDual_apply (Zs : Submodule ℝ (RealFourSpace → V)) (hZ : ∀ k ∈ Zs, ContinuousSqIntegrable k) (w : RealFourSpace → ℝ) (hw : Continuous w)
    (M : ℝ) (hM : ∀ y, |w y| ≤ M) (g : RealFourSpace → V) (hg : ContinuousSqIntegrable g) (k : Zs) :
    weightedInnerDual Zs hZ w hw M hM g hg k = ∫ y, w y * ⟪g y, (k : RealFourSpace → V) y⟫ := rfl

def invConformalWeightedForm (Zs : Submodule ℝ (RealFourSpace → V)) (hZ : ∀ k ∈ Zs, ContinuousSqIntegrable k) : Zs →ₗ[ℝ] Module.Dual ℝ Zs where
  toFun u := weightedInnerDual Zs hZ (fun y => (roundConformalFactor y)⁻¹) continuous_roundConformalFactor_inv 2 abs_roundConformalFactor_inv_le_two u (hZ u u.2)
  map_add' u u' := by
    ext k
    have := integral_mul_inner_add_smul_left continuous_roundConformalFactor_inv abs_roundConformalFactor_inv_le_two (hZ k k.2) (hZ u u.2) (hZ u' u'.2) 1
    simpa [weightedInnerDual_apply] using this
  map_smul' c u := by
    ext k
    have := integral_mul_inner_add_smul_left continuous_roundConformalFactor_inv abs_roundConformalFactor_inv_le_two (hZ k k.2) continuousSqIntegrable_zero (hZ u u.2) c
    simpa [weightedInnerDual_apply] using this

theorem invConformalWeightedForm_apply (Zs : Submodule ℝ (RealFourSpace → V)) (hZ : ∀ k ∈ Zs, ContinuousSqIntegrable k) (u k : Zs) :
    invConformalWeightedForm Zs hZ u k = ∫ y, (roundConformalFactor y)⁻¹ * ⟪(u : RealFourSpace → V) y, (k : RealFourSpace → V) y⟫ := rfl

theorem invConformalWeightedForm_surjective (Zs : Submodule ℝ (RealFourSpace → V)) [FiniteDimensional ℝ Zs] (hZ : ∀ k ∈ Zs, ContinuousSqIntegrable k) :
    Function.Surjective (invConformalWeightedForm Zs hZ) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h0 : invConformalWeightedForm Zs hZ u u = 0 := by rw [hu]; rfl
  rw [invConformalWeightedForm_apply] at h0
  have hg := hZ u u.2
  have hz := apply_eq_zero_of_integral_eq_zero (f := fun y => (roundConformalFactor y)⁻¹ * ⟪(u : RealFourSpace → V) y, (u : RealFourSpace → V) y⟫)
    (continuous_roundConformalFactor_inv.mul (hg.1.inner hg.1))
    (fun y => mul_nonneg (inv_pos.2 (roundConformalFactor_pos y)).le real_inner_self_nonneg)
    (integrable_mul_inner continuous_roundConformalFactor_inv.aestronglyMeasurable abs_roundConformalFactor_inv_le_two hg.1.aestronglyMeasurable
      hg.1.aestronglyMeasurable hg.2 hg.2) h0
  ext y
  have := hz y
  rw [mul_eq_zero, inv_eq_zero] at this
  rcases this with h | h
  · exact absurd h (roundConformalFactor_pos y).ne'
  · simpa using inner_self_eq_zero.1 h

end ChiralAdjointL2Kernel
end MonopoleEquations
