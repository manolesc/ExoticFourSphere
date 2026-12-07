import MonopoleEquations.CuspNeckDensities.NeckPotential
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TotalInteractionProfile
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.LongNeckCharts

theorem isSmoothNear_of_contDiff {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} (h : ContDiff ℝ ∞ f) (x : A) : IsSmoothNear f x :=
  Filter.Eventually.of_forall fun _ => h.contDiffAt

theorem isSmoothNear_deriv {f : ℝ → ℝ} {x : ℝ} (h : IsSmoothNear f x) : IsSmoothNear (deriv f) x := by
  obtain ⟨t, ht, ho, hx⟩ := _root_.eventually_nhds_iff.mp h
  have hc : ContDiffOn ℝ ∞ f t := fun y hy => (ht y hy).contDiffWithinAt
  have hd : ContDiffOn ℝ ∞ (deriv f) t := hc.deriv_of_isOpen ho (by simp)
  filter_upwards [ho.mem_nhds hx] with y hy using hd.contDiffAt (ho.mem_nhds hy)

theorem isSmoothNear_comp {f : ℝ → ℝ} {u : ℂ → ℝ} {z : ℂ} (hu : ContDiff ℝ ∞ u) (hf : IsSmoothNear f (u z)) :
    IsSmoothNear (fun y => f (u y)) z := by
  have : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f (u y) := (hu.continuous.tendsto z).eventually hf
  filter_upwards [this] with y hy using hy.comp y hu.contDiffAt

theorem isSmoothNear_add_const {f : ℝ → ℝ} {x : ℝ} (c : ℝ) (h : IsSmoothNear f x) : IsSmoothNear (fun y => f y + c) x := by
  filter_upwards [h] with y hy using hy.add contDiffAt_const

theorem deriv_deriv_add {f g : ℝ → ℝ} {x : ℝ} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) :
    deriv (deriv (fun y => f y + g y)) x = deriv (deriv f) x + deriv (deriv g) x := by
  have e : deriv (fun y => f y + g y) =ᶠ[𝓝 x] fun y => deriv f y + deriv g y := by
    filter_upwards [hf, hg] with y a b
    exact deriv_add (a.differentiableAt (by simp)) (b.differentiableAt (by simp))
  rw [e.deriv_eq]
  exact deriv_add ((isSmoothNear_deriv hf).self_of_nhds.differentiableAt (by simp))
    ((isSmoothNear_deriv hg).self_of_nhds.differentiableAt (by simp))

theorem deriv_deriv_eq_of_eventuallyEq_reflect {F : ℝ → ℝ} {a x : ℝ} (h : F =ᶠ[𝓝 x] fun y => F (a - y)) :
    deriv (deriv F) x = deriv (deriv F) (a - x) := by
  rw [h.deriv.deriv_eq]
  have e : deriv (fun y => F (a - y)) = fun y => -deriv F (a - y) := funext fun y => deriv_comp_const_sub F a y
  rw [e, deriv.fun_neg, deriv_comp_const_sub (deriv F) a x, neg_neg]

def totalInteractionProfile (A l' y : ℝ) : ℝ := selfInteractionTerm A (2 * l' + 2 * A)⁻¹ y + farInteractionTerm A (2 * l' + 2 * A)⁻¹ y

theorem inv_two_mul_add_pos_and_mul_eq_one {A l' : ℝ} (hA : 0 < A) (hl' : 0 < l') : 0 < (2 * l' + 2 * A)⁻¹ ∧
    (2 * l' + 2 * A)⁻¹ * (2 * l' + 2 * A) = 1 := by
  have hT : 0 < 2 * l' + 2 * A := by positivity
  exact ⟨inv_pos.mpr hT, inv_mul_cancel₀ hT.ne'⟩

theorem totalInteractionProfile_eq_reflect [Fact ProfileFunctionProperties] {A l' x : ℝ} (hA : 0 < A) (hl' : 0 < l') (h0 : -A < x) (h1 : x < 2 * l' + A) :
    totalInteractionProfile A l' x = totalInteractionProfile A l' (2 * l' - x) := by
  obtain ⟨t0, tT⟩ := inv_two_mul_add_pos_and_mul_eq_one hA hl'
  set t := (2 * l' + 2 * A)⁻¹ with ht
  have a1 : t * A < 1 := by nlinarith
  have a2 : t * (A + x) < 1 := by nlinarith
  have a3 : t * (A + (2 * l' - x)) < 1 := by nlinarith
  unfold totalInteractionProfile
  rw [← ht, selfInteractionTerm_add_farInteractionTerm hA t0 a1 (by linarith) a2, selfInteractionTerm_add_farInteractionTerm hA t0 a1 (by linarith) a3]
  have : π * (t * (A + (2 * l' - x))) = π - π * (t * (A + x)) := by
    have : t * (A + (2 * l' - x)) = 1 - t * (A + x) := by linarith
    rw [this]; ring
  rw [this, Real.sin_pi_sub]

theorem inv_sq_le_deriv_deriv_totalInteractionProfile [Fact ProfileFunctionProperties] {A l' x : ℝ} (hA : 0 < A) (hl' : 0 < l') (h0 : -A < x) (h1 : x < 2 * l' + A) :
    IsSmoothNear (totalInteractionProfile A l') x ∧ ((A + x) ^ 2)⁻¹ ≤ deriv (deriv (totalInteractionProfile A l')) x := by
  have Pf := (@Fact.out ProfileFunctionProperties _)
  obtain ⟨t0, tT⟩ := inv_two_mul_add_pos_and_mul_eq_one hA hl'
  have a2 : (2 * l' + 2 * A)⁻¹ * (A + x) < 1 := by nlinarith
  obtain ⟨g1, g2⟩ := Pf.inv_sq_le_deriv_deriv_ownTerm A (2 * l' + 2 * A)⁻¹ x hA t0.le (by linarith) a2
  obtain ⟨f1, f2⟩ := Pf.deriv_deriv_farTerm_nonneg A (2 * l' + 2 * A)⁻¹ x t0.le (by linarith) a2
  have e : totalInteractionProfile A l' = fun y => selfInteractionTerm A (2 * l' + 2 * A)⁻¹ y + farInteractionTerm A (2 * l' + 2 * A)⁻¹ y := rfl
  refine ⟨?_, ?_⟩
  · rw [e]; filter_upwards [g1, f1] with y a b using a.add b
  · rw [e, deriv_deriv_add g1 f1]; linarith

theorem inv_sq_le_deriv_deriv_totalInteractionProfile_of_mem_Icc [Fact ProfileFunctionProperties] {A l' x : ℝ} (hA : 0 < A) (hl' : 0 < l') (h0 : 0 ≤ x) (h1 : x ≤ 2 * l') :
    IsSmoothNear (totalInteractionProfile A l') x ∧ ((A + x) ^ 2)⁻¹ ≤ deriv (deriv (totalInteractionProfile A l')) x ∧
      ((A + (2 * l' - x)) ^ 2)⁻¹ ≤ deriv (deriv (totalInteractionProfile A l')) x := by
  obtain ⟨s1, b1⟩ := inv_sq_le_deriv_deriv_totalInteractionProfile hA hl' (x := x) (by linarith) (by linarith)
  refine ⟨s1, b1, ?_⟩
  have ho : IsOpen {y : ℝ | -A < y ∧ y < 2 * l' + A} :=
    (isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_id continuous_const)
  have e : totalInteractionProfile A l' =ᶠ[𝓝 x] fun y => totalInteractionProfile A l' (2 * l' - y) := by
    filter_upwards [ho.mem_nhds ⟨by linarith, by linarith⟩] with y hy using totalInteractionProfile_eq_reflect hA hl' hy.1 hy.2
  rw [deriv_deriv_eq_of_eventuallyEq_reflect e]
  exact (inv_sq_le_deriv_deriv_totalInteractionProfile hA hl' (x := 2 * l' - x) (by linarith) (by linarith)).2

end MonopoleEquations.TotalInteractionProfile
