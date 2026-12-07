import MonopoleEquations.RoundFourSphere.SquareIntegrableIntegrationByParts
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChiralAdjointL2Kernel

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem star_mul_self_components_of_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) :
    star k.1 * k.1 = 1 ∧ k.1 * star k.1 = 1 ∧ star k.2.1 * k.2.1 = 1 ∧ k.2.1 * star k.2.1 = 1 ∧
    star k.2.2 * k.2.2 = 1 ∧ k.2.2 * star k.2.2 = 1 := by
  have h1 := Unitary.star_mul_self_of_mem hk
  have h2 := Unitary.mul_star_self_of_mem hk
  exact ⟨congrArg (fun p : SpinGaugeMonoid r s => p.1) h1, congrArg (fun p : SpinGaugeMonoid r s => p.1) h2,
    congrArg (fun p : SpinGaugeMonoid r s => p.2.1) h1, congrArg (fun p : SpinGaugeMonoid r s => p.2.1) h2,
    congrArg (fun p : SpinGaugeMonoid r s => p.2.2) h1, congrArg (fun p : SpinGaugeMonoid r s => p.2.2) h2⟩

theorem norm_quaternionMul_mul_groupAction_apply (hP : P.IsQuaternionicUnitary) {a : ℍ} {g : GaugeAmbientAlgebra r s} (ha : star a * a = 1) (hg : star g * g = 1)
    (w : V) : ‖(P.quaternionMul a * P.groupAction g) w‖ = ‖w‖ := by
  have h1 : ∀ x : V, ‖P.quaternionMul a x‖ = ‖x‖ := fun x => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hP.inner_quaternionMul_left, ← ContinuousLinearMap.mul_apply, ← hP.quaternionMul_mul, ha,
      hP.quaternionMul_one, ContinuousLinearMap.one_apply]
  have h2 : ∀ x : V, ‖P.groupAction g x‖ = ‖x‖ := fun x => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, hg,
      hP.groupAction_one, ContinuousLinearMap.one_apply]
  rw [ContinuousLinearMap.mul_apply, h1, h2]

theorem quaternionMul_mul_groupAction_apply_star (hP : P.IsQuaternionicUnitary) {a : ℍ} {g : GaugeAmbientAlgebra r s} (ha : a * star a = 1) (hg : g * star g = 1)
    (w : V) : (P.quaternionMul a * P.groupAction g) ((P.quaternionMul (star a) * P.groupAction (star g)) w) = w := by
  have e : (P.quaternionMul a * P.groupAction g) * (P.quaternionMul (star a) * P.groupAction (star g)) = 1 := by
    rw [mul_assoc, ← mul_assoc (P.groupAction g), hP.groupAction_commute_quaternionMul, mul_assoc, ← hP.groupAction_mul, hg, hP.groupAction_one, mul_one,
      ← hP.quaternionMul_mul, ha, hP.quaternionMul_one]
  rw [← ContinuousLinearMap.mul_apply, e, ContinuousLinearMap.one_apply]

variable [FiniteDimensional ℝ V]

def quaternionStarCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star, map_add' := star_add, map_smul' := fun c x => by ext <;> simp }

theorem quaternionStarCLM_apply (q : ℍ) : quaternionStarCLM q = star q := rfl

def algebraStarCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star, map_add' := star_add, map_smul' := fun c x => by
      refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
      · ext <;> simp
      · apply Complex.ext <;> simp }

theorem algebraStarCLM_apply (g : GaugeAmbientAlgebra r s) : algebraStarCLM g = star g := rfl

theorem negativeAction_clutchingTransition_unitary [Fact ChiralOperatorConformalCovariance] (hP : P.IsQuaternionicUnitary) (τ : GaugeFactor r s → ℝ) {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) :
    ContDiffOn ℝ ∞ (fun y => P.negativeAction (star (clutchingTransition v.clutchingMap y))) {0}ᶜ ∧
    ∀ y, y ≠ 0 → (∀ w, ‖P.negativeAction (clutchingTransition v.clutchingMap y) w‖ = ‖w‖) ∧
      ∀ w, P.negativeAction (clutchingTransition v.clutchingMap y) (P.negativeAction (star (clutchingTransition v.clutchingMap y)) w) = w := by
  obtain ⟨⟨hk, hku⟩, -⟩ := (Fact.out : ChiralOperatorConformalCovariance) r s V P τ hP v hv
  refine ⟨?_, fun y hy => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun y => quaternionStarCLM (clutchingTransition v.clutchingMap y).2.1) {0}ᶜ :=
      quaternionStarCLM.contDiff.comp_contDiffOn hk.snd.fst
    have h2 : ContDiffOn ℝ ∞ (fun y => algebraStarCLM (clutchingTransition v.clutchingMap y).2.2) {0}ᶜ :=
      (algebraStarCLM (r := r) (s := s)).contDiff.comp_contDiffOn hk.snd.snd
    exact (P.quaternionMul.contDiff.comp_contDiffOn h1).clm_comp (hP.contDiff_groupAction.comp_contDiffOn h2)
  · obtain ⟨-, -, a1, a2, g1, g2⟩ := star_mul_self_components_of_mem_unitary (hku y hy)
    exact ⟨norm_quaternionMul_mul_groupAction_apply hP a1 g1, quaternionMul_mul_groupAction_apply_star hP a2 g2⟩

theorem positiveAction_clutchingTransition_unitary [Fact ChiralOperatorConformalCovariance] (hP : P.IsQuaternionicUnitary) (τ : GaugeFactor r s → ℝ) {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) :
    ContDiffOn ℝ ∞ (fun y => P.positiveAction (star (clutchingTransition v.clutchingMap y))) {0}ᶜ ∧
    ∀ y, y ≠ 0 → (∀ w, ‖P.positiveAction (clutchingTransition v.clutchingMap y) w‖ = ‖w‖) ∧
      ∀ w, P.positiveAction (clutchingTransition v.clutchingMap y) (P.positiveAction (star (clutchingTransition v.clutchingMap y)) w) = w := by
  obtain ⟨⟨hk, hku⟩, -⟩ := (Fact.out : ChiralOperatorConformalCovariance) r s V P τ hP v hv
  refine ⟨?_, fun y hy => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun y => quaternionStarCLM (clutchingTransition v.clutchingMap y).1) {0}ᶜ :=
      quaternionStarCLM.contDiff.comp_contDiffOn hk.fst
    have h2 : ContDiffOn ℝ ∞ (fun y => algebraStarCLM (clutchingTransition v.clutchingMap y).2.2) {0}ᶜ :=
      (algebraStarCLM (r := r) (s := s)).contDiff.comp_contDiffOn hk.snd.snd
    exact (P.quaternionMul.contDiff.comp_contDiffOn h1).clm_comp (hP.contDiff_groupAction.comp_contDiffOn h2)
  · obtain ⟨a1, a2, -, -, g1, g2⟩ := star_mul_self_components_of_mem_unitary (hku y hy)
    exact ⟨norm_quaternionMul_mul_groupAction_apply hP a1 g1, quaternionMul_mul_groupAction_apply_star hP a2 g2⟩

theorem chiralOperatorAdjoint_add_smul (A : GaugePotential r s) {u w : RealFourSpace → V} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (c : ℝ)
    (y : RealFourSpace) : P.chiralOperatorAdjoint Frame.flat A (fun x => u x + c • w x) y =
      P.chiralOperatorAdjoint Frame.flat A u y + c • P.chiralOperatorAdjoint Frame.flat A w y := by
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply]
  rw [firstOrderOperator_add_smul _ _ (hu.differentiable (by simp) y) (hw.differentiable (by simp) y)]
  rw [neg_add, smul_neg]

end ChiralAdjointL2Kernel
end MonopoleEquations
