import MonopoleEquations.RoundFourSphere.ModuliChartStatements
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace StereographicSphereFrame

theorem roundConformalFactor_pos (y : RealFourSpace) : 0 < roundConformalFactor y := by unfold roundConformalFactor; positivity

theorem contDiff_roundConformalFactor : ContDiff ℝ ∞ roundConformalFactor := by
  unfold roundConformalFactor
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).div_const 2

theorem contDiff_roundConformalFactor_rpow (p : ℝ) : ContDiff ℝ ∞ fun y => roundConformalFactor y ^ p :=
  contDiff_roundConformalFactor.rpow_const_of_ne fun y => (roundConformalFactor_pos y).ne'

theorem roundConformalFactor_rpow_mul_rpow_neg_eq_one (y : RealFourSpace) : roundConformalFactor y ^ (3 / 2 : ℝ) * roundConformalFactor y ^ (-(3 / 2) : ℝ) = 1 := by
  rw [← Real.rpow_add (roundConformalFactor_pos y)]; norm_num

theorem roundConformalFactor_rpow_neg_mul_self_eq_inv_pow_three (y : RealFourSpace) : roundConformalFactor y ^ (-(3 / 2) : ℝ) * roundConformalFactor y ^ (-(3 / 2) : ℝ) = (roundConformalFactor y ^ 3)⁻¹ := by
  rw [← Real.rpow_add (roundConformalFactor_pos y), show (-(3 / 2) : ℝ) + -(3 / 2) = -(3 : ℕ) by norm_num,
    Real.rpow_neg (roundConformalFactor_pos y).le, Real.rpow_natCast]

theorem inv_roundConformalFactor_pow_three_pos (y : RealFourSpace) : 0 < (roundConformalFactor y ^ 3)⁻¹ := by have := roundConformalFactor_pos y; positivity

theorem continuous_inv_roundConformalFactor_pow_three : Continuous fun y : RealFourSpace => (roundConformalFactor y ^ 3)⁻¹ :=
  (contDiff_roundConformalFactor.continuous.pow 3).inv₀ fun y => (pow_pos (roundConformalFactor_pos y) 3).ne'

theorem integrable_inv_roundConformalFactor_pow_three : Integrable fun y : RealFourSpace => (roundConformalFactor y ^ 3)⁻¹ := by
  have h := (integrable_rpow_neg_one_add_norm_sq (E := RealFourSpace) (μ := volume) (r := 6) (by simp; norm_num)).const_mul 8
  refine h.congr (Eventually.of_forall fun y => ?_)
  have h1 : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  simp only [roundConformalFactor]
  rw [show (-6 / 2 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg h1.le, Real.rpow_natCast]
  field_simp
  ring

theorem stereographicSphere_eq_conf_flat : Frame.stereographicSphere = Frame.flat.conformalRescale roundConformalFactor := rfl

theorem flat_isSmoothOn_univ : Frame.flat.IsSmoothOn univ :=
  ⟨isOpen_univ, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem chiralOperatorAdjoint_stereographicSphere_smul [Fact GaugeConformalChange] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (A : GaugePotential r s) (Ψ : RealFourSpace → V) (hΨ : Differentiable ℝ Ψ) (y : RealFourSpace) :
    P.chiralOperatorAdjoint Frame.stereographicSphere (fun y => roundConformalFactor y • A y) Ψ y =
      roundConformalFactor y ^ (5 / 2 : ℝ) • P.chiralOperatorAdjoint Frame.flat A (fun y => roundConformalFactor y ^ (-(3 / 2) : ℝ) • Ψ y) y := by
  have hΦ : Differentiable ℝ (fun y => roundConformalFactor y ^ (-(3 / 2) : ℝ) • Ψ y) :=
    ((contDiff_roundConformalFactor_rpow _).differentiable (by simp)).smul hΨ
  have h := ((Fact.out : GaugeConformalChange).chiralOperator_conformalRescale (P := P) (A := A) hP flat_isSmoothOn_univ contDiff_roundConformalFactor.contDiffOn
    (fun x _ => roundConformalFactor_pos x) y (mem_univ y) (hΦ y)).2
  have hfun : (fun y => roundConformalFactor y ^ (3 / 2 : ℝ) • roundConformalFactor y ^ (-(3 / 2) : ℝ) • Ψ y) = Ψ := by
    funext y; rw [smul_smul, roundConformalFactor_rpow_mul_rpow_neg_eq_one, one_smul]
  rw [hfun] at h
  exact h

theorem chiralOperatorAdjoint_stereographicSphere_eq_zero_iff [Fact GaugeConformalChange] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (A : GaugePotential r s) (Ψ : RealFourSpace → V) (hΨ : Differentiable ℝ Ψ) :
    (∀ y, P.chiralOperatorAdjoint Frame.stereographicSphere (fun y => roundConformalFactor y • A y) Ψ y = 0) ↔
      ∀ y, P.chiralOperatorAdjoint Frame.flat A (fun y => roundConformalFactor y ^ (-(3 / 2) : ℝ) • Ψ y) y = 0 := by
  refine forall_congr' fun y => ?_
  rw [chiralOperatorAdjoint_stereographicSphere_smul hP A Ψ hΨ y, smul_eq_zero]
  have : roundConformalFactor y ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (roundConformalFactor_pos y) _).ne'
  simp [this]

theorem overlap_originChart_infinityChart_eq_compl_zero {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (T : InversionChartPair X) :
    T.toFiniteAtlas.overlap T.originChartIndex T.infinityChartIndex = {0}ᶜ := by
  ext y
  show y ∈ (T.chart 0).target ∩ (T.chart 0).symm ⁻¹' (T.chart 1).source ↔ y ∈ ({0}ᶜ : Set RealFourSpace)
  rw [T.chart_target_eq_univ 0]
  simp [T.symm_mem_source_iff_ne_zero 0 1 (by decide) y]

theorem negativeActionCocycle_origin_infinity_eq {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {T : InversionChartPair X} {v : TwoChartConnection r s}
    (S : RoundClutchedBundle v P T) : S.bundle.negativeActionCocycle T.originChartIndex T.infinityChartIndex = fun y => P.negativeAction (clutchingTransition v.clutchingMap y) := by
  funext y
  show P.negativeAction (S.bundle.liftedTransition T.originChartIndex T.infinityChartIndex y) = _
  rw [S.transition_eq_clutching]; rfl

def clutchingActionInverse {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
    (g : RealFourSpace → GaugeAmbientAlgebra r s) (y : RealFourSpace) : V →L[ℝ] V := (P.negativeAction (clutchingTransition g y)).inverse

theorem negativeAction_clutchingTransition_isometry_inverse {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
    {T : InversionChartPair X} {v : TwoChartConnection r s} (S : RoundClutchedBundle v P T) (hval : S.bundle.negativeActionCocycle.IsOrthogonalCocycle) :
    ContDiffOn ℝ ∞ (clutchingActionInverse P v.clutchingMap) {0}ᶜ ∧ ∀ y, y ≠ 0 →
      (∀ w, ‖P.negativeAction (clutchingTransition v.clutchingMap y) w‖ = ‖w‖) ∧ ∀ w, P.negativeAction (clutchingTransition v.clutchingMap y) (clutchingActionInverse P v.clutchingMap y w) = w := by
  have hk := negativeActionCocycle_origin_infinity_eq S
  have hov := overlap_originChart_infinityChart_eq_compl_zero T
  have hiso : ∀ y, y ≠ 0 → ∀ w, ‖P.negativeAction (clutchingTransition v.clutchingMap y) w‖ = ‖w‖ := fun y hy w => by
    have := hval.norm_apply_eq T.originChartIndex T.infinityChartIndex y (by rw [hov]; exact hy) w
    rw [hk] at this; exact this
  have heq : ∀ y, y ≠ 0 → ∃ E : V ≃L[ℝ] V, (E : V →L[ℝ] V) = P.negativeAction (clutchingTransition v.clutchingMap y) := fun y hy => by
    have hinj : Function.Injective (P.negativeAction (clutchingTransition v.clutchingMap y)).toLinearMap := by
      intro a b hab
      have h1 := hiso y hy (a - b)
      have hab' : P.negativeAction (clutchingTransition v.clutchingMap y) a = P.negativeAction (clutchingTransition v.clutchingMap y) b := hab
      rw [map_sub, hab', sub_self, norm_zero] at h1
      exact sub_eq_zero.mp (norm_eq_zero.mp h1.symm)
    have hsurj := LinearMap.injective_iff_surjective.mp hinj
    exact ⟨(LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).toContinuousLinearEquiv, by ext w; rfl⟩
  refine ⟨?_, fun y hy => ⟨hiso y hy, fun w => ?_⟩⟩
  · intro y hy
    obtain ⟨E, hE⟩ := heq y hy
    have hsm : ContDiffAt ℝ ∞ (fun y => P.negativeAction (clutchingTransition v.clutchingMap y)) y := by
      have := (hval.contDiffOn T.originChartIndex T.infinityChartIndex).contDiffAt (by rw [hov]; exact isOpen_compl_singleton.mem_nhds hy)
      rw [hk] at this; exact this
    have hi := contDiffAt_map_inverse (n := ∞) E
    rw [hE] at hi
    exact (hi.comp y hsm).contDiffWithinAt
  · obtain ⟨E, hE⟩ := heq y hy
    show P.negativeAction (clutchingTransition v.clutchingMap y) ((P.negativeAction (clutchingTransition v.clutchingMap y)).inverse w) = w
    rw [← hE, ContinuousLinearMap.inverse_equiv]
    simp

theorem isWeightedSection_three_of_zero [Fact WeightedSectionCalculus] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ρ ρ' : RealFourSpace → V →L[ℝ] V} (hρ' : ContDiffOn ℝ ∞ ρ' {0}ᶜ)
    (hρ : ∀ y, y ≠ 0 → (∀ w, ‖ρ y w‖ = ‖w‖) ∧ ∀ w, ρ y (ρ' y w) = w) {f f1 : RealFourSpace → V}
    (h : IsWeightedSection 0 ρ f f1) :
    IsWeightedSection 3 ρ (fun y => roundConformalFactor y ^ (-(3 / 2) : ℝ) • f y) (fun w => roundConformalFactor w ^ (-(3 / 2) : ℝ) • f1 w) := by
  have := ((Fact.out : WeightedSectionCalculus) V ρ ρ' 3 hρ' hρ).2.1 f f1 h
  simp only [Nat.cast_ofNat] at this
  exact this

theorem isWeightedSection_zero_of_three [Fact WeightedSectionCalculus] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ρ ρ' : RealFourSpace → V →L[ℝ] V} (hρ' : ContDiffOn ℝ ∞ ρ' {0}ᶜ)
    (hρ : ∀ y, y ≠ 0 → (∀ w, ‖ρ y w‖ = ‖w‖) ∧ ∀ w, ρ y (ρ' y w) = w) {f f1 : RealFourSpace → V}
    (h : IsWeightedSection 3 ρ f f1) :
    IsWeightedSection 0 ρ (fun y => roundConformalFactor y ^ (3 / 2 : ℝ) • f y) (fun w => roundConformalFactor w ^ (3 / 2 : ℝ) • f1 w) := by
  have := (((Fact.out : WeightedSectionCalculus) V ρ ρ' 3 hρ' hρ).1 f f1 h).2.2.2.1
  simp only [Nat.cast_ofNat] at this
  exact this

end StereographicSphereFrame
end MonopoleEquations
