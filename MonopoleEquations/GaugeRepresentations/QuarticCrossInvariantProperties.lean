import MonopoleEquations.GaugeRepresentations.QuarticCrossInvariantInvariance
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace QuarticCrossInvariantAction

theorem exists_norm_fderiv_le_and_abs_le_of_homogeneous_four {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hh : ∀ (c : ℝ) v, f (c • v) = c ^ 4 * f v) :
    ∃ C : ℝ, ∀ v, ‖fderiv ℝ f v‖ ≤ C * ‖v‖ ^ 3 ∧ |f v| ≤ C * ‖v‖ ^ 4 := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have scale : ∀ c : ℝ, c ≠ 0 → ∀ v, fderiv ℝ f (c • v) = c ^ 3 • fderiv ℝ f v := by
    intro c hc v
    have h1 : HasFDerivAt (fun x => f (c • x)) ((fderiv ℝ f (c • v)).comp (c • ContinuousLinearMap.id ℝ E)) v :=
      (hd (c • v)).hasFDerivAt.comp v ((hasFDerivAt_id v).const_smul c)
    have h2 : HasFDerivAt (fun x => f (c • x)) (c ^ 4 • fderiv ℝ f v) v := by
      have : (fun x => f (c • x)) = fun x => c ^ 4 * f x := funext fun x => hh c x
      rw [this]; exact (hd v).hasFDerivAt.const_mul (c ^ 4)
    have e := h1.unique h2
    ext w
    have hw := congrArg (fun L => L w) e
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul] at hw
    simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ hc
    rw [hw]; ring
  have hS := isCompact_sphere (0 : E) 1
  obtain ⟨M1, hM1⟩ := hS.exists_bound_of_continuousOn hfd.continuousOn
  obtain ⟨B₂, hB₂⟩ := hS.exists_bound_of_continuousOn hd.continuous.continuousOn
  refine ⟨max (max M1 B₂) 0, fun v => ?_⟩
  have hC1 : M1 ≤ max (max M1 B₂) 0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : B₂ ≤ max (max M1 B₂) 0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC0 : 0 ≤ max (max M1 B₂) 0 := le_max_right _ _
  by_cases hv : v = 0
  · subst hv
    have f0 : f 0 = 0 := by have := hh 0 0; simp at this; linarith
    have d0 : fderiv ℝ f 0 = 0 := by
      have := scale 2 two_ne_zero 0
      rw [smul_zero] at this
      have h7 : (7 : ℝ) • fderiv ℝ f 0 = 0 := by
        rw [show (7 : ℝ) = 2 ^ 3 - 1 by norm_num, sub_smul, ← this, one_smul, sub_self]
      exact (smul_eq_zero.1 h7).resolve_left (by norm_num)
    simp [f0, d0]
  · have hr : 0 < ‖v‖ := norm_pos_iff.2 hv
    set u : E := ‖v‖⁻¹ • v with hu
    have hu1 : u ∈ Metric.sphere (0 : E) 1 := by
      simp [hu, norm_smul, hr.ne']
    have hvu : v = ‖v‖ • u := by rw [hu, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    constructor
    · rw [hvu, scale _ hr.ne', norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos hr, ← hvu]
      have := hM1 u hu1
      nlinarith [pow_pos hr 3]
    · rw [hvu, hh, abs_mul, abs_of_nonneg (pow_nonneg hr.le 4), ← hvu]
      have := hB₂ u hu1
      rw [Real.norm_eq_abs] at this
      nlinarith [pow_pos hr 4]

theorem bifundamentalCrossInner_eq_re_crossProduct (R : BifundamentalIndex → ℍ) (m : Fin 3) : bifundamentalCrossInner R m = (Complex.I * ∑ a,
    (crossProduct (bifundamentalPositiveCharge R a) (star (bifundamentalPositiveCharge R a)) - crossProduct (bifundamentalNegativeCharge R a) (star (bifundamentalNegativeCharge R a))) m).re / 2 := by
  fin_cases m <;>
    simp [bifundamentalCrossInner, alternatingSymbolThree, inner_eq_sum_components, cross_apply, bifundamentalPositiveCharge, bifundamentalNegativeCharge, positiveChargePart, negativeChargePart, quaternionComplexCoords, imaginaryUnits, Fin.sum_univ_three, Fin.sum_univ_two,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

end QuarticCrossInvariantAction
open QuarticCrossInvariantAction

theorem quarticCrossInvariantProperties : QuarticCrossInvariantProperties := by
  refine ⟨contDiff_quarticCrossInvariant, quarticCrossInvariant_smul, quarticCrossInvariant_groupAction, fun p v hp hJ hK => quarticCrossInvariant_quaternionMul_of_imJ_imK_eq_zero p v hp hJ hK,
    fun p v hp hR hI => quarticCrossInvariant_quaternionMul_eq_neg_of_re_imI_eq_zero p v hp hR hI, ?_, bifundamentalCrossInner_eq_re_crossProduct⟩
  exact exists_norm_fderiv_le_and_abs_le_of_homogeneous_four quarticCrossInvariant (contDiff_quarticCrossInvariant.of_le (by simp)) quarticCrossInvariant_smul

theorem momentMapNormSqLowerBounds [Fact WeightedMomentMapNormSqLowerBounds] : MomentMapNormSqLowerBounds := by
  have hB : WeightedMomentMapNormSqLowerBounds := Fact.out
  refine ⟨fun t h0 h1 h2 v => ?_, fun t h0 h1 h2 h3 v => ?_, fun t h0 h1 h2 h3 v => ?_⟩
  · refine ((hB 1 1 le_rfl).2.1 v).trans (QuaternionicRepresentation.weightedMomentMapNormSq_mono bifundamentalRep (fun i => ?_) v)
    rcases i with i | i <;> fin_cases i <;> simp [bifundamentalCouplings] <;> linarith
  · have := (hB 1 1 le_rfl).2.2 le_rfl v
    refine le_trans (by simpa using this) (QuaternionicRepresentation.weightedMomentMapNormSq_mono bifundamentalDoubletSecondRep (fun i => ?_) v)
    rcases i with i | i <;> fin_cases i <;> simp [doubletCouplings] <;> linarith
  · refine ((hB 1 2 le_rfl).1 (by norm_num) v).trans (QuaternionicRepresentation.weightedMomentMapNormSq_mono bifundamentalDoubletFirstRep (fun i => ?_) v)
    rcases i with i | i <;> fin_cases i <;> simp [doubletCouplings] <;> linarith

instance instFactQuarticCrossInvariantProperties : Fact QuarticCrossInvariantProperties := ⟨quarticCrossInvariantProperties⟩
instance instFactMomentMapNormSqLowerBounds [Fact WeightedMomentMapNormSqLowerBounds] : Fact MomentMapNormSqLowerBounds := ⟨momentMapNormSqLowerBounds⟩

end MonopoleEquations
