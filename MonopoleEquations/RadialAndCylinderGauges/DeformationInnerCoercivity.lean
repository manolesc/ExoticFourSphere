import MonopoleEquations.RadialAndCylinderGauges.CouplingScaleLowerBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace LinearizedOperatorCoercivity
open PlanarFieldEquations

theorem min_mul_sumSqNorm_le_deformationWeightedInner (t : GaugeFactor 2 2 → ℝ) (ht0 : ∀ f, t f ≠ 0) {tm : ℝ} (htm : 0 < tm) (ht : ∀ f, tm ≤ t f)
    (Φ : MatterSpace) (v : FieldSpace) : min (4 * tm) 2 * sumSqNorm Φ v ≤ deformationWeightedInner t (deformationMassPart t Φ v) (deformationMassPart t Φ v) := by
  have h1 : (deformationMassPart t Φ v).fst.fst = InfinitesimalGaugeAlgebra.couplingScale t ((-(2 : ℝ)) • bifundamentalDoubletFirstRep.infinitesimalActionDual Φ v.snd) := by
    rw [map_smul]; rfl
  have h2 : ∀ a, (deformationMassPart t Φ v).fst.snd a = InfinitesimalGaugeAlgebra.couplingScale t ((-(2 : ℝ)) • bifundamentalDoubletFirstRep.polarizedMomentMap a Φ v.snd) := by
    intro a; rw [map_smul]; rfl
  have h3 : (deformationMassPart t Φ v).snd = linearizedSpinorPart Φ v := rfl
  simp only [deformationWeightedInner, h1, h2, h3, couplingWeightedInner_couplingScale t ht0, Fin.sum_univ_three, real_inner_self_eq_norm_sq]
  have g0 := mul_norm_sq_le_inner_couplingScale ht ((-(2 : ℝ)) • bifundamentalDoubletFirstRep.infinitesimalActionDual Φ v.snd)
  have g1' := mul_norm_sq_le_inner_couplingScale ht ((-(2 : ℝ)) • bifundamentalDoubletFirstRep.polarizedMomentMap 0 Φ v.snd)
  have g2 := mul_norm_sq_le_inner_couplingScale ht ((-(2 : ℝ)) • bifundamentalDoubletFirstRep.polarizedMomentMap 1 Φ v.snd)
  have g3 := mul_norm_sq_le_inner_couplingScale ht ((-(2 : ℝ)) • bifundamentalDoubletFirstRep.polarizedMomentMap 2 Φ v.snd)
  have hn : ∀ y : GaugeAlgebra, ‖(-(2 : ℝ)) • y‖ ^ 2 = 4 * ‖y‖ ^ 2 := fun y => by
    rw [norm_smul]; norm_num; ring
  rw [hn] at g0 g1' g2 g3
  simp only [sumSqNorm, Fin.sum_univ_four, momentMapComponents, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have k1 := min_le_left (4 * tm) 2
  have k2 := min_le_right (4 * tm) 2
  have a0 := sq_nonneg ‖bifundamentalDoubletFirstRep.infinitesimalActionDual Φ v.snd‖
  have a1 := sq_nonneg ‖bifundamentalDoubletFirstRep.polarizedMomentMap 0 Φ v.snd‖
  have a2 := sq_nonneg ‖bifundamentalDoubletFirstRep.polarizedMomentMap 1 Φ v.snd‖
  have a3 := sq_nonneg ‖bifundamentalDoubletFirstRep.polarizedMomentMap 2 Φ v.snd‖
  have a4 := sq_nonneg ‖linearizedSpinorPart Φ v‖
  nlinarith [mul_le_mul_of_nonneg_right k1 a0, mul_le_mul_of_nonneg_right k1 a1,
    mul_le_mul_of_nonneg_right k1 a2, mul_le_mul_of_nonneg_right k1 a3, mul_le_mul_of_nonneg_right k2 a4]

theorem min_le_doubletCouplings {t₀ t' : ℝ} (h₀ : 0 < t₀) (h' : 0 < t') (f : GaugeFactor 2 2) :
    min (1 / 2) (min t₀ t') ≤ doubletCouplings t₀ t' f := by
  rcases f with f | f <;> fin_cases f <;> simp [doubletCouplings] <;> norm_num

theorem exists_mul_norm_sq_le_deformationWeightedInner_of_near (t₀ t' : ℝ) (h₀ : 0 < t₀) (h' : 0 < t') : ∃ δ > 0, ∃ μ > 0, ∀ Φ, NearBasePointOrbit δ Φ → ∀ v : FieldSpace,
    μ * ‖v‖ ^ 2 ≤ deformationWeightedInner (doubletCouplings t₀ t') (deformationMassPart (doubletCouplings t₀ t') Φ v) (deformationMassPart (doubletCouplings t₀ t') Φ v) := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_lower_bound_quaternionicOrbitMap
  obtain ⟨K, hK, hpert⟩ := exists_sub_mul_norm_le_linearizedComponentNormSum
  set tm := min (1 / 2) (min t₀ t') with htmdef
  have htm : 0 < tm := by simp only [htmdef, lt_min_iff]; exact ⟨by norm_num, h₀, h'⟩
  set κ := min (4 * tm) 2 with hκ
  have hκ0 : 0 < κ := by simp only [hκ, lt_min_iff]; exact ⟨by linarith, by norm_num⟩
  set s := Real.sqrt c with hsdef
  have hs : 0 < s := Real.sqrt_pos.mpr hc
  have hs2 : s ^ 2 = c := Real.sq_sqrt hc.le
  refine ⟨s / (2 * (K + 1)), by positivity, κ * c / 20, by positivity, ?_⟩
  rintro Φ ⟨g, hg, hΦ⟩ v
  set Ψ := bifundamentalDoubletFirstRep.groupAction g basePointSpinor
  have ho := mul_norm_sq_le_sumSqNorm_groupAction_of_unitary hc hlow hg v
  have hSS := sumSqNorm_le_sq_linearizedComponentNormSum_le_five_mul Ψ v
  have hSS0 := linearizedComponentNormSum_nonneg Ψ v
  have hv0 := norm_nonneg v
  have hlo : s * ‖v‖ ≤ linearizedComponentNormSum Ψ v := by
    by_contra hcon
    push_neg at hcon
    have : linearizedComponentNormSum Ψ v ^ 2 < (s * ‖v‖) ^ 2 := by gcongr
    nlinarith
  have hp := hpert Φ Ψ v
  have hKd : K * ‖Φ - Ψ‖ ≤ s / 2 := by
    have : K * ‖Φ - Ψ‖ ≤ K * (s / (2 * (K + 1))) := by gcongr
    have : K * (s / (2 * (K + 1))) ≤ s / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hΦl : s * ‖v‖ / 2 ≤ linearizedComponentNormSum Φ v := by
    have : K * ‖Φ - Ψ‖ * ‖v‖ ≤ s / 2 * ‖v‖ := by gcongr
    linarith
  have hSΦ := sumSqNorm_le_sq_linearizedComponentNormSum_le_five_mul Φ v
  have hq : c * ‖v‖ ^ 2 / 4 ≤ linearizedComponentNormSum Φ v ^ 2 := by
    have h0 : 0 ≤ s * ‖v‖ / 2 := by positivity
    have : (s * ‖v‖ / 2) ^ 2 ≤ linearizedComponentNormSum Φ v ^ 2 := by gcongr
    rw [← hs2]; nlinarith
  have hl := min_mul_sumSqNorm_le_deformationWeightedInner (doubletCouplings t₀ t') (doubletCouplings_ne_zero h₀ h') htm (min_le_doubletCouplings h₀ h') Φ v
  rw [← hκ] at hl
  have : κ * c * ‖v‖ ^ 2 / 20 ≤ κ * sumSqNorm Φ v := by
    have : c * ‖v‖ ^ 2 / 20 ≤ sumSqNorm Φ v := by linarith
    nlinarith
  nlinarith

end LinearizedOperatorCoercivity
end MonopoleEquations
