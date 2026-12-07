import MonopoleEquations.PhaseTransitionEnergy.UniformGeometryBounds
import MonopoleEquations.PhaseTransitionEnergy.FactorNormQuarticBound
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace WeightedMomentMapBounds

theorem firstRepCouplings_values : firstRepCouplings (.inl 0) = 1 ∧ firstRepCouplings (.inl 1) = 1 / 2 ∧ firstRepCouplings (.inr 0) = 1 ∧ firstRepCouplings (.inr 1) = 3 := by
  simp [firstRepCouplings, doubletCouplings]

theorem firstRepCouplings_pos : ∀ φ, 0 < firstRepCouplings φ := by
  intro φ
  rcases φ with i | i <;> fin_cases i <;> simp [firstRepCouplings, doubletCouplings]

theorem firstRepCouplings_le_three : ∀ φ, firstRepCouplings φ ≤ 3 := by
  intro φ
  rcases φ with i | i <;> fin_cases i <;> simp [firstRepCouplings, doubletCouplings] <;> norm_num

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem factorNormSq_scaledMomentMap (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) (f : GaugeFactor r s) (v : V) :
    factorNormSq f (P.scaledMomentMap t v v) =
      t f ^ 2 * ∑ a, ∑ α : GaugeAlgebraBasisIndex r s, if α.factor = f then P.momentMap v a α ^ 2 else 0 := by
  unfold factorNormSq factorInner QuaternionicRepresentation.scaledMomentMap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs with h
  · have hs : ∀ ξ : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.couplingScale t ξ α = t α.factor * ξ α := fun _ => rfl
    simp only [hs, QuaternionicRepresentation.momentMap]; rw [h]; ring
  · simp

theorem weightedMomentMapNormSq_eq_sum_factorNormSq_div (P : QuaternionicRepresentation r s V) {t : GaugeFactor r s → ℝ} (ht : ∀ f, t f ≠ 0) (v : V) :
    P.weightedMomentMapNormSq t v = ∑ f, factorNormSq f (P.scaledMomentMap t v v) / t f := by
  have e : ∀ f, factorNormSq f (P.scaledMomentMap t v v) / t f =
      ∑ a, ∑ α : GaugeAlgebraBasisIndex r s, t f * (if α.factor = f then P.momentMap v a α ^ 2 else 0) := by
    intro f
    rw [factorNormSq_scaledMomentMap, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ => ?_
    field_simp [ht f]
  simp_rw [e]
  unfold QuaternionicRepresentation.weightedMomentMapNormSq
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [mul_ite, Finset.sum_ite_eq]

def momentMapSqBoundConstant (P : QuaternionicRepresentation r s V) (T S : ℝ) : ℝ := ∑ a : Fin 3, ∑ _α : GaugeAlgebraBasisIndex r s, T * (‖P.polarizedMomentMap a‖ ^ 2 * S ^ 4)

theorem momentMapSqBoundConstant_nonneg (P : QuaternionicRepresentation r s V) {T : ℝ} (hT : 0 ≤ T) (S : ℝ) : 0 ≤ momentMapSqBoundConstant P T S := by
  unfold momentMapSqBoundConstant; positivity

theorem weightedMomentMapNormSq_le_momentMapSqBoundConstant (P : QuaternionicRepresentation r s V) {t : GaugeFactor r s → ℝ} {T S : ℝ} (ht : ∀ φ, 0 ≤ t φ) (hT : ∀ φ, t φ ≤ T)
    (v : V) (hv : ‖v‖ ≤ S) : P.weightedMomentMapNormSq t v ≤ momentMapSqBoundConstant P T S := by
  unfold QuaternionicRepresentation.weightedMomentMapNormSq momentMapSqBoundConstant
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun α _ => ?_
  have hm : |P.momentMap v a α| ≤ ‖P.polarizedMomentMap a‖ * ‖v‖ ^ 2 := by
    calc |P.momentMap v a α| = ‖(P.momentMap v a) α‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖P.momentMap v a‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖P.polarizedMomentMap a‖ * ‖v‖ * ‖v‖ := (P.polarizedMomentMap a).le_opNorm₂ v v
      _ = _ := by ring
  have h4 : ‖v‖ ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hv 4
  have hm2 : P.momentMap v a α ^ 2 ≤ ‖P.polarizedMomentMap a‖ ^ 2 * S ^ 4 := by
    have h1 : P.momentMap v a α ^ 2 ≤ (‖P.polarizedMomentMap a‖ * ‖v‖ ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm 2
    calc _ ≤ _ := h1
      _ = ‖P.polarizedMomentMap a‖ ^ 2 * ‖v‖ ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
  have h0 := ht α.factor
  have h1 := hT α.factor
  have hs : 0 ≤ P.momentMap v a α ^ 2 := sq_nonneg _
  calc t α.factor * P.momentMap v a α ^ 2 ≤ T * P.momentMap v a α ^ 2 := mul_le_mul_of_nonneg_right h1 hs
    _ ≤ T * (‖P.polarizedMomentMap a‖ ^ 2 * S ^ 4) := mul_le_mul_of_nonneg_left hm2 (le_trans h0 h1)
end

theorem sq_mul_le_of_quartic_le (z g φ n m ε S : ℝ) (hn0 : 0 ≤ n) (hn : n ≤ S) (hm : n ^ 4 / 3 ≤ m) (hε : 0 ≤ ε)
    (hφ : z ≠ 0 → φ ≤ 1 + ε) :
    z ^ 2 * m ≤ 2 * (z ^ 2 * (g ^ 2 / 2 - φ * n ^ 2 + m)) + (3 + 2 * ε * S ^ 2) * z ^ 2 := by
  by_cases hz : z = 0
  · subst hz; simp
  have hφ' := hφ hz
  have hn2 : n ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hn0 hn 2
  have hin : 0 ≤ g ^ 2 - 2 * φ * n ^ 2 + m + 3 + 2 * ε * S ^ 2 := by
    have h1 : -2 * φ * n ^ 2 ≥ -2 * (1 + ε) * n ^ 2 := by nlinarith [sq_nonneg n]
    have h2 : 0 ≤ n ^ 4 / 3 - 2 * n ^ 2 + 3 := by nlinarith [sq_nonneg (n ^ 2 - 3)]
    have h3 : 0 ≤ 2 * ε * (S ^ 2 - n ^ 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg g]
  have := mul_nonneg (sq_nonneg z) hin
  nlinarith

theorem covariantDeriv_eq_zero_of_le_apply (e : Frame) (u : RealFourSpace → ℝ) (x : RealFourSpace) (hmax : ∀ y, u y ≤ u x) :
    covariantDeriv e (0 : Connection ℝ) u x = 0 := by
  have hd : fderiv ℝ u x = 0 := IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall hmax)
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, hd]
  rfl

end WeightedMomentMapBounds
end MonopoleEquations
