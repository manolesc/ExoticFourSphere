import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.GaugeAlgebraCoordinates
variable {r s : ℕ}

theorem sum_smul_basisVector_apply (c : GaugeAlgebraBasisIndex r s → ℝ) (α : GaugeAlgebraBasisIndex r s) :
    (∑ β, c β • InfinitesimalGaugeAlgebra.basisVector β) α = c α := by
  simp [InfinitesimalGaugeAlgebra.basisVector, Pi.single_apply, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', -Fintype.sum_sum_type]

theorem inner_basisVector (ξ : InfinitesimalGaugeAlgebra r s) (α : GaugeAlgebraBasisIndex r s) : ⟪ξ, InfinitesimalGaugeAlgebra.basisVector α⟫ = ξ α := by
  simp [InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.inner_single_right]

theorem eq_sum_smul_basisVector (ξ : InfinitesimalGaugeAlgebra r s) : ξ = ∑ α, ξ α • InfinitesimalGaugeAlgebra.basisVector α := by
  ext α; rw [sum_smul_basisVector_apply]

end MonopoleEquations.GaugeAlgebraCoordinates

namespace MonopoleEquations.QuaternionicRepresentation
variable {r s : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem polarizedMomentMap_apply (P : QuaternionicRepresentation r s V) (a : Fin 3) (v w : V) (α : GaugeAlgebraBasisIndex r s) :
    P.polarizedMomentMap a v w α = ⟪P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v), w⟫ := by
  have : P.polarizedMomentMap a v w = ∑ β, ⟪P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector β) v), w⟫ • InfinitesimalGaugeAlgebra.basisVector β := by
    simp [polarizedMomentMap, -Fintype.sum_sum_type]; rfl
  rw [this, GaugeAlgebraCoordinates.sum_smul_basisVector_apply]

theorem inner_polarizedMomentMap (P : QuaternionicRepresentation r s V) (a : Fin 3) (v w : V) (ξ : InfinitesimalGaugeAlgebra r s) :
    ⟪P.polarizedMomentMap a v w, ξ⟫ = ⟪P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction ξ v), w⟫ := by
  conv_rhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector ξ]
  conv_lhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector ξ]
  simp only [inner_sum, inner_smul_right, map_sum, map_smul, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, sum_inner, inner_smul_left,
    GaugeAlgebraCoordinates.inner_basisVector, polarizedMomentMap_apply]
  simp [mul_comm]

theorem inner_imQuaternionTensorAction (P : QuaternionicRepresentation r s V) (η : Fin 3 → InfinitesimalGaugeAlgebra r s) (v w : V) :
    ⟪P.imQuaternionTensorAction η v, w⟫ = ∑ a, ⟪η a, P.polarizedMomentMap a v w⟫ := by
  simp only [imQuaternionTensorAction, ContinuousLinearMap.coe_sum', Finset.sum_apply, sum_inner,
    ContinuousLinearMap.mul_apply']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_comm (P.polarizedMomentMap a v w) (η a), inner_polarizedMomentMap]
  first | rfl | (rw [real_inner_comm]; rfl)

theorem weightedMomentMapNormSq_eq_sum_inner (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) (v : V) :
    P.weightedMomentMapNormSq t v = ∑ a, ⟪InfinitesimalGaugeAlgebra.couplingScale t (P.momentMap v a), P.momentMap v a⟫ := by
  simp only [weightedMomentMapNormSq]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [PiLp.inner_apply, InfinitesimalGaugeAlgebra.couplingScale_apply, sq, mul_comm, mul_left_comm]

theorem momentMap_smul (P : QuaternionicRepresentation r s V) (c : ℝ) (v : V) (a : Fin 3) : P.momentMap (c • v) a = c ^ 2 • P.momentMap v a := by
  simp [momentMap, smul_smul, sq]

theorem weightedMomentMapNormSq_smul (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) (c : ℝ) (v : V) :
    P.weightedMomentMapNormSq t (c • v) = c ^ 4 * P.weightedMomentMapNormSq t v := by
  simp only [weightedMomentMapNormSq, momentMap_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

theorem contDiff_momentMap (P : QuaternionicRepresentation r s V) (a : Fin 3) : ContDiff ℝ ∞ fun v => P.momentMap v a :=
  (P.polarizedMomentMap a).contDiff.clm_apply contDiff_id

theorem contDiff_weightedMomentMapNormSq (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) : ContDiff ℝ ∞ (P.weightedMomentMapNormSq t) := by
  unfold weightedMomentMapNormSq
  refine ContDiff.sum fun a _ => ContDiff.sum fun α _ => contDiff_const.mul (ContDiff.pow ?_ 2)
  exact (EuclideanSpace.proj α).contDiff.comp (P.contDiff_momentMap a)

theorem weightedMomentMapNormSq_nonneg (P : QuaternionicRepresentation r s V) {t : GaugeFactor r s → ℝ} (ht : ∀ i, 0 ≤ t i) (v : V) : 0 ≤ P.weightedMomentMapNormSq t v :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun α _ => mul_nonneg (ht _) (sq_nonneg _)

theorem weightedMomentMapNormSq_mono (P : QuaternionicRepresentation r s V) {t u : GaugeFactor r s → ℝ} (h : ∀ i, t i ≤ u i) (v : V) :
    P.weightedMomentMapNormSq t v ≤ P.weightedMomentMapNormSq u v :=
  Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun α _ =>
    mul_le_mul_of_nonneg_right (h _) (sq_nonneg _)

theorem _root_.MonopoleEquations.GaugeAlgebraCoordinates.weightedMomentMapNormSq_pos_of_ne_zero (P : QuaternionicRepresentation r s V) (h : P.IsProper) {t : GaugeFactor r s → ℝ} (ht : ∀ i, 0 < t i)
    {v : V} (hv : v ≠ 0) : 0 < P.weightedMomentMapNormSq t v := by
  have hex : ∃ a, P.momentMap v a ≠ 0 := by
    by_contra hc; push Not at hc; exact hv (h v hc)
  obtain ⟨a, ha⟩ := hex
  have hex2 : ∃ α, P.momentMap v a α ≠ 0 := by
    by_contra hc; push Not at hc; exact ha (by ext α; simp [hc α])
  obtain ⟨α, hα⟩ := hex2
  unfold weightedMomentMapNormSq
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun a => ∑ α : GaugeAlgebraBasisIndex r s, t α.factor * (P.momentMap v a α) ^ 2)
    (fun b _ => Finset.sum_nonneg fun β _ => mul_nonneg (ht _).le (sq_nonneg _)) (Finset.mem_univ a))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun α => t α.factor * (P.momentMap v a α) ^ 2)
    (fun β _ => mul_nonneg (ht _).le (sq_nonneg _)) (Finset.mem_univ α))
  exact mul_pos (ht _) (by positivity)

theorem IsProper.exists_pos_mul_norm_pow_four_le_weightedMomentMapNormSq [FiniteDimensional ℝ V] (h : P.IsProper) {t : GaugeFactor r s → ℝ} (ht : ∀ i, 0 < t i) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 4 ≤ P.weightedMomentMapNormSq t v := by
  by_cases hV : ∃ v : V, v ≠ 0
  · obtain ⟨v₀, hv₀⟩ := hV
    have hne : (Metric.sphere (0 : V) 1).Nonempty :=
      ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, hv₀]⟩
    obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hne
      (P.contDiff_weightedMomentMapNormSq t).continuous.continuousOn
    have hu0 : u ≠ 0 := by
      rintro rfl; simp at hu
    refine ⟨P.weightedMomentMapNormSq t u, GaugeAlgebraCoordinates.weightedMomentMapNormSq_pos_of_ne_zero P h ht hu0, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simpa using P.weightedMomentMapNormSq_nonneg (fun i => (ht i).le) 0
    · have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by simp [norm_smul, hv]
      have h1 := hmin hw
      have h2 : v = ‖v‖ • (‖v‖⁻¹ • v) := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
      rw [h2, P.weightedMomentMapNormSq_smul, norm_smul, norm_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have h1' : P.weightedMomentMapNormSq t u ≤ P.weightedMomentMapNormSq t (‖v‖⁻¹ • v) := h1
      have h3 : 0 ≤ ‖v‖ ^ 4 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1' h3]
  · push Not at hV
    refine ⟨1, one_pos, fun v => ?_⟩
    rw [hV v]; simpa using P.weightedMomentMapNormSq_nonneg (fun i => (ht i).le) 0

end MonopoleEquations.QuaternionicRepresentation
