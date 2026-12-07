import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.MomentMapPenaltyStatements
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.MomentMapExcessCoercivity
open MonopoleEquations

def sqSumOutsideSecondSpFactor (ξ : InfinitesimalGaugeAlgebra 2 2) : ℝ := ∑ j, ξ (.inl (0, j)) ^ 2 + ξ (.inr 0) ^ 2 + ξ (.inr 1) ^ 2

theorem sqSumOutsideSecondSpFactor_nonneg (ξ : InfinitesimalGaugeAlgebra 2 2) : 0 ≤ sqSumOutsideSecondSpFactor ξ := by
  unfold sqSumOutsideSecondSpFactor; positivity

theorem vectorEntriesSqSum_nonneg (w : Fin 3 → ℝ) : 0 ≤ vectorEntriesSqSum w := by
  unfold vectorEntriesSqSum; positivity

theorem sum_mul_sq_eq_factor_sums (t : GaugeFactor 2 2 → ℝ) (ξ : InfinitesimalGaugeAlgebra 2 2) :
    ∑ α : GaugeAlgebraBasisIndex 2 2, t α.factor * ξ α ^ 2 = t (.inl 0) * ∑ j, ξ (.inl (0, j)) ^ 2 +
      t (.inl 1) * vectorEntriesSqSum (fun j => ξ (.inl (1, j))) + t (.inr 0) * ξ (.inr 0) ^ 2 +
      t (.inr 1) * ξ (.inr 1) ^ 2 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
    GaugeAlgebraBasisIndex.factor, Sum.map_inl, Sum.map_inr, id, vectorEntriesSqSum]
  ring

theorem add_mul_sqSumOutside_le_sum_mul_sq (t : GaugeFactor 2 2 → ℝ) (T₀ : ℝ) (h0 : T₀ ≤ t (.inl 0)) (h2 : T₀ ≤ t (.inr 0))
    (h3 : T₀ ≤ t (.inr 1)) (ξ : InfinitesimalGaugeAlgebra 2 2) :
    t (.inl 1) * vectorEntriesSqSum (fun j => ξ (.inl (1, j))) + T₀ * sqSumOutsideSecondSpFactor ξ ≤ ∑ α : GaugeAlgebraBasisIndex 2 2, t α.factor * ξ α ^ 2 := by
  rw [sum_mul_sq_eq_factor_sums]; unfold sqSumOutsideSecondSpFactor
  have hS : 0 ≤ ∑ j, ξ (.inl (0, j)) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h0 hS, mul_le_mul_of_nonneg_right h2 (sq_nonneg (ξ (.inr 0))),
    mul_le_mul_of_nonneg_right h3 (sq_nonneg (ξ (.inr 1)))]

theorem momentMapPenalty_eq_sum_sqSumOutside (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    momentMapPenalty v = sqSumOutsideSecondSpFactor (bifundamentalDoubletSecondRep.momentMap v 0) + sqSumOutsideSecondSpFactor (bifundamentalDoubletSecondRep.momentMap v 1) + sqSumOutsideSecondSpFactor (bifundamentalDoubletSecondRep.momentMap v 2) := by
  unfold momentMapPenalty QuaternionicRepresentation.weightedMomentMapNormSq
  rw [Fin.sum_univ_three, sum_mul_sq_eq_factor_sums, sum_mul_sq_eq_factor_sums, sum_mul_sq_eq_factor_sums]
  simp [sqSumOutsideSecondSpFactor, vectorEntriesSqSum]

theorem momentMapPenalty_nonneg (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) : 0 ≤ momentMapPenalty v := by
  rw [momentMapPenalty_eq_sum_sqSumOutside]; have := sqSumOutsideSecondSpFactor_nonneg (bifundamentalDoubletSecondRep.momentMap v 0); have := sqSumOutsideSecondSpFactor_nonneg (bifundamentalDoubletSecondRep.momentMap v 1)
  have := sqSumOutsideSecondSpFactor_nonneg (bifundamentalDoubletSecondRep.momentMap v 2); linarith

theorem neg_norm_pow_four_le_momentMapExcess (Λ : ℝ) (hΛ : 0 ≤ Λ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) : -‖v‖ ^ 4 ≤ momentMapExcess Λ v := by
  unfold momentMapExcess
  have := vectorEntriesSqSum_nonneg (fun j => bifundamentalDoubletSecondRep.momentMap v 0 (.inl (1, j)))
  have := vectorEntriesSqSum_nonneg (fun j => bifundamentalDoubletSecondRep.momentMap v 1 (.inl (1, j)))
  have := vectorEntriesSqSum_nonneg (fun j => bifundamentalDoubletSecondRep.momentMap v 2 (.inl (1, j)))
  nlinarith

theorem momentMapExcess_div_two_add_mul_penalty_le (Λ : ℝ) (hΛ : 0 ≤ Λ) (T₀ : ℝ) (hT : 0 ≤ T₀) (t : GaugeFactor 2 2 → ℝ) (h1 : t (.inl 1) = 1 / 2)
    (h0 : T₀ ≤ t (.inl 0)) (h2 : T₀ ≤ t (.inr 0)) (h3 : T₀ ≤ t (.inr 1)) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    momentMapExcess Λ v / 2 + T₀ * momentMapPenalty v ≤ bifundamentalDoubletSecondRep.weightedMomentMapNormSq t v + Λ * (∑ α : GaugeAlgebraBasisIndex 2 2, t α.factor * bifundamentalDoubletSecondRep.momentMap v 1 α ^ 2 +
      ∑ α : GaugeAlgebraBasisIndex 2 2, t α.factor * bifundamentalDoubletSecondRep.momentMap v 2 α ^ 2) - ‖v‖ ^ 4 / 2 := by
  have hm : bifundamentalDoubletSecondRep.weightedMomentMapNormSq t v = ∑ α : GaugeAlgebraBasisIndex 2 2, t α.factor * bifundamentalDoubletSecondRep.momentMap v 0 α ^ 2 +
      ∑ α : GaugeAlgebraBasisIndex 2 2, t α.factor * bifundamentalDoubletSecondRep.momentMap v 1 α ^ 2 + ∑ α : GaugeAlgebraBasisIndex 2 2, t α.factor * bifundamentalDoubletSecondRep.momentMap v 2 α ^ 2 := by
    simp only [QuaternionicRepresentation.weightedMomentMapNormSq, Fin.sum_univ_three]
  have l0 := add_mul_sqSumOutside_le_sum_mul_sq t T₀ h0 h2 h3 (bifundamentalDoubletSecondRep.momentMap v 0)
  have l1 := add_mul_sqSumOutside_le_sum_mul_sq t T₀ h0 h2 h3 (bifundamentalDoubletSecondRep.momentMap v 1)
  have l2 := add_mul_sqSumOutside_le_sum_mul_sq t T₀ h0 h2 h3 (bifundamentalDoubletSecondRep.momentMap v 2)
  rw [h1] at l0 l1 l2
  have o1 := sqSumOutsideSecondSpFactor_nonneg (bifundamentalDoubletSecondRep.momentMap v 1)
  have o2 := sqSumOutsideSecondSpFactor_nonneg (bifundamentalDoubletSecondRep.momentMap v 2)
  rw [hm, momentMapPenalty_eq_sum_sqSumOutside]; unfold momentMapExcess
  nlinarith [mul_nonneg hΛ (sub_nonneg.2 l1), mul_nonneg hΛ (sub_nonneg.2 l2),
    mul_nonneg hΛ (mul_nonneg hT o1), mul_nonneg hΛ (mul_nonneg hT o2)]

end MonopoleEquations.MomentMapExcessCoercivity

namespace MonopoleEquations.MomentMapExcessCoercivity
open MonopoleEquations

abbrev BifundamentalExtendedSpace : Type := QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)

theorem continuous_momentMap (a : Fin 3) (α : GaugeAlgebraBasisIndex 2 2) : Continuous fun v : BifundamentalExtendedSpace => bifundamentalDoubletSecondRep.momentMap v a α := by
  have h := (EuclideanSpace.proj α : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] ℝ).continuous.comp (bifundamentalDoubletSecondRep.contDiff_momentMap a).continuous
  exact h

theorem continuous_momentMapExcess (Λ : ℝ) : Continuous (momentMapExcess Λ) := by
  have hs : ∀ a, Continuous fun v : BifundamentalExtendedSpace => vectorEntriesSqSum fun j => bifundamentalDoubletSecondRep.momentMap v a (.inl (1, j)) := fun a => by
    unfold vectorEntriesSqSum; exact continuous_finsetSum _ fun j _ => (continuous_momentMap a _).pow 2
  unfold momentMapExcess
  exact ((hs 0).add (continuous_const.mul ((hs 1).add (hs 2)))).sub (continuous_norm.pow 4)

theorem continuous_momentMapPenalty : Continuous momentMapPenalty := (bifundamentalDoubletSecondRep.contDiff_weightedMomentMapNormSq _).continuous

theorem momentMapExcess_smul (Λ c : ℝ) (hc : 0 ≤ c) (v : BifundamentalExtendedSpace) : momentMapExcess Λ (c • v) = c ^ 4 * momentMapExcess Λ v := by
  unfold momentMapExcess vectorEntriesSqSum
  simp only [QuaternionicRepresentation.momentMap_smul, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hc,
    Fin.sum_univ_three]
  ring

theorem momentMapPenalty_smul (c : ℝ) (v : BifundamentalExtendedSpace) : momentMapPenalty (c • v) = c ^ 4 * momentMapPenalty v := by
  unfold momentMapPenalty; exact QuaternionicRepresentation.weightedMomentMapNormSq_smul _ _ _ _

theorem apply_eq_norm_pow_four_mul_of_homogeneous (F : BifundamentalExtendedSpace → ℝ) (hF : ∀ c : ℝ, 0 ≤ c → ∀ v, F (c • v) = c ^ 4 * F v) (v : BifundamentalExtendedSpace) (hv : v ≠ 0) :
    F v = ‖v‖ ^ 4 * F (‖v‖⁻¹ • v) := by
  conv_lhs => rw [show v = ‖v‖ • (‖v‖⁻¹ • v) by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]]
  exact hF _ (norm_nonneg _) _

theorem map_zero_of_homogeneous (F : BifundamentalExtendedSpace → ℝ) (hF : ∀ c : ℝ, 0 ≤ c → ∀ v, F (c • v) = c ^ 4 * F v) : F 0 = 0 := by
  have := hF 0 le_rfl 0; simpa using this

theorem exists_pos_le_of_isCompact_of_pos {K : Set BifundamentalExtendedSpace} (hK : IsCompact K) {f : BifundamentalExtendedSpace → ℝ} (hf : Continuous f)
    (h : ∀ x ∈ K, 0 < f x) : ∃ p : ℝ, 0 < p ∧ ∀ x ∈ K, p ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
    exact ⟨f x, h x hx, fun y hy => hmin hy⟩

end MonopoleEquations.MomentMapExcessCoercivity

namespace MonopoleEquations.MomentMapExcessCoercivity
open MonopoleEquations

theorem exists_momentMapExcess_coercive_of_penalty_eq_zero [Fact RankOneMomentMapExcessCoercive] [Fact RankOneNormalFormOfPenaltyZero] : ∃ Λ θ₀ m₀ : ℝ, 0 < Λ ∧ 0 < θ₀ ∧ 0 < m₀ ∧ ∀ v : BifundamentalExtendedSpace, momentMapPenalty v = 0 →
    0 ≤ momentMapExcess Λ v ∧ (|quarticCrossInvariant v| ≤ θ₀ * ‖v‖ ^ 4 → m₀ * ‖v‖ ^ 4 ≤ momentMapExcess Λ v) := by
  obtain ⟨Λ, θ₀, m₀, hΛ, hθ, hm, hc⟩ := (Fact.out : RankOneMomentMapExcessCoercive)
  refine ⟨Λ, θ₀, m₀, hΛ, hθ, hm, fun v hv => ?_⟩
  obtain ⟨u, u', x, x', h1, h2, h3, h4, h5, h6, hf, hth⟩ := (Fact.out : RankOneNormalFormOfPenaltyZero) v hv
  have e : ‖v‖ ^ 4 = ((complexNormSq u + complexNormSq u' + complexNormSq x + complexNormSq x') / 2) ^ 2 := by
    rw [show ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 by ring, h6]
  rw [hf Λ, hth, e]
  exact hc u u' x x' h1 h2 h3 h4 h5

theorem exists_lower_bound_add_mul_penalty_on_unit_sphere (Λ θ₀ m₀ : ℝ) (hΛ : 0 ≤ Λ) (hm : 0 < m₀)
    (hz : ∀ v : BifundamentalExtendedSpace, momentMapPenalty v = 0 → 0 ≤ momentMapExcess Λ v ∧ (|quarticCrossInvariant v| ≤ θ₀ * ‖v‖ ^ 4 → m₀ * ‖v‖ ^ 4 ≤ momentMapExcess Λ v))
    (hθc : Continuous quarticCrossInvariant) (τ : ℝ) (hτ : 0 < τ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ w : BifundamentalExtendedSpace, ‖w‖ = 1 → -τ ≤ momentMapExcess Λ w / 2 + T₀ * momentMapPenalty w ∧
      (|quarticCrossInvariant w| ≤ θ₀ → m₀ / 2 - τ ≤ momentMapExcess Λ w / 2 + T₀ * momentMapPenalty w) := by
  set K : Set BifundamentalExtendedSpace := Metric.sphere 0 1 ∩ ({v | momentMapExcess Λ v / 2 ≤ -τ} ∪
    ({v | |quarticCrossInvariant v| ≤ θ₀} ∩ {v | momentMapExcess Λ v / 2 ≤ m₀ / 2 - τ})) with hK
  have hcl : IsClosed ({v : BifundamentalExtendedSpace | momentMapExcess Λ v / 2 ≤ -τ} ∪
      ({v | |quarticCrossInvariant v| ≤ θ₀} ∩ {v | momentMapExcess Λ v / 2 ≤ m₀ / 2 - τ})) := by
    refine IsClosed.union (isClosed_le ((continuous_momentMapExcess Λ).div_const 2) continuous_const)
      (IsClosed.inter (isClosed_le hθc.abs continuous_const)
        (isClosed_le ((continuous_momentMapExcess Λ).div_const 2) continuous_const))
  have hKc : IsCompact K := (isCompact_sphere (0 : BifundamentalExtendedSpace) 1).inter_right hcl
  have hpos : ∀ v ∈ K, 0 < momentMapPenalty v := by
    intro v hv
    rcases (momentMapPenalty_nonneg v).lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨hs, hv⟩ := hv
      have hn : ‖v‖ = 1 := by simpa using hs
      obtain ⟨f0, fm⟩ := hz v h.symm
      rw [hn] at fm; simp only [one_pow, mul_one] at fm
      rcases hv with hv | ⟨ht, hv⟩
      · simp only [Set.mem_ofPred_eq] at hv; linarith
      · simp only [Set.mem_ofPred_eq] at ht hv; have := fm ht; linarith
  obtain ⟨p, hp, hpK⟩ := exists_pos_le_of_isCompact_of_pos hKc continuous_momentMapPenalty hpos
  refine ⟨max 1 ((1 + m₀) / p), le_max_left _ _, fun w hw => ?_⟩
  have hT : (1 + m₀) / p ≤ max 1 ((1 + m₀) / p) := le_max_right _ _
  have hTp : 1 + m₀ ≤ max 1 ((1 + m₀) / p) * p := by
    rw [div_le_iff₀ hp] at hT; exact hT
  have hT0 : 0 ≤ max 1 ((1 + m₀) / p) := le_trans zero_le_one (le_max_left _ _)
  have hf1 : -1 ≤ momentMapExcess Λ w := by have := neg_norm_pow_four_le_momentMapExcess Λ hΛ w; rw [hw] at this; simpa using this
  have hp0 := momentMapPenalty_nonneg w
  have hsph : w ∈ Metric.sphere (0 : BifundamentalExtendedSpace) 1 := by simpa using hw
  constructor
  · by_cases h : momentMapExcess Λ w / 2 ≤ -τ
    · have := hpK w ⟨hsph, Or.inl h⟩
      nlinarith [mul_le_mul_of_nonneg_left this hT0]
    · nlinarith [mul_nonneg hT0 hp0]
  · intro hth
    by_cases h : momentMapExcess Λ w / 2 ≤ m₀ / 2 - τ
    · have := hpK w ⟨hsph, Or.inr ⟨hth, h⟩⟩
      nlinarith [mul_le_mul_of_nonneg_left this hT0]
    · nlinarith [mul_nonneg hT0 hp0]

end MonopoleEquations.MomentMapExcessCoercivity

namespace MonopoleEquations
open MomentMapExcessCoercivity

theorem weightedMomentExcessLowerBound_of_coercive [Fact RankOneMomentMapExcessCoercive] [Fact RankOneNormalFormOfPenaltyZero] [Fact QuarticCrossInvariantProperties] : WeightedMomentExcessLowerBound := by
  obtain ⟨Λ, θ₀, m₀, hΛ, hθ, hm, hz⟩ := exists_momentMapExcess_coercive_of_penalty_eq_zero
  have hth := (Fact.out : QuarticCrossInvariantProperties)
  have hθc : Continuous quarticCrossInvariant := hth.1.continuous
  have hθs : ∀ c : ℝ, 0 ≤ c → ∀ v, quarticCrossInvariant (c • v) = c ^ 4 * quarticCrossInvariant v := fun c _ v => hth.2.1 c v
  refine ⟨Λ, m₀ / 2, θ₀, hΛ.le, by linarith, hθ, fun τ hτ => ?_⟩
  obtain ⟨T₀, hT1, hu⟩ := exists_lower_bound_add_mul_penalty_on_unit_sphere Λ θ₀ m₀ hΛ.le hm hz hθc τ hτ
  refine ⟨T₀, hT1, fun t h1 h0 h2 h3 v => ?_⟩
  have hG := momentMapExcess_div_two_add_mul_penalty_le Λ hΛ.le T₀ (by linarith) t h1 h0 h2 h3 v
  rcases eq_or_ne v 0 with rfl | hv
  · have a1 : momentMapExcess Λ 0 = 0 := map_zero_of_homogeneous _ (fun c hc v => momentMapExcess_smul Λ c hc v)
    have a2 : momentMapPenalty 0 = 0 := map_zero_of_homogeneous _ (fun c _ v => momentMapPenalty_smul c v)
    rw [a1, a2] at hG
    simp only [norm_zero] at hG ⊢
    constructor
    · linarith
    · intro _; linarith
  · set w : BifundamentalExtendedSpace := ‖v‖⁻¹ • v
    have hw : ‖w‖ = 1 := by simp [w, norm_smul, hv]
    have ef := apply_eq_norm_pow_four_mul_of_homogeneous _ (fun c hc v => momentMapExcess_smul Λ c hc v) v hv
    have ep := apply_eq_norm_pow_four_mul_of_homogeneous _ (fun c _ v => momentMapPenalty_smul c v) v hv
    have et := apply_eq_norm_pow_four_mul_of_homogeneous _ hθs v hv
    have ha : 0 < ‖v‖ ^ 4 := by positivity
    obtain ⟨u1, u2⟩ := hu w hw
    rw [ef, ep] at hG
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left u1 ha.le]
    · intro hθv
      have : |quarticCrossInvariant w| ≤ θ₀ := by
        rw [et, abs_mul, abs_of_pos ha] at hθv
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left (u2 this) ha.le]

instance instFactWeightedMomentExcessLowerBound [Fact RankOneMomentMapExcessCoercive] [Fact RankOneNormalFormOfPenaltyZero] [Fact QuarticCrossInvariantProperties] :
    Fact WeightedMomentExcessLowerBound := ⟨weightedMomentExcessLowerBound_of_coercive⟩

end MonopoleEquations
