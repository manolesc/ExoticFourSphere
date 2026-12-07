import MonopoleEquations.APrioriEstimates.CutoffFunctionsAndDivergenceBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace CutoffDivergenceEnergyBound

variable {e : Frame} {U : Set RealFourSpace} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def innerWithComponents (u : RealFourSpace → W) (w : RealFourSpace → CotangentTensor W) (y : RealFourSpace) : RealFourSpace := WithLp.toLp 2 fun i => ⟪u y, w y i⟫

theorem contDiffOn_innerWithComponents {u : RealFourSpace → W} {w : RealFourSpace → CotangentTensor W} (hu : ContDiffOn ℝ ∞ u U) (hw : ContDiffOn ℝ ∞ w U) :
    ContDiffOn ℝ ∞ (innerWithComponents u w) U :=
  contDiffOn_toLp fun i => hu.inner ℝ (contDiffOn_piLp_iff.1 hw i)

theorem norm_innerWithComponents_le (u : RealFourSpace → W) (w : RealFourSpace → CotangentTensor W) (y : RealFourSpace) : ‖innerWithComponents u w y‖ ≤ ‖u y‖ * ‖w y‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2 _ (w y), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

theorem divergence_innerWithComponents [Fact ScalarIdentities] {Γ : Connection W} (he : e.IsSmoothOn U) (hΓ : Γ.IsMetricOn U) {u : RealFourSpace → W}
    {w : RealFourSpace → CotangentTensor W} (hu : ContDiffOn ℝ ∞ u U) (hw : ContDiffOn ℝ ∞ w U) {y : RealFourSpace} (hy : y ∈ U) :
    divergence e (0 : Connection ℝ) (innerWithComponents u w) y = ⟪covariantDeriv e Γ u y, w y⟫ + ⟪u y, divergence e Γ w y⟫ :=
  (Fact.out : ScalarIdentities).divergence_inner hΓ y hy (he.differentiableAt hu hy) (he.differentiableAt hw hy)

theorem norm_sum_fin_four_le (v : Fin 4 → W) {M : ℝ} (h : ∀ i, ‖v i‖ ≤ M) : ‖∑ i, v i‖ ≤ 4 * M := by
  refine (norm_sum_le _ _).trans ?_
  rw [Fin.sum_univ_four]; linarith [h 0, h 1, h 2, h 3]

theorem exists_field_sq_secondCovariantDeriv_le_divergence [Fact ScalarIdentities] {Γ : Connection W} (he : e.IsSmoothOn U) (hΓ : Γ.IsMetricOn U) {u : RealFourSpace → W}
    (hu : ContDiffOn ℝ ∞ u U) : ∃ J : RealFourSpace → RealFourSpace, ContDiffOn ℝ ∞ J U ∧ ∀ y ∈ U, ∀ c R : ℝ, 0 ≤ c → 0 ≤ R →
    (∀ i j, |e.contractedCurvature y i j| ≤ c) → (∀ i j, ‖curvature e Γ y i j‖ ≤ R) →
    ‖J y‖ ≤ ‖covariantDeriv e Γ u y‖ * (‖iteratedCovariantDerivTwo e Γ u y‖ + ‖divCovariantDeriv e Γ u y‖ + 4 * (R * ‖u y‖)) ∧
    ‖iteratedCovariantDerivTwo e Γ u y‖ ^ 2 - ‖divCovariantDeriv e Γ u y‖ ^ 2 - 8 * (c + R) * ‖covariantDeriv e Γ u y‖ ^ 2 -
      ‖iteratedCovariantDerivTwo e Γ u y‖ * (4 * (R * ‖u y‖)) ≤ divergence e (0 : Connection ℝ) J y := by
  let Ru : RealFourSpace → CotangentTensor (CotangentTensor W) := fun y => WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => curvature e Γ y i j (u y)
  have sT := contDiffOn_covariantDeriv he hΓ.contDiffOn hu
  have sH := contDiffOn_secondCovariantDeriv he hΓ.contDiffOn hu
  have sL := contDiffOn_traceSecondCovariantDeriv he hΓ.contDiffOn hu
  have sR : ContDiffOn ℝ ∞ Ru U := contDiffOn_toLp fun i => contDiffOn_toLp fun j =>
    (contDiffOn_curvature he hΓ.contDiffOn i j).clm_apply hu
  have s1 := contDiffOn_innerWithComponents sT sH
  have s2 := contDiffOn_innerWithComponents sL sT
  have s3 := contDiffOn_innerWithComponents sT sR
  refine ⟨fun y => innerWithComponents (covariantDeriv e Γ u) (iteratedCovariantDerivTwo e Γ u) y - innerWithComponents (divCovariantDeriv e Γ u) (covariantDeriv e Γ u) y - innerWithComponents (covariantDeriv e Γ u) Ru y,
    (s1.sub s2).sub s3, fun y hy c R c0 R0 hc hR => ?_⟩
  have nR : ‖Ru y‖ ≤ 4 * (R * ‖u y‖) := by
    refine (norm_piLp_le_two_mul_of_card_le_four _ (M := 2 * (R * ‖u y‖)) (fun i => norm_piLp_le_two_mul_of_card_le_four _ (fun j => ?_) (by positivity) le_rfl)
      (by positivity) le_rfl).trans (le_of_eq (by ring))
    exact ContinuousLinearMap.le_of_opNorm_le_of_le _ (hR i j) le_rfl
  have t0 := norm_nonneg (covariantDeriv e Γ u y)
  constructor
  · refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    have := norm_innerWithComponents_le (covariantDeriv e Γ u) (iteratedCovariantDerivTwo e Γ u) y
    have := norm_innerWithComponents_le (divCovariantDeriv e Γ u) (covariantDeriv e Γ u) y
    have := (norm_innerWithComponents_le (covariantDeriv e Γ u) Ru y).trans (mul_le_mul_of_nonneg_left nR t0)
    linarith
  · rw [divergence_sub (he.differentiableAt (s1.sub s2) hy) (he.differentiableAt s3 hy), divergence_sub (he.differentiableAt s1 hy) (he.differentiableAt s2 hy),
      divergence_innerWithComponents he (hΓ.cotangentTensor he) sT sH hy, divergence_innerWithComponents he hΓ sL sT hy, divergence_innerWithComponents he (hΓ.cotangentTensor he) sT sR hy]
    let Z : CotangentTensor W := WithLp.toLp 2 fun k => ∑ l, e.contractedCurvature y k l • covariantDerivAlong e Γ l u y +
      ∑ i, curvature e Γ y i k (covariantDerivAlong e Γ i u y)
    have hl : divergence e (Γ.cotangentTensor e) (iteratedCovariantDerivTwo e Γ u) y = covariantDeriv e Γ (divCovariantDeriv e Γ u) y + Z + divergence e (Γ.cotangentTensor e) Ru y := by
      ext1 k
      have := (Fact.out : ScalarIdentities).traceSecondCovariantDeriv_eq_divergence he hΓ.contDiffOn hu y hy k
      refine Eq.trans this ?_
      simp only [PiLp.add_apply, Z, covariantDeriv, Ru]
      abel
    have ti : ∀ i, ‖covariantDerivAlong e Γ i u y‖ ≤ ‖covariantDeriv e Γ u y‖ := fun i => PiLp.norm_apply_le (covariantDeriv e Γ u y) i
    have nZ : ‖Z‖ ≤ 2 * (4 * (c * ‖covariantDeriv e Γ u y‖) + 4 * (R * ‖covariantDeriv e Γ u y‖)) := by
      refine norm_piLp_le_two_mul_of_card_le_four _ (fun k => (norm_add_le _ _).trans (add_le_add (norm_sum_fin_four_le _ fun l => ?_)
        (norm_sum_fin_four_le _ fun i => ?_))) (by positivity) le_rfl
      · rw [norm_smul]; exact mul_le_mul (hc k l) (ti l) (norm_nonneg _) c0
      · exact ContinuousLinearMap.le_of_opNorm_le_of_le _ (hR i k) (ti i)
    have a1 := (abs_real_inner_le_norm (covariantDeriv e Γ u y) Z).trans (mul_le_mul_of_nonneg_left nZ t0)
    have a2 := (abs_real_inner_le_norm (iteratedCovariantDerivTwo e Γ u y) (Ru y)).trans
      (mul_le_mul_of_nonneg_left nR (norm_nonneg _))
    have e1 : covariantDeriv e (Γ.cotangentTensor e) (covariantDeriv e Γ u) y = iteratedCovariantDerivTwo e Γ u y := rfl
    have e2 : divergence e Γ (covariantDeriv e Γ u) y = divCovariantDeriv e Γ u y := rfl
    rw [hl, e1, e2, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm (covariantDeriv e Γ u y) (covariantDeriv e Γ (divCovariantDeriv e Γ u) y)]
    nlinarith [neg_abs_le ⟪covariantDeriv e Γ u y, Z⟫, le_abs_self ⟪iteratedCovariantDerivTwo e Γ u y, Ru y⟫]

theorem inner_antisymmetrize_eq_two_mul_of_antisymm {G B : CotangentTensor (CotangentTensor W)} (hG : ∀ i j, G j i = -G i j) : ⟪G, antisymmetrize W B⟫ = 2 * ⟪G, B⟫ := by
  have h : ∑ i, ∑ j, ⟪G i j, B j i⟫ = -∑ i, ∑ j, ⟪G i j, B i j⟫ := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hG i j, inner_neg_left]
  simp only [PiLp.inner_apply, antisymmetrize_apply, inner_sub_right, Finset.sum_sub_distrib, h]
  ring

theorem norm_fieldStrength_le_add [Fact TwoFormDecomposition] [Fact GaugeConnectionIdentities] {A : GaugePotential 2 2} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) (y : RealFourSpace) : ‖fieldStrength e A y‖ ≤ ‖selfDualFieldStrength e A y‖ + ‖antiSelfDualFieldStrength e A y‖ := by
  have := ((Fact.out : TwoFormDecomposition).eq_selfDual_add_antiSelfDual_of_skew (fieldStrength e A y) (((Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature he hA).2.2.2.1 y)).2.1
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [this, selfDualFieldStrength, antiSelfDualFieldStrength]
  nlinarith [mul_nonneg (norm_nonneg (selfDualComponents _ (fieldStrength e A y))) (norm_nonneg (antiSelfDualComponents _ (fieldStrength e A y)))]

theorem exists_field_sq_antiSelfDualFieldStrength_le [Fact ScalarIdentities] [Fact TwoFormDecomposition] [Fact GaugeConnectionIdentities] [Fact FieldStrengthIdentities] {A b : GaugePotential 2 2}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hb : ContDiffOn ℝ ∞ b U) {β : ℝ} (β0 : 0 ≤ β)
    (hβ : ∀ ξ η : RankTwoGaugeAlgebra, ‖InfinitesimalGaugeAlgebra.bracket ξ η‖ ≤ β * ‖ξ‖ * ‖η‖) :
    ∃ J : RealFourSpace → RealFourSpace, ContDiffOn ℝ ∞ J U ∧ ∀ y ∈ U,
    ‖J y‖ ≤ ‖b y‖ * (‖selfDualFieldStrength e A y‖ + ‖antiSelfDualFieldStrength e A y‖) ∧
    ‖antiSelfDualFieldStrength e A y‖ ^ 2 ≤ ‖selfDualFieldStrength e A y‖ ^ 2 + 2 * divergence e (0 : Connection ℝ) J y +
      (‖selfDualFieldStrength e A y‖ + ‖antiSelfDualFieldStrength e A y‖) * (‖fieldStrength e (A + b) y‖ + 4 * (β * ‖b y‖ ^ 2)) := by
  have hF : TwoFormDecomposition := Fact.out
  have hB : FieldStrengthIdentities := Fact.out
  obtain ⟨hm, sF, -, sk, -⟩ := (Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature he hA
  have sP : ContDiffOn ℝ ∞ (fun y => selfDualToTwoTensor _ (selfDualFieldStrength e A y)) U := (selfDualToTwoTensor RankTwoGaugeAlgebra ∘L selfDualComponents RankTwoGaugeAlgebra).contDiff.comp_contDiffOn sF
  have sM : ContDiffOn ℝ ∞ (fun y => antiSelfDualInclusion _ (antiSelfDualFieldStrength e A y)) U := (antiSelfDualInclusion RankTwoGaugeAlgebra ∘L antiSelfDualComponents RankTwoGaugeAlgebra).contDiff.comp_contDiffOn sF
  let G : RealFourSpace → CotangentTensor (CotangentTensor RankTwoGaugeAlgebra) := fun y => selfDualToTwoTensor _ (selfDualFieldStrength e A y) - antiSelfDualInclusion _ (antiSelfDualFieldStrength e A y)
  have sG : ContDiffOn ℝ ∞ G U := sP.sub sM
  refine ⟨innerWithComponents b G, contDiffOn_innerWithComponents hb sG, fun y hy => ?_⟩
  obtain ⟨-, -, -, -, nP, -, kP, -⟩ := hF.parts_of_inclusions (selfDualFieldStrength e A y)
  obtain ⟨-, -, -, -, -, nM, -, kM⟩ := hF.parts_of_inclusions (antiSelfDualFieldStrength e A y)
  have nG : ‖G y‖ ≤ ‖selfDualFieldStrength e A y‖ + ‖antiSelfDualFieldStrength e A y‖ := (norm_sub_le _ _).trans (by rw [nP, nM])
  refine ⟨(norm_innerWithComponents_le _ _ _).trans (mul_le_mul_of_nonneg_left nG (norm_nonneg _)), ?_⟩
  have kG : ∀ i j, G y j i = -G y i j := fun i j => by
    simp only [G, PiLp.sub_apply, kP i j, kM i j]; abel
  have d0 : divergence e ((adjointConnection A).cotangentTensor e) G y = 0 := by
    rw [divergence_sub (he.differentiableAt sP hy) (he.differentiableAt sM hy), (hB.divergence_fieldStrength_eq he hA y hy).1, sub_self]
  let Q : CotangentTensor (CotangentTensor RankTwoGaugeAlgebra) := WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (b y i) (b y j)
  have nQ : ‖Q‖ ≤ 4 * (β * ‖b y‖ ^ 2) := by
    refine (norm_piLp_le_two_mul_of_card_le_four _ (M := 2 * (β * ‖b y‖ ^ 2)) (fun i => norm_piLp_le_two_mul_of_card_le_four _ (fun j => ?_) (by positivity) le_rfl)
      (by positivity) le_rfl).trans (le_of_eq (by ring))
    refine (hβ _ _).trans ?_
    rw [sq, mul_assoc]
    gcongr <;> exact PiLp.norm_apply_le _ _
  have e1 : fieldStrength e (A + b) y = fieldStrength e A y + antisymmetrize _ (covariantDeriv e ((adjointConnection A).cotangentTensor e) b y) + Q := by
    ext1 i; ext1 j
    exact hB.fieldStrength_add (he.differentiableAt hA hy) (he.differentiableAt hb hy) i j
  have e2 : ⟪G y, fieldStrength e A y⟫ = ‖selfDualFieldStrength e A y‖ ^ 2 - ‖antiSelfDualFieldStrength e A y‖ ^ 2 := by
    have := (hF.eq_selfDual_add_antiSelfDual_of_skew (fieldStrength e A y) (sk y)).1
    rw [← nP, ← nM]
    conv_lhs => rw [this]
    simp only [G, selfDualFieldStrength, antiSelfDualFieldStrength, inner_sub_left, inner_add_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm]; ring
  have e3 : ⟪G y, fieldStrength e (A + b) y⟫ = ‖selfDualFieldStrength e A y‖ ^ 2 - ‖antiSelfDualFieldStrength e A y‖ ^ 2 +
      2 * divergence e (0 : Connection ℝ) (innerWithComponents b G) y + ⟪G y, Q⟫ := by
    rw [e1, inner_add_right, inner_add_right, e2, inner_antisymmetrize_eq_two_mul_of_antisymm kG, divergence_innerWithComponents he (hm.cotangentTensor he) hb sG hy, d0,
      inner_zero_right, add_zero, real_inner_comm]
  have a1 := (abs_real_inner_le_norm (G y) (fieldStrength e (A + b) y)).trans
    (mul_le_mul_of_nonneg_right nG (norm_nonneg _))
  have a2 := (abs_real_inner_le_norm (G y) Q).trans
    (mul_le_mul nG nQ (norm_nonneg _) (by positivity))
  linarith [neg_abs_le ⟪G y, fieldStrength e (A + b) y⟫, le_abs_self ⟪G y, Q⟫]

end CutoffDivergenceEnergyBound
end MonopoleEquations
