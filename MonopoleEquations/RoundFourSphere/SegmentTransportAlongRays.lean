import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RayTransportFromInfinity
variable {r s : ℕ}

theorem contDiffOn_quaternionNegInv_and_involutive [Fact NegInvPullbackIsConformal] :
    ContDiffOn ℝ ∞ quaternionNegInv {0}ᶜ ∧ ∀ y, quaternionNegInv (quaternionNegInv y) = y ∧ ‖quaternionNegInv y‖ = ‖y‖⁻¹ :=
  ((Fact.out : NegInvPullbackIsConformal) 0 0 (0 : GaugePotential 0 0) univ isOpen_univ contDiffOn_const).1

theorem ofQuaternion_smul (c : ℝ) (p : ℍ) : ofQuaternion (c • p) = c • ofQuaternion p := by
  ext m; fin_cases m <;> simp [ofQuaternion, quaternionCoords]

theorem quaternionNegInv_smul (R : ℝ) (x : RealFourSpace) : quaternionNegInv (R • x) = R⁻¹ • quaternionNegInv x := by
  have h1 : toQuaternion (R • x) = R • toQuaternion x := by ext <;> simp [toQuaternion]
  rw [quaternionNegInv, h1, smul_inv₀, ← smul_neg, ofQuaternion_smul, quaternionNegInv]

theorem rayInChartAtInfinity_eq (Y θ : RealFourSpace) (R τ : ℝ) : rayInChartAtInfinity Y θ R τ = τ • quaternionNegInv (τ • Y + R • θ) := by
  rw [rayInChartAtInfinity, ← smul_neg, ofQuaternion_smul, quaternionNegInv]

theorem rayInChartAtInfinity_of_pos (Y θ : RealFourSpace) (R : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    rayInChartAtInfinity Y θ R τ = quaternionNegInv (Y + (R / τ) • θ) := by
  have h : τ • Y + R • θ = τ • (Y + (R / τ) • θ) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hτ.ne']
  rw [rayInChartAtInfinity_eq, h, quaternionNegInv_smul, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem contract_smul (c : ℝ) (u : RealFourSpace) (a : CotangentTensor W) : contract (c • u) a = c • contract u a := by
  simp [contract, Finset.smul_sum, smul_smul]

theorem contract_pullbackPotential {r s : ℕ} (A : GaugePotential r s) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (u x : RealFourSpace) :
    contract u (pullbackPotential A ψ O x) = contract (O x u) (A (ψ x)) := by
  have hu : u = ∑ i, u i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  have hO : O x u = ∑ i, u i • O x (EuclideanSpace.single i 1) := by
    conv_lhs => rw [hu]
    simp
  rw [hO]
  simp only [contract, pullbackPotential, pullbackTensorMap, piLpCLM_apply]
  simp [Finset.smul_sum, Finset.sum_smul, smul_smul, piLpProj_apply]
  exact Finset.sum_comm

theorem contDiff_contract : ContDiff ℝ ∞ (fun p : RealFourSpace × CotangentTensor W => contract p.1 p.2) := by
  unfold contract
  refine ContDiff.sum fun m _ => ?_
  exact ((EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).contDiff.comp contDiff_fst).smul
    ((piLpProj W m).contDiff.comp contDiff_snd)

end

theorem mem_segment_or_mem_segment_or_mem_segment (a b c : ℝ) : b ∈ segment ℝ a c ∨ a ∈ segment ℝ b c ∨ c ∈ segment ℝ a b := by
  simp only [segment_eq_uIcc, Set.mem_uIcc]
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;> tauto

theorem add_smul_mem_segment (Y θ : RealFourSpace) {a b c : ℝ} (h : b ∈ segment ℝ a c) :
    Y + b • θ ∈ segment ℝ (Y + a • θ) (Y + c • θ) := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := h
  refine ⟨p, q, hp, hq, hpq, ?_⟩
  obtain rfl : p = 1 - q := by linarith
  simp only [smul_eq_mul]
  module

theorem add_smul_ne_zero_of_norm_lt {Y θ : RealFourSpace} {R t : ℝ} (h : ‖Y‖ < R * ‖θ‖) (ht : R ≤ t) : Y + t • θ ≠ 0 := by
  intro h0
  have hR : 0 < R := by
    by_contra hR; push Not at hR
    nlinarith [norm_nonneg Y, norm_nonneg θ]
  have e : t • θ = -Y := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact h0
  have := congrArg norm e
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (hR.le.trans ht)] at this
  nlinarith [norm_nonneg θ]

theorem segmentParallelTransport_mul_of_collinear [Fact SegmentTransportProperties] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) (Y θ : RealFourSpace) (a b c : ℝ) :
    segmentParallelTransport A (Y + b • θ) (Y + c • θ) * segmentParallelTransport A (Y + a • θ) (Y + b • θ) = segmentParallelTransport A (Y + a • θ) (Y + c • θ) := by
  have P := ((Fact.out : SegmentTransportProperties) r s univ A isOpen_univ convex_univ hA.contDiffOn).1
  have U : ∀ p q : RealFourSpace, segmentParallelTransport A p q ∈ unitary (GaugeAmbientAlgebra r s) := fun p q => (P p trivial q trivial).1
  have St : ∀ p q : RealFourSpace, segmentParallelTransport A q p = star (segmentParallelTransport A p q) := fun p q => (P p trivial q trivial).2.1
  have Co : ∀ p q z : RealFourSpace, z ∈ segment ℝ p q → segmentParallelTransport A p q = segmentParallelTransport A z q * segmentParallelTransport A p z :=
    fun p q z hz => (P p trivial q trivial).2.2.2 z hz
  rcases mem_segment_or_mem_segment_or_mem_segment a b c with h | h | h
  · exact (Co _ _ _ (add_smul_mem_segment Y θ h)).symm
  · rw [Co _ _ _ (add_smul_mem_segment Y θ h), St (Y + a • θ) (Y + b • θ), mul_assoc,
      Unitary.star_mul_self_of_mem (U _ _), mul_one]
  · rw [Co _ _ _ (add_smul_mem_segment Y θ h), St (Y + c • θ) (Y + b • θ), ← mul_assoc,
      Unitary.star_mul_self_of_mem (U _ _), one_mul]

theorem segmentParallelTransport_mem_unitary [Fact SegmentTransportProperties] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) (x y : RealFourSpace) :
    segmentParallelTransport A x y ∈ unitary (GaugeAmbientAlgebra r s) :=
  (((Fact.out : SegmentTransportProperties) r s univ A isOpen_univ convex_univ hA.contDiffOn).1 x trivial y trivial).1

end RayTransportFromInfinity
end MonopoleEquations
