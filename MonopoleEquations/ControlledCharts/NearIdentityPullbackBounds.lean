import MonopoleEquations.ControlledCharts.ScaledTubeChartCorrectionDerivBounds
open scoped ContDiff Topology Real RealInnerProductSpace Nat
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

def NearIdentityPullbackBounds (B ε₀ C : ℝ) : Prop := 0 < ε₀ ∧ 1 ≤ C ∧
  ∀ (um b : RealFourSpace → ℝ) (G : RealFourSpace → RealFourSpace) (ε W : ℝ), 0 ≤ ε → ε ≤ ε₀ → 0 ≤ W → IsSmoothWithDerivBound 18 (ball 0 2) um B →
    (∀ x ∈ ball (0 : RealFourSpace) 2, ∀ v, B⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv um x v, v⟫) →
    IsSmoothWithDerivBound 17 (ball 0 1) (fun y => G y - y) ε → MapsTo G (ball 0 1) (ball 0 2) → IsSmoothWithDerivBound 12 (ball 0 1) b W →
    let v : RealFourSpace → ℝ := fun y => um (G y) + Real.log |(fderiv ℝ G y).det|
    IsSmoothWithDerivBound 16 (ball 0 1) v C ∧ (∀ y ∈ ball (0 : RealFourSpace) 1, (∀ z, C⁻¹ * ‖z‖ ^ 2 ≤ ⟪complexSecondDeriv v y z, z⟫) ∧
      (fderiv ℝ G y).IsInvertible ∧ (complexLinearPart (fderiv ℝ G y).inverse).IsInvertible) ∧
    IsSmoothWithDerivBound 12 (ball 0 1) (fun y => b y • (complexLinearPart (fderiv ℝ G y).inverse ∘L fderiv ℝ G y - 1)) (C * ε * W) ∧
    IsSmoothWithDerivBound 12 (ball 0 1) (fun y => b y • (adjointConj (complexLinearPart (fderiv ℝ G y).inverse).inverse (complexSecondDeriv um (G y)) - complexSecondDeriv v y))
      (C * ε * W) ∧
    IsSmoothWithDerivBound 12 (ball 0 1) (fun y => b y * (potentialLogVolume um (G y) - potentialLogVolume v y)) (C * ε * W)

lemma exists_nearIdentityPullbackBounds (h : PotentialPullbackPerturbation) (B : ℝ) (hB : 1 ≤ B) : ∃ ε₀ C, NearIdentityPullbackBounds B ε₀ C := h B hB

lemma potentialLogVolume_congr {u u' : RealFourSpace → ℝ} {y : RealFourSpace} (h1 : u y = u' y) (h2 : complexSecondDeriv u y = complexSecondDeriv u' y) :
    potentialLogVolume u y = potentialLogVolume u' y := by
  unfold potentialLogVolume potentialFrame Frame.volumeDensity; simp only [h1, h2]

namespace ScaledTubeChartData
variable [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties]
variable {c : ConstantChoice} {L : ℝ} {D : TubeFace} {p : ComplexTwoSpace} {α β : ℝ} {G PhE : RealFourSpace → RealFourSpace} {εG CM : ℝ}

lemma exists_multiplicityLe_chart [Fact MultiplicityCalculus] (h : ScaledTubeChartData c L D p α β G PhE εG CM) :
    ∃ n : ℕ, MultiplicityLe (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β)) (ball 0 1) n ∧
      (n : ℝ) ≤ 3 * (c.lengthOffset + tubeLogWeight c.initialDepth D p) := by
  have hα := h.alpha_pos
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast h.beta_pos.ne'
  have key : ∀ x ∈ ball (0 : RealFourSpace) 1, ∀ x' ∈ ball (0 : RealFourSpace) 1,
      realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) x = realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) x' →
      ∃ (k : Unit) (m n : ℤ), |(m : ℝ)| ≤ α ∧ |(n : ℝ)| ≤ 0 ∧
        x' = (fun (_ : Unit) (m : ℤ) (_ : ℤ) (x : RealFourSpace) => PhE (G x + complexPairToRealFourSpace ((2 * π * Complex.I * m / α : ℂ), 0))) k m n x := by
    intro x hx x' hx' hxx
    have e1 : (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) (realFourSpaceToComplexPair x) = (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) (realFourSpaceToComplexPair x') :=
      complexPairToRealFourSpace_inj.1 hxx
    rw [h.faceChart_comp_scaledExpChart_eq_tubeChart x hx, h.faceChart_comp_scaledExpChart_eq_tubeChart x' hx'] at e1
    have e2 := h.injOn_tubeChart (h.mem_tubeDomain_of_mem_deepLocus _ (h.scaledExpChart_mem_deepLocus hx)) (h.mem_tubeDomain_of_mem_deepLocus _ (h.scaledExpChart_mem_deepLocus hx')) e1
    set ξ := realFourSpaceToComplexPair (G x)
    set ξ' := realFourSpaceToComplexPair (G x')
    have e3 : Complex.exp (α * ξ'.1) = Complex.exp (α * ξ.1) := by
      have := congrArg Prod.fst e2
      simp only [scaledExpChart_fst] at this
      exact (mul_left_cancel₀ h.basePoint_fst_ne_zero this).symm
    have e4 : ξ'.2 = ξ.2 := by
      have := congrArg Prod.snd e2
      simp only [scaledExpChart_snd] at this
      exact (mul_left_cancel₀ hβ' (add_left_cancel this)).symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e3
    have e5 : ξ' = ξ + ((2 * π * Complex.I * n / α : ℂ), 0) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add]
        field_simp
        linear_combination hn
      · simp only [Prod.snd_add, add_zero]; exact e4
    refine ⟨(), n, 0, ?_, by simp, ?_⟩
    · have hb : ‖ξ'.1 - ξ.1‖ < 3 := by
        have h1 : ‖ξ'.1‖ ≤ ‖G x'‖ := (norm_fst_le _).trans (norm_realFourSpaceToComplexPair_le _)
        have h2 : ‖ξ.1‖ ≤ ‖G x‖ := (norm_fst_le _).trans (norm_realFourSpaceToComplexPair_le _)
        have h3 := h.correction_mem_ball x hx
        have h4 := h.correction_mem_ball x' hx'
        simp only [mem_ball, dist_zero_right] at h3 h4
        calc ‖ξ'.1 - ξ.1‖ ≤ ‖ξ'.1‖ + ‖ξ.1‖ := norm_sub_le _ _
          _ < 3 := by linarith
      have hd : ξ'.1 - ξ.1 = 2 * π * Complex.I * n / α := by rw [e5]; simp
      rw [hd] at hb
      have hnorm : ‖(2 * π * Complex.I * n / α : ℂ)‖ = 2 * π * |(n : ℝ)| / α := by
        rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I]
        simp only [Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          abs_of_pos hα, Complex.norm_intCast]
        ring
      rw [hnorm, div_lt_iff₀ hα] at hb
      have := Real.pi_gt_three
      nlinarith [abs_nonneg (n : ℝ)]
    · have hx'G : G x' = G x + complexPairToRealFourSpace ((2 * π * Complex.I * n / α : ℂ), 0) := by
        rw [← complexPairToRealFourSpace_realFourSpaceToComplexPair (G x'), ← complexPairToRealFourSpace_realFourSpaceToComplexPair (G x), ← complexPairToRealFourSpace_add]
        exact congrArg complexPairToRealFourSpace e5
      show x' = PhE (G x + complexPairToRealFourSpace ((2 * π * Complex.I * (n : ℤ) / α : ℂ), 0))
      rw [← hx'G, h.inverse_correction_apply x' hx']
  obtain ⟨N, hN, hNle⟩ := (Fact.out : MultiplicityCalculus).multiplicityLe_of_integer_translates (κ := Unit) (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β))
    (ball 0 1) α 0 (fun _ m _ x => PhE (G x + complexPairToRealFourSpace ((2 * π * Complex.I * m / α : ℂ), 0))) hα.le le_rfl key
  refine ⟨N, hN, ?_⟩
  simp only [Fintype.card_unit, Nat.cast_one, one_mul, mul_zero, zero_add, mul_one] at hNle
  have hraw : 1 ≤ c.lengthOffset + tubeLogWeight c.initialDepth D p := by
    have := (h.complexSecondDeriv_coercive_and_mem_deepLocus 0 (mem_ball_self (by norm_num))).2.2.2.1
    rw [realFourSpaceToComplexPair_zero, scaledExpChart_zero] at this
    linarith [h.one_le_lengthOffset, h.terminalDepth_nonneg]
  linarith [h.alpha_le_lengthOffset_add_tubeLogWeight]

end ScaledTubeChartData

end MonopoleEquations.TubeChartEstimates
