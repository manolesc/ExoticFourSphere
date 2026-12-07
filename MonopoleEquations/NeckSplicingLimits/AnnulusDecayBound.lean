import MonopoleEquations.NeckSplicingLimits.NeckDecayWeightBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckDecayBound
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def AnnulusDecayBound (K ε b₀ C : ℝ) : Prop := ∀ (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (γ : Fin 4 → (W →L[ℝ] W')) (e : Frame) (Γ : Connection W)
  (χ : RealFourSpace → W) (z : RealFourSpace) (a b B δ m₁ m₂ : ℝ), IsAnticommutingSymbol γ → 0 < a → a < b → b ≤ b₀ → 0 ≤ B → 0 < δ → δ ≤ 1 →
  e.IsSmoothOn (ball z (2 * b)) → FrameBoundedOn e (ball z (2 * b)) 1 K →
  Γ.IsMetricOn (annulus z (a / 2) (2 * b)) → ContDiffOn ℝ ∞ χ (annulus z (a / 2) (2 * b)) →
  (∀ y ∈ annulus z a b, ‖covariantFirstOrderOperator e Γ γ χ y‖ ≤ ε * ‖χ y‖ / ‖y - z‖ + B * ‖y - z‖ ^ (δ - 3) ∧
    ‖sumCovariantDerivSq e Γ χ y‖ ≤ ε * ‖χ y‖ / ‖y - z‖ ^ 2 + ε * √(iteratedCovariantDerivNormSq e Γ 1 χ y) / ‖y - z‖ +
      B * ‖y - z‖ ^ (δ - 4)) →
  (∀ y, ‖y - z‖ = a → ‖χ y‖ ≤ m₁ / a ^ 2) → (∀ y, ‖y - z‖ = b → ‖χ y‖ ≤ m₂ / b ^ 2) →
  ∀ y ∈ annulus z a b, ‖χ y‖ ≤ C * (m₁ * (a / ‖y - z‖) ^ (1 / 4 : ℝ) +
    m₂ * (‖y - z‖ / b) ^ (7 / 4 : ℝ) + B * ‖y - z‖ ^ δ) / ‖y - z‖ ^ 2

theorem mem_annulus {p x : RealFourSpace} {a b : ℝ} : x ∈ annulus p a b ↔ a < ‖x - p‖ ∧ ‖x - p‖ < b := by
  unfold annulus
  rw [mem_diff, mem_ball, mem_closedBall, dist_eq_norm, not_le]
  exact and_comm

theorem norm_le_max_mul_sq_div_sq_of_sphere {χ : RealFourSpace → V} {z : RealFourSpace} {R lam M : ℝ} (hR : 0 < R) (hlam : 0 < lam)
    (h : ∀ x, ‖x - z‖ = R * lam → ‖χ x‖ ≤ M / lam ^ 2) :
    ∀ x, ‖x - z‖ = R * lam → ‖χ x‖ ≤ max M 0 * R ^ 2 / (R * lam) ^ 2 := by
  intro x hx
  have e : max M 0 * R ^ 2 / (R * lam) ^ 2 = max M 0 / lam ^ 2 := by field_simp
  rw [e]
  exact (h x hx).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

theorem norm_le_neckWeight_div_sq_of_chiralOperatorAdjoint [Fact CovariantDerivCommutatorIdentities] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (hWS : SpinorSecondOrderCurvatureIdentities) (hGC : GaugeConnectionIdentities)
    (hFA : TwoFormDecomposition) (hCl : IsAnticommutingSymbol P.adjointSymbol) {K1 ε b₀ Cc : ℝ} (hCD : AnnulusDecayBound K1 ε b₀ Cc) (hCc : 0 < Cc)
    {e : Frame} {A : GaugePotential r s} {χ h : RealFourSpace → V} {jj : ℕ → RealFourSpace → ℝ} {x₀ z : RealFourSpace}
    {R₀ lam ρ K' S η' η R δ T Mi Mo θ : ℝ}
    (hU : e.IsSmoothOn (ball x₀ R₀)) (hfr : FrameBoundedOn e (ball x₀ R₀) 1 K1) (hA : ContDiffOn ℝ ∞ A (ball x₀ R₀))
    (hχ : ContDiffOn ℝ ∞ χ (ball x₀ R₀))
    (hdom : ∀ y ∈ ball x₀ R₀, ∑ a, ∑ b, iteratedCovariantDerivNormSq e (adjointConnection A) 0 (fun y => fieldStrength e A y a b) y ≤ jj 0 y)
    (hj0 : ∀ y ∈ ball x₀ R₀, 0 ≤ jj 0 y)
    (hadj : ∀ x ∈ ball x₀ R₀, P.chiralOperatorAdjoint e A χ x = h x ∧ ‖h x‖ ≤ K' ∧
      iteratedCovariantDerivNormSq e (P.positiveSpinorConnection e A) 1 h x ≤ K' * (1 + jj 0 x))
    (hS : ∀ x ∈ ball x₀ R₀, |e.scalarCurvature x| ≤ S ∧ ∀ i j k, |e.connectionCoeff i j k x| ≤ S) (hS0 : 0 ≤ S)
    (hz : z ∈ ball x₀ (R₀ / 2)) (hlam : 0 < lam) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hR : 0 < R) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hδb : δ ≤ b₀) (hδR : δ ≤ R₀ / 4) (hδS : δ * (16 * S + 16) ≤ ε)
    (hδη : δ * (2 * (Cc * (max K' 0 + (∑ i, ‖P.symbol i‖) * √(max K' 0) * (1 + 2 * η')) + 1)) ≤ η)
    (hη'c : ((∑ a, ‖P.quaternionMul (imaginaryUnits a)‖) * ‖P.infinitesimalAction‖) * (2 * η') ≤ ε / 2) (hη'0 : 0 ≤ η') (hθ : 0 < θ)
    (hneck : ∀ x ∈ annulus z (R * lam) (δ * ρ), √(jj 0 x) ≤ η' * neckWeight θ (R * lam) (δ * ρ) ‖x - z‖ / ‖x - z‖ ^ 2)
    (hin : ∀ x, ‖x - z‖ = R * lam → ‖χ x‖ ≤ Mi / lam ^ 2)
    (hout : ∀ x, ‖x - z‖ = δ * ρ → ‖χ x‖ ≤ Mo / ρ ^ 2)
    (hT : 1 ≤ T) (hTc : Cc * (max Mi 0 * R ^ 2 + max Mo 0 * δ ^ 2) ≤ η / 2 * T ^ (1/4 : ℝ))
    (hη : 0 < η) :
    ∀ x ∈ annulus z (T * R * lam) (δ / T * ρ),
      ‖χ x‖ ≤ η * neckWeight (1/4) (T * R * lam) (δ / T * ρ) ‖x - z‖ / ‖x - z‖ ^ 2 := by
  intro x hx
  set a := R * lam with ha_def
  set b := δ * ρ with hb_def
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hT0 : 0 < T := by linarith
  have hbδ : b ≤ δ := by rw [hb_def]; nlinarith
  have e1 : T * R * lam = T * a := by rw [ha_def]; ring
  have e2 : δ / T * ρ = b / T := by rw [hb_def]; ring
  rw [e1, e2] at hx ⊢
  obtain ⟨hx1, hx2⟩ := mem_annulus.1 hx
  have haTa : a ≤ T * a := le_mul_of_one_le_left ha.le hT
  have hbTb : b / T ≤ b := div_le_self hb.le hT
  have hab : a < b := by linarith
  have hxab : x ∈ annulus z a b := mem_annulus.2 ⟨by linarith, by linarith⟩
  set K2 := max K' 0 with hK2
  set G := ∑ i, ‖P.symbol i‖ with hG
  set c0 := (∑ a, ‖P.quaternionMul (imaginaryUnits a)‖) * ‖P.infinitesimalAction‖ with hc0
  set B := K2 + G * √K2 * (1 + 2 * η') with hB
  have hK20 : 0 ≤ K2 := le_max_right _ _
  have hε : 0 < ε := lt_of_lt_of_le (by positivity) hδS
  have hB0 : 0 ≤ B := by positivity
  have hKB : K' ≤ B := by
    have : K' ≤ K2 := le_max_left _ _
    have : 0 ≤ G * √K2 * (1 + 2 * η') := by positivity
    linarith
  have hsub : ball z (2 * b) ⊆ ball x₀ R₀ := by
    intro y hy
    rw [mem_ball] at hy hz ⊢
    calc dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle _ _ _
      _ < 2 * b + R₀ / 2 := add_lt_add hy hz
      _ ≤ R₀ := by linarith
  have hsub' : annulus z (a / 2) (2 * b) ⊆ ball x₀ R₀ := diff_subset.trans hsub
  have hsub'' : annulus z a b ⊆ ball x₀ R₀ := fun y hy => hsub (ball_subset_ball (by linarith) hy.1)
  have hsm : e.IsSmoothOn (ball z (2 * b)) :=
    ⟨isOpen_ball, hU.contDiffOn.mono hsub, fun y hy => hU.isInvertible y (hsub hy)⟩
  have hfb : FrameBoundedOn e (ball z (2 * b)) 1 K1 := fun y hy => hfr y (hsub hy)
  have hm := (hGC.connections_isMetricOn hP hU hA).2.2
  have hmet : (P.negativeSpinorConnection e A).IsMetricOn (annulus z (a / 2) (2 * b)) :=
    ⟨hm.contDiffOn.mono hsub', fun y hy => hm.inner_apply_eq_neg y (hsub' hy)⟩
  have hanti := (hGC.adjointConnection_isMetricOn_and_curvature hU hA).2.2.2.1
  have hyp : ∀ y ∈ annulus z a b, ‖covariantFirstOrderOperator e (P.negativeSpinorConnection e A) P.adjointSymbol χ y‖ ≤ ε * ‖χ y‖ / ‖y - z‖ +
      B * ‖y - z‖ ^ ((1:ℝ) - 3) ∧ ‖sumCovariantDerivSq e (P.negativeSpinorConnection e A) χ y‖ ≤ ε * ‖χ y‖ / ‖y - z‖ ^ 2 +
      ε * √(iteratedCovariantDerivNormSq e (P.negativeSpinorConnection e A) 1 χ y) / ‖y - z‖ + B * ‖y - z‖ ^ ((1:ℝ) - 4) := by
    intro y hy
    have hyU := hsub'' hy
    obtain ⟨hy1, hy2⟩ := mem_annulus.1 hy
    set t := ‖y - z‖ with ht_def
    have ht : 0 < t := ha.trans hy1
    have ht1 : t ≤ 1 := by linarith
    obtain ⟨hadjy, hh, hsq⟩ := hadj y hyU
    constructor
    · have hdir : covariantFirstOrderOperator e (P.negativeSpinorConnection e A) P.adjointSymbol χ y = -(P.chiralOperatorAdjoint e A χ y) := by
        unfold QuaternionicRepresentation.chiralOperatorAdjoint; simp
      rw [hdir, norm_neg, hadjy, rpow_one_sub_three_eq_one_div_sq ht]
      have h1 : 1 ≤ 1 / t ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have h2 : 0 ≤ ε * ‖χ y‖ / t := by positivity
      calc ‖h y‖ ≤ K' := hh
        _ ≤ B := hKB
        _ ≤ B * (1 / t ^ 2) := le_mul_of_one_le_right hB0 h1
        _ ≤ _ := le_add_of_nonneg_left h2
    · have hJ0 := hj0 y hyU
      have hfM : ‖antiSelfDualFieldStrength e A y‖ ≤ √(jj 0 y) := by
        apply Real.le_sqrt_of_sq_le
        refine (norm_antiSelfDualFieldStrength_sq_le hFA e A y (hanti y)).trans ?_
        have := hdom y hyU
        simpa only [iteratedCovariantDerivNormSq_zero] using this
      obtain ⟨o1, o2⟩ := neckWeight_nonneg_and_le_two hθ ha hy1 hy2
      have hJ : √(jj 0 y) ≤ 2 * η' / t ^ 2 := by
        refine (hneck y hy).trans ?_
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [mul_comm 2 η']
        exact mul_le_mul_of_nonneg_left o2 hη'0
      have hL := norm_sumCovariantDerivSq_le P hP hWS hGC hU hA hχ (fun x hx => (hadj x hx).1) hyU (hS y hyU).1
        (hS y hyU).2 (hfM.trans hJ)
      have hSt : t * (16 * S + 16) ≤ ε :=
        (mul_le_mul_of_nonneg_right (by linarith : t ≤ δ) (by positivity)).trans hδS
      have hHs : iteratedCovariantDerivNormSq e (P.positiveSpinorConnection e A) 1 h y ≤ K2 * (1 + jj 0 y) :=
        hsq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
      have hAr := pointwise_bound_le_of_small_radius (S := S) (c0 := c0) (G := G) (K2 := K2) (η' := η') (ε := ε)
        (X := ‖χ y‖) (Y := √(iteratedCovariantDerivNormSq e (P.negativeSpinorConnection e A) 1 χ y)) ht ht1 hS0 hSt (by positivity) hη'c
        (by positivity) hK20 hη'0 (norm_nonneg _) (Real.sqrt_nonneg _) hJ0 hJ hHs
      rw [Real.sqrt_sq (Real.sqrt_nonneg _)] at hAr
      rw [rpow_one_sub_four_eq_one_div_pow_three ht]
      exact hL.trans hAr
  have hin' := norm_le_max_mul_sq_div_sq_of_sphere hR hlam hin
  have hout' := norm_le_max_mul_sq_div_sq_of_sphere hδ hρ hout
  have hC := hCD V V P.adjointSymbol e (P.negativeSpinorConnection e A) χ z a b B 1 (max Mi 0 * R ^ 2) (max Mo 0 * δ ^ 2) hCl ha hab
    (hbδ.trans hδb) hB0 one_pos le_rfl hsm hfb hmet (hχ.mono hsub') hyp hin' hout' x hxab
  refine hC.trans ?_
  have htx : 0 < ‖x - z‖ := ha.trans (by linarith)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hBb : Cc * B * b ≤ η / 2 := by
    have k0 : Cc * B * b ≤ Cc * B * δ := mul_le_mul_of_nonneg_left hbδ (by positivity)
    have k1 : δ * (2 * (Cc * B + 1)) = 2 * (Cc * B * δ) + 2 * δ := by ring
    linarith
  exact decay_bound_le_mul_neckWeight hCc.le (by positivity) (by positivity) hB0 hT ha hx1 hx2 hTc hBb hη.le
end NeckDecayBound
end MonopoleEquations
