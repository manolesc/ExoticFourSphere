import MonopoleEquations.ExponentialDecay.FirstOrderPointwiseLowerBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace AdjointMatterCovariantDeriv
open PlanarFieldEquations

theorem contDiffOn_scaledPolarizedMomentMap {U : Set ℂ} (t : GaugeFactor 2 2 → ℝ) (k : Fin 3) {Φ : ℂ → MatterSpace} (hΦ : ContDiffOn ℝ ∞ Φ U) :
    ContDiffOn ℝ ∞ (fun x => scaledPolarizedMomentMap t (Φ x) (Φ x) k) U := by
  exact ((scaledMomentMapBilinear t k).contDiff.comp_contDiffOn hΦ).clm_apply hΦ

theorem neg_le_sum_second_deriv_couplingWeightedInner_self (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (H : bifundamentalDoubletFirstRep.BracketIdentities) {t : GaugeFactor 2 2 → ℝ} (ht : ∀ f, 0 < t f)
    {U : Set ℂ} (ho : IsOpen U) {z : ℂ} (hz : z ∈ U) (u₁ u₂ : ℂ) {A₁ A₂ a b : ℂ → GaugeAlgebra} {Φ : ℂ → MatterSpace}
    {σ P Q : ℂ → ℝ} (hA₁ : ContDiffOn ℝ ∞ A₁ U) (hA₂ : ContDiffOn ℝ ∞ A₂ U) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hΦ : ContDiffOn ℝ ∞ Φ U) (hσ : ContDiffOn ℝ ∞ σ U)
    (hP : ContDiffOn ℝ ∞ P U) (hQ : ContDiffOn ℝ ∞ Q U) (hPp : ∀ x ∈ U, 0 < P x) (hQp : ∀ x ∈ U, 0 < Q x)
    (H1 : ∀ x ∈ U, (Q x / P x) • adjointCovariantDeriv u₁ A₁ a x =
      (Real.exp (σ x) * Q x) • scaledPolarizedMomentMap t (Φ x) (Φ x) 0 - adjointCovariantDeriv u₂ A₂ b x)
    (H2 : ∀ x ∈ U, (Q x / P x) • adjointCovariantDeriv u₂ A₂ a x =
      adjointCovariantDeriv u₁ A₁ b x - (Real.exp (σ x) * Q x) • scaledPolarizedMomentMap t (Φ x) (Φ x) 2)
    (H3 : fderiv ℝ A₂ z u₁ - fderiv ℝ A₁ z u₂ + InfinitesimalGaugeAlgebra.bracket (A₁ z) (A₂ z) =
      -(Real.exp (σ z) ^ 2) • (InfinitesimalGaugeAlgebra.bracket ((Q z)⁻¹ • b z) ((P z)⁻¹ • a z) - scaledPolarizedMomentMap t (Φ z) (Φ z) 1))
    (H4 : matterCovariantDeriv u₁ A₁ Φ z - imaginaryUnitAction 1 (matterCovariantDeriv u₂ A₂ Φ z) =
      -(1 / 2 : ℝ) • (fderiv ℝ (fun x => σ x + Real.log (P x * Q x)) z u₁ • Φ z -
        fderiv ℝ (fun x => σ x + Real.log (P x * Q x)) z u₂ • imaginaryUnitAction 1 (Φ z)) +
      Real.exp (σ z) • (imaginaryUnitAction 0 (infinitesimalRepresentation ((P z)⁻¹ • a z) (Φ z)) + imaginaryUnitAction 2 (infinitesimalRepresentation ((Q z)⁻¹ • b z) (Φ z)))) :
    -(Q z / P z * (fderiv ℝ P z u₁ ^ 2 + fderiv ℝ P z u₂ ^ 2) * ‖Φ z‖ ^ 2) ≤
      fderiv ℝ (fun x => Q x / P x * fderiv ℝ (fun y => couplingWeightedInner t (a y) (a y)) x u₁) z u₁ +
      fderiv ℝ (fun x => Q x / P x * fderiv ℝ (fun y => couplingWeightedInner t (a y) (a y)) x u₂) z u₂ := by
  have ht0 : ∀ f, t f ≠ 0 := fun f => (ht f).ne'
  have hPz := hPp z hz
  have hQz := hQp z hz
  have hN : ContDiffOn ℝ ∞ (fun x => Q x / P x) U := hQ.div hP fun x hx => (hPp x hx).ne'
  have e1 := fderiv_mul_fderiv_couplingWeightedInner_self t ho hz u₁ (N := fun x => Q x / P x) hN hA₁ ha
  have e2 := fderiv_mul_fderiv_couplingWeightedInner_self t ho hz u₂ (N := fun x => Q x / P x) hN hA₂ ha
  rw [e1, e2]
  have hg : ContDiffOn ℝ ∞ (fun x => Real.exp (σ x) * Q x) U :=
    (Real.contDiff_exp.comp_contDiffOn hσ).mul hQ
  have hS : ∀ k, ContDiffOn ℝ ∞ (fun x => (Real.exp (σ x) * Q x) • scaledPolarizedMomentMap t (Φ x) (Φ x) k) U :=
    fun k => hg.smul (contDiffOn_scaledPolarizedMomentMap t k hΦ)
  have hc := adjointCovariantDeriv_comm ho hz u₁ u₂ hA₁ hA₂ hb
  rw [H3] at hc
  have hX : couplingWeightedInner t (a z) (adjointCovariantDeriv u₁ A₁ (fun x => (Q x / P x) • adjointCovariantDeriv u₁ A₁ a x) z) +
      couplingWeightedInner t (a z) (adjointCovariantDeriv u₂ A₂ (fun x => (Q x / P x) • adjointCovariantDeriv u₂ A₂ a x) z) =
      -couplingWeightedInner t (a z) (InfinitesimalGaugeAlgebra.bracket (-(Real.exp (σ z) ^ 2) •
          (InfinitesimalGaugeAlgebra.bracket ((Q z)⁻¹ • b z) ((P z)⁻¹ • a z) - scaledPolarizedMomentMap t (Φ z) (Φ z) 1)) (b z)) +
        (fderiv ℝ (fun x => Real.exp (σ x) * Q x) z u₁ * ⟪imaginaryUnitAction 0 (infinitesimalRepresentation (a z) (Φ z)), Φ z⟫ +
          2 * (Real.exp (σ z) * Q z) * ⟪imaginaryUnitAction 0 (infinitesimalRepresentation (a z) (Φ z)), matterCovariantDeriv u₁ A₁ Φ z⟫) -
        (fderiv ℝ (fun x => Real.exp (σ x) * Q x) z u₂ * ⟪imaginaryUnitAction 2 (infinitesimalRepresentation (a z) (Φ z)), Φ z⟫ +
          2 * (Real.exp (σ z) * Q z) * ⟪imaginaryUnitAction 2 (infinitesimalRepresentation (a z) (Φ z)), matterCovariantDeriv u₂ A₂ Φ z⟫) := by
    rw [adjointCovariantDeriv_congr ho hz u₁ A₁ H1, adjointCovariantDeriv_congr ho hz u₂ A₂ H2,
      adjointCovariantDeriv_sub u₁ A₁ (differentiableAt_of_contDiffOn_of_isOpen (hS 0) ho hz) (differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_adjointCovariantDeriv ho u₂ hA₂ hb) ho hz),
      adjointCovariantDeriv_sub u₂ A₂ (differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_adjointCovariantDeriv ho u₁ hA₁ hb) ho hz) (differentiableAt_of_contDiffOn_of_isOpen (hS 2) ho hz),
      couplingWeightedInner_sub_right, couplingWeightedInner_sub_right, ← hc, couplingWeightedInner_sub_right,
      couplingWeightedInner_covariantDeriv_momentMap hV H ht0 u₁ A₁ (differentiableAt_of_contDiffOn_of_isOpen hg ho hz) (differentiableAt_of_contDiffOn_of_isOpen hΦ ho hz) 0 (a z),
      couplingWeightedInner_covariantDeriv_momentMap hV H ht0 u₂ A₂ (differentiableAt_of_contDiffOn_of_isOpen hg ho hz) (differentiableAt_of_contDiffOn_of_isOpen hΦ ho hz) 2 (a z)]
    ring
  have hσz := differentiableAt_of_contDiffOn_of_isOpen hσ ho hz
  have hPd := differentiableAt_of_contDiffOn_of_isOpen hP ho hz
  have hQd := differentiableAt_of_contDiffOn_of_isOpen hQ ho hz
  have hg' : ∀ u, fderiv ℝ (fun x => Real.exp (σ x) * Q x) z u * P z = Real.exp (σ z) * Q z *
      (fderiv ℝ (fun x => σ x + Real.log (P x * Q x)) z u * P z - fderiv ℝ P z u) := by
    intro u
    have hPQ : P z * Q z ≠ 0 := (mul_pos hPz hQz).ne'
    have hld : DifferentiableAt ℝ (fun x => Real.log (P x * Q x)) z :=
      (hPd.hasFDerivAt.mul hQd.hasFDerivAt).log hPQ |>.differentiableAt
    have hl : fderiv ℝ (fun x => Real.log (P x * Q x)) z u =
        (P z * fderiv ℝ Q z u + Q z * fderiv ℝ P z u) / (P z * Q z) := by
      show fderiv ℝ (fun x => Real.log ((P * Q) x)) z u = _
      rw [((hPd.hasFDerivAt.mul hQd.hasFDerivAt).log hPQ).fderiv]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul, Pi.mul_apply]
      field_simp
    rw [fderiv_mul_apply (by fun_prop) hQd, fderiv_exp_apply hσz, fderiv_add_apply hσz hld, hl]
    field_simp; ring
  have hal := pointwise_lowerBound_of_firstOrder_eq hV H ht (Φ z) ((P z)⁻¹ • a z) ((Q z)⁻¹ • b z) (matterCovariantDeriv u₁ A₁ Φ z) (matterCovariantDeriv u₂ A₂ Φ z)
    (Real.exp_pos (σ z)) hPz hQz (fderiv ℝ P z u₁) (fderiv ℝ P z u₂) _ _ _ _ (hg' u₁) (hg' u₂) H4
  rw [smul_smul, mul_inv_cancel₀ hPz.ne', one_smul, smul_smul, mul_inv_cancel₀ hQz.ne', one_smul] at hal
  have hI₁ := couplingWeightedInner_self_nonneg ht (adjointCovariantDeriv u₁ A₁ a z)
  have hI₂ := couplingWeightedInner_self_nonneg ht (adjointCovariantDeriv u₂ A₂ a z)
  have hNz : 0 ≤ Q z / P z := by positivity
  have hD : 0 ≤ Q z / P z * (fderiv ℝ P z u₁ ^ 2 + fderiv ℝ P z u₂ ^ 2) * ‖Φ z‖ ^ 2 := by positivity
  nlinarith [mul_nonneg hNz hI₁, mul_nonneg hNz hI₂]
