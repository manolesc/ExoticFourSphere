import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraGaugeHomomorphism
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.FibreAlgebraExponential
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

theorem apply_one_eq_exp_apply_zero_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (c : ℝ → E) (hc : ∀ t, HasDerivAt c (A (c t)) t) :
    c 1 = NormedSpace.exp A (c 0) := by
  let H : ℝ → E := fun t ↦ NormedSpace.exp (t • -A) (c t)
  have hH : ∀ t, HasDerivAt H 0 t := by
    intro t
    have h1 := (hasDerivAt_exp_smul_const' (-A) t).clm_apply (hc t)
    refine h1.congr_deriv ?_
    have hcomm : Commute A (NormedSpace.exp (t • -A)) :=
      ((Commute.refl A).neg_right.smul_right t).exp_right
    have e : NormedSpace.exp (t • -A) (A (c t)) = (A * NormedSpace.exp (t • -A)) (c t) := by
      rw [hcomm.eq]; rfl
    rw [e, neg_mul, ContinuousLinearMap.neg_apply, neg_add_cancel]
  have hc1 := is_const_of_deriv_eq_zero (fun t ↦ (hH t).differentiableAt) (fun t ↦ (hH t).deriv) 1 0
  simp only [H, one_smul, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_apply] at hc1
  have e1 : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) ((Commute.refl A).neg_right)
      ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _),
      add_neg_cancel, NormedSpace.exp_zero]
  calc c 1 = (NormedSpace.exp A * NormedSpace.exp (-A)) (c 1) := by rw [e1]; rfl
    _ = NormedSpace.exp A (c 0) := by
      show NormedSpace.exp A (NormedSpace.exp (-A) (c 1)) = _
      rw [hc1]

section
variable [Fact FibreAlgebraOperationsContinuousLinear] (hP : P.IsQuaternionicUnitary)
include hP

theorem fderiv_gaugeToFibreAlgebra_toGaugeAlgebra_mul (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    fderiv ℝ P.gaugeToFibreAlgebra g (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * g) = (P.infinitesimalToFibreAlgebra ξ).mul (P.gaugeToFibreAlgebra g) := by
  obtain ⟨M, hM⟩ := (exists_continuousLinear_and_contDiff_gaugeToFibreAlgebra hP).2.1
  have hAd : HasFDerivAt (InfinitesimalGaugeAlgebra.adjointAction : GaugeAmbientAlgebra r s → InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (fderiv ℝ InfinitesimalGaugeAlgebra.adjointAction g) g :=
    ((InfinitesimalGaugeAlgebra.contDiff_adjointAction.differentiable (by simp)) g).hasFDerivAt
  have hact := QuaternionicActionDerivative.hasFDerivAt_groupAction hP g
  have hF := (hasFDerivAt_id g).prodMk (hAd.prodMk (hact.prodMk hact))
  have ht : P.gaugeToFibreAlgebra = fun g ↦ M (g, InfinitesimalGaugeAlgebra.adjointAction g, P.groupAction g, P.groupAction g) := funext fun g ↦ by rw [hM]; rfl
  have hT : HasFDerivAt (fun g ↦ M (g, InfinitesimalGaugeAlgebra.adjointAction g, P.groupAction g, P.groupAction g)) _ g := M.hasFDerivAt.comp g hF
  rw [ht, hT.fderiv]
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_id', id_eq, hM]
  rw [InfinitesimalGaugeAlgebra.fderiv_adjointAction_toGaugeAlgebra_mul, hP.fderiv_groupAction_left_mul, infinitesimalToFibreAlgebra_eq_mk, mk_mul_mk hP]

theorem exp_infinitesimalToFibreAlgebra_apply_one (L : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V) (hL : ∀ w w', L w w' = w.mul w')
    (ξ : InfinitesimalGaugeAlgebra r s) :
    NormedSpace.exp (L (P.infinitesimalToFibreAlgebra ξ)) (FibreAlgebra.mk 1 1 1 1) = P.gaugeToFibreAlgebra (NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) := by
  have htup := (exists_continuousLinear_and_contDiff_gaugeToFibreAlgebra hP).2.2.2
  let c : ℝ → FibreAlgebra r s V := fun t ↦ P.gaugeToFibreAlgebra (NormedSpace.exp (t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))
  have hc : ∀ t, HasDerivAt c (L (P.infinitesimalToFibreAlgebra ξ) (c t)) t := by
    intro t
    have h1 := ((htup.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) t)
    refine h1.congr_deriv ?_
    rw [fderiv_gaugeToFibreAlgebra_toGaugeAlgebra_mul hP, hL]
  have := apply_one_eq_exp_apply_zero_of_hasDerivAt _ c hc
  simp only [c, one_smul, zero_smul, NormedSpace.exp_zero, gaugeToFibreAlgebra_one hP] at this
  exact this.symm

theorem gaugePart_exp_apply_one (L : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V) (hL : ∀ w w', L w w' = w.mul w')
    (η : FibreAlgebra r s V) : (NormedSpace.exp (L η) (FibreAlgebra.mk 1 1 1 1)).gaugePart = NormedSpace.exp η.gaugePart := by
  obtain ⟨π, hπ⟩ := (exists_continuousLinear_and_contDiff_gaugeToFibreAlgebra hP).1
  let B : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s) η.gaugePart
  let c : ℝ → GaugeAmbientAlgebra r s := fun t ↦ π (NormedSpace.exp (t • L η) (FibreAlgebra.mk 1 1 1 1))
  have hc : ∀ t, HasDerivAt c (B (c t)) t := by
    intro t
    have h1 := π.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_exp_smul_const' (L η) t).clm_apply (hasDerivAt_const t (FibreAlgebra.mk 1 1 1 1 : FibreAlgebra r s V)))
    refine h1.congr_deriv ?_
    simp only [c, B, map_zero, add_zero, hπ]
    show (L η (NormedSpace.exp (t • L η) (FibreAlgebra.mk 1 1 1 1))).gaugePart = _
    rw [hL, gaugePart_mul hP]
    rfl
  let d : ℝ → GaugeAmbientAlgebra r s := fun t ↦ NormedSpace.exp (t • η.gaugePart)
  have hd : ∀ t, HasDerivAt d (B (d t)) t := fun t ↦ hasDerivAt_exp_smul_const' η.gaugePart t
  have e1 := apply_one_eq_exp_apply_zero_of_hasDerivAt B c hc
  have e2 := apply_one_eq_exp_apply_zero_of_hasDerivAt B d hd
  simp only [c, d, one_smul, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_apply, hπ,
    gaugePart_mk hP] at e1 e2
  rw [e1, e2]

end
end MonopoleEquations.FibreAlgebraExponential
