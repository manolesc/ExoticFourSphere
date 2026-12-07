import MonopoleEquations.NeckSplicingLimits.AffinePullbackGaugeTransform
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AffineRescaleConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def quaternionStarCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => by ext <;> simp }

theorem smul_groupAction_mul_quaternionMul_eq {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (k : SpinGaugeMonoid r s) (p k₀ : ℍ) (c : ℝ) (v : V)
    (hp : ‖p‖ = 1) (hk : star k.2.1 * k.2.1 = 1) :
    c • P.groupAction (g * k.2.2) (P.quaternionMul (p * k₀) v) =
      P.quaternionMul (p * k₀ * star k.2.1 * star p) (c • P.groupAction g (P.quaternionMul p (P.negativeAction k v))) := by
  have hp' : star p * p = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp]; simp
  have c1 : ∀ g a w, P.groupAction g (P.quaternionMul a w) = P.quaternionMul a (P.groupAction g w) := fun g a w =>
    congrArg (fun T => T w) (hP.groupAction_commute_quaternionMul g a)
  have c2 : ∀ a b w, P.quaternionMul a (P.quaternionMul b w) = P.quaternionMul (a * b) w := fun a b w => by rw [hP.quaternionMul_mul]; rfl
  have c3 : p * k₀ * star k.2.1 * star p * (p * k.2.1) = p * k₀ := by
    rw [mul_assoc _ (star p), ← mul_assoc (star p), hp', one_mul, mul_assoc, hk, mul_one]
  simp only [QuaternionicRepresentation.negativeAction, hP.groupAction_mul, mul_apply_eq_comp, map_smul, c1, c2, c3]

theorem affineRescale_inverse_inv_smul_sub {L : RealFourSpace →L[ℝ] RealFourSpace} (hL : L.IsInvertible) {lam : ℝ} (h : 0 < lam) (z w : RealFourSpace) :
    affineRescale z lam L (L.inverse (lam⁻¹ • (w - z))) = w := by
  simp [affineRescale, hL.self_apply_inverse, smul_smul, h.ne']

end AffineRescaleConvergence
open AffineRescaleConvergence

set_option maxHeartbeats 400000 in
theorem rescaledConvergenceChartInvariant_holds [Fact CoordinatePotentialComparison] [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties] [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant]
    [Fact FieldEquationTransitionCovariance] [Fact LeftRightMulIsDoubleCover] : RescaledConvergenceChartInvariant := by
  intro r s V _ _ _ P t hP ι l O O₂ ψ χ κ e e₂ e' e₂' A A₂ z lam pq x₀ hx₀ he' he₂' hce hce₂ hχ hm hχψ hψχ
    hT hS z₂ pq₂ τ
  have hO := he'.isOpen
  have hO₂ := he₂'.isOpen
  obtain ⟨n₀, hT₀, -⟩ := hT.exists
  have hψ := hT₀.isLocalIsometry.contDiffOn
  have hmψ := hT₀.isLocalIsometry.mapsTo
  have hx₂ : ψ x₀ ∈ O₂ := hmψ hx₀
  obtain ⟨k1, k2, -⟩ := components_of_mem_unitary (hT₀.mem_unitary x₀ hx₀)
  have hS₂ : IsBlowUpSequenceAt (l : Filter ι) z₂ lam pq₂ (ψ x₀) :=
    ⟨hS.scale_pos, hS.tendsto_scale_zero, (differentiableAt_of_contDiffOn_of_isOpen hψ hO hx₀).continuousAt.tendsto.comp hS.tendsto_center,
      by simp [pq₂, hS.norm_rotation_eq_one.1, k1], by simp [pq₂, hS.norm_rotation_eq_one.2, k2]⟩
  have hA : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (A n) O := hT.mono fun n h => contDiffOn_of_eq_transitionPotential h.1 h.2.1 h.2.2
  obtain ⟨s1, -, -, -, hcmp₁⟩ := (Fact.out : CoordinatePotentialComparison).2 r s V P t hP ι l O e e' A z lam pq x₀ he' hx₀ hce hA hS
  obtain ⟨s2, -, -, -, hcmp₂⟩ := (Fact.out : CoordinatePotentialComparison).2 r s V P t hP ι l O₂ e₂ e₂' A₂ z₂ lam pq₂ (ψ x₀) he₂' hx₂
    hce₂ (hT.mono fun n h => h.2.1) hS₂
  have i1 := tendsto_inverse_and_eventually_isInvertible s1.tendsto_linearPart s1.isInvertible_limitLinearPart
  have i2 := tendsto_inverse_and_eventually_isInvertible s2.tendsto_linearPart s2.isInvertible_limitLinearPart
  have hz : ∀ᶠ n in (l : Filter ι), z n ∈ O := hS.tendsto_center.eventually (hO.mem_nhds hx₀)
  have d1 : fderiv ℝ ψ x₀ ∘L fderiv ℝ χ (ψ x₀) = ContinuousLinearMap.id ℝ RealFourSpace := by
    have := fderiv_comp_eq_id_of_leftInvOn hO hO₂ hψ hχ hm hψχ hx₂
    rwa [hχψ x₀ hx₀] at this
  have d2 : fderiv ℝ χ (ψ x₀) ∘L fderiv ℝ ψ x₀ = ContinuousLinearMap.id ℝ RealFourSpace :=
    fderiv_comp_eq_id_of_leftInvOn hO₂ hO hχ hψ hmψ hχψ hx₀
  have lim : ∀ v, fderiv ℝ ψ x₀ (e' x₀ v) = e₂' (ψ x₀) (SpinGaugeMonoid.frameChange κ x₀ v) := fun v => by
    have t1 := tendsto_apply_of_tendstoSmoothLocally hce hx₀ tendsto_const_nhds
    have t2 := tendsto_apply_of_tendstoSmoothLocally hce₂ hx₂ tendsto_const_nhds
    have a1 : Tendsto (fun n => fderiv ℝ ψ x₀ (e n x₀ v)) l (𝓝 (fderiv ℝ ψ x₀ (e' x₀ v))) :=
      ((fderiv ℝ ψ x₀).continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ RealFourSpace v).continuous.tendsto _).comp t1)
    have a2 : Tendsto (fun n => e₂ n (ψ x₀) (SpinGaugeMonoid.frameChange κ x₀ v)) l (𝓝 (e₂' (ψ x₀) (SpinGaugeMonoid.frameChange κ x₀ v))) :=
      ((ContinuousLinearMap.apply ℝ RealFourSpace (SpinGaugeMonoid.frameChange κ x₀ v)).continuous.tendsto _).comp t2
    exact tendsto_nhds_unique_of_eventuallyEq a1 a2
      (hT.mono fun n h => congrArg (fun T => T v) (h.1.isLocalIsometry.fderiv_comp_frame_eq x₀ hx₀))
  have lim1 : ∀ v, fderiv ℝ ψ x₀ (frameLeftRightMulConj e' x₀ pq v) = frameLeftRightMulConj e₂' (ψ x₀) pq₂ v := fun v => by
    simp only [frameLeftRightMulConj, pq₂, ContinuousLinearMap.comp_apply, lim, star_mul, (Fact.out : LeftRightMulIsDoubleCover).1,
      mul_apply_eq_comp, SpinGaugeMonoid.frameChange]
  have lim2 : ∀ v, fderiv ℝ χ (ψ x₀) (frameLeftRightMulConj e₂' (ψ x₀) pq₂ v) = frameLeftRightMulConj e' x₀ pq v := fun v => by
    rw [← lim1]; exact congrArg (fun T => T (frameLeftRightMulConj e' x₀ pq v)) d2
  have hτ₀ := tendstoSmoothLocally_congr_limit (g' := id) (tendstoSmoothLocally_rescaled_comp_affineRescale s2 i1.1 hO₂ hx₂ hχ (w := z) (hz.mono fun n h => hχψ _ h))
    fun y _ => by simp only [ContinuousLinearMap.comp_apply, lim2, s1.isInvertible_limitLinearPart.inverse_apply_self, id]
  have hτ : TendstoSmoothLocally (l : Filter ι) univ τ id := hτ₀
  have hτ' := tendstoSmoothLocally_congr_limit (g' := id) (tendstoSmoothLocally_rescaled_comp_affineRescale s1 i2.1 hO hx₀ hψ (w := z₂) (Eventually.of_forall fun _ => rfl))
    fun y _ => by simp only [ContinuousLinearMap.comp_apply, lim1, s2.isInvertible_limitLinearPart.inverse_apply_self, id]
  have hrm : ∀ᶠ n in (l : Filter ι), ∀ y, affineRescale (z n) (lam n) (frameLeftRightMulConj (e n) (z n) pq) (τ n y) =
      χ (affineRescale (z₂ n) (lam n) (frameLeftRightMulConj (e₂ n) (z₂ n) pq₂) y) :=
    i1.2.mono fun n h y => affineRescale_inverse_inv_smul_sub h (hS.scale_pos n) _ _
  refine ⟨hS₂, hτ, .of_inverse d2 d1, ?_, fun y y₀ hy => ⟨_, tendsto_apply_of_tendstoSmoothLocally hτ' (mem_univ y₀) hy, ?_⟩,
    fun g K A' hV => ?_⟩
  · filter_upwards [hrm, hT] with n h1 h2
    refine ⟨h1, coordinatePotential_eqOn_gaugeTransform_pullback h2.1 h2.2.1 h2.2.2 hχ hm hψχ, fun x hx => ?_⟩
    rw [((Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition h2.1 h2.2.1 h2.2.2 _ (hm hx)).2.2.2.2.2.2, hψχ x hx]
  · exact i2.2.mono fun n h => (affineRescale_inverse_inv_smul_sub h (hS.scale_pos n) _ _).symm
  intro g₂
  have hK : IsOpen Kᶜ := hV.tendstoSmoothLocally_gaugeTransform.isOpen
  have hτK := tendstoSmoothLocally_mono hτ (subset_univ _) hK
  have ha := tendstoSmoothLocally_affineRescale s2
  have loc : ∀ y ∈ Kᶜ, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), IsSmoothUnitaryOn (g₂ n) (ball y ρ) ∧
      EqOn (gaugeTransform Frame.flat (g₂ n) (affinePullback (coordinatePotential (e₂ n) (A₂ n)) (z₂ n) (lam n) (frameLeftRightMulConj (e₂ n) (z₂ n) pq₂)))
        (pullbackPotential (gaugeTransform Frame.flat (g n) (affinePullback (coordinatePotential (e n) (A n)) (z n) (lam n) (frameLeftRightMulConj (e n) (z n) pq)))
          (τ n) (fderiv ℝ (τ n))) (ball y ρ) := fun y hy => by
    obtain ⟨ρ, hρ, h1⟩ := hV.eventuallyUnitaryLocally_gauge y hy
    obtain ⟨ρ₁, hρ₁, h2⟩ := exists_ball_eventually_contDiffOn_mapsTo hτ (mem_univ y) (ball_mem_nhds y hρ)
    obtain ⟨ρ₂, hρ₂, h3⟩ := exists_ball_eventually_contDiffOn_mapsTo ha (mem_univ y) (hO₂.mem_nhds hx₂)
    refine ⟨min ρ₁ ρ₂, by positivity, ?_⟩
    have b1 := ball_subset_ball (x := y) (min_le_left ρ₁ ρ₂)
    have b2 := ball_subset_ball (x := y) (min_le_right ρ₁ ρ₂)
    filter_upwards [h1, h2, h3, hrm, hT] with n h1 h2 h3 h4 h5
    have hk := isSmoothUnitaryOn_and_affinePullback_eqOn_pullback hO₂ isOpen_ball isOpen_ball hχ (contDiffOn_coordinatePotential h5.1.isLocalIsometry.target_smoothOn h5.2.1)
      (isSmoothUnitaryOn_comp (isSmoothUnitaryOn_gaugePart h5.1) hχ hm) (fun x hx => pullbackPotential_coordinatePotential_apply h5.1 h5.2.2 hχ hm hψχ hx) (h2.1.mono b1)
      (h2.2.mono_left b1) h1 (h3.2.mono_left b2) h4
    have hg : g₂ n = fun y => g n (τ n y) *
      SpinGaugeMonoid.gaugePart κ (χ (affineRescale (z₂ n) (lam n) (frameLeftRightMulConj (e₂ n) (z₂ n) pq₂) y)) := rfl
    rw [hg]
    exact hk
  refine ⟨(hcmp₂ g₂ K A').2 ⟨fun y hy => ?_, ?_⟩, fun u u₂ u' hu hc => ?_⟩
  · obtain ⟨ρ, hρ, h⟩ := loc y hy
    exact ⟨ρ, hρ, h.mono fun n h => h.1⟩
  · have h1 := tendstoSmoothLocally_bilinear (cotangentTensorMapCLM (InfinitesimalGaugeAlgebra r s)) (tendstoSmoothLocally_fderiv hτK) (tendstoSmoothLocally_comp hτK ((hcmp₁ g K A').1 hV).2 (mapsTo_id _))
    refine tendstoSmoothLocally_congr h1 (fun y _ => ?_) fun y hy => ?_
    · simp only [fderiv_id, id]
      exact (cotangentTensorMap_id_id _).symm
    · obtain ⟨ρ, hρ, h⟩ := loc y hy
      exact ⟨ρ, hρ, h.mono fun n h => h.2⟩
  · have hf : ContDiffOn ℝ ∞
        (fun x => P.quaternionMul (pq.2 * (κ x₀).2.1 * star (κ (χ x)).2.1 * star pq.2)) O₂ :=
      P.quaternionMul.contDiff.comp_contDiffOn ((contDiffOn_const.mul
        (quaternionStarCLM.contDiff.comp_contDiffOn (hT₀.contDiffOn.comp hχ hm).snd.fst)).mul contDiffOn_const)
    have h0 := tendstoSmoothLocally_comp (tendstoSmoothLocally_mono ha (subset_univ _) hK) (tendstoSmoothLocally_const_of_contDiffOn (l := l) hO₂ hf) fun _ _ => hx₂
    have h1 := tendstoSmoothLocally_bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) h0 (tendstoSmoothLocally_comp hτK hc (mapsTo_id _))
    refine tendstoSmoothLocally_congr h1 (fun y _ => ?_) fun y hy => ?_
    · have u1 : ∀ p : ℍ, ‖p‖ = 1 → p * star p = 1 := fun p hp => by
        rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp]; simp
      simp only [hχψ x₀ hx₀, mul_assoc pq.2, u1 _ k2, mul_one, u1 _ hS.norm_rotation_eq_one.2, hP.quaternionMul_one]
      rfl
    · obtain ⟨ρ₂, hρ₂, h3⟩ := exists_ball_eventually_contDiffOn_mapsTo ha (mem_univ y) (hO₂.mem_nhds hx₂)
      refine ⟨ρ₂, hρ₂, ?_⟩
      filter_upwards [h3, hrm, hu] with n h3 h4 h5 w hw
      have hw2 := h3.2 hw
      have e1 : u n (rescalingMap (e n) (z n) (lam n) pq (τ n w)) =
          P.negativeAction (κ (χ (affineRescale (z₂ n) (lam n) (frameLeftRightMulConj (e₂ n) (z₂ n) pq₂) w)))
            (u₂ n (affineRescale (z₂ n) (lam n) (frameLeftRightMulConj (e₂ n) (z₂ n) pq₂) w)) := by
        refine (congrArg (u n) (h4 w)).trans ?_
        rw [h5 _ (hm hw2), hψχ _ hw2]
      simp only [ContinuousLinearMap.id_apply, e1]
      exact smul_groupAction_mul_quaternionMul_eq hP _ _ _ _ _ _ hS.norm_rotation_eq_one.2 (components_of_mem_unitary (hT₀.mem_unitary _ (hm hw2))).2.2.2

instance instFactRescaledConvergenceChartInvariant
    [Fact CoordinatePotentialComparison] [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties] [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant]
    [Fact FieldEquationTransitionCovariance] [Fact LeftRightMulIsDoubleCover] : Fact RescaledConvergenceChartInvariant := ⟨rescaledConvergenceChartInvariant_holds⟩

end MonopoleEquations
