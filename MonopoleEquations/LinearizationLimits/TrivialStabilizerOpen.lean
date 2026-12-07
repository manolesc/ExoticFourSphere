import MonopoleEquations.LinearizationLimits.StabilizerLimit
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartwiseGaugeLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem ofAmbientAlgebra_toAmbientAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ξ := by
  ext (⟨a, k⟩ | b)
  · fin_cases k <;> simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra, imCoords, imaginaryQuaternion]
  · simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra]

theorem star_mul_comm_of_forall_mul_comm {z : GaugeAmbientAlgebra r s} (hzc : ∀ k, z * k = k * z) (k : GaugeAmbientAlgebra r s) : star z * k = k * star z := by
  have := congrArg star (hzc (star k))
  simpa [star_mul, star_star] using this.symm

theorem unitary_central_groupAction_eq_one_of_ker {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {z : GaugeAmbientAlgebra r s} (hz : P.IsIneffectiveCentral (1, 1, z)) :
    z ∈ unitary (GaugeAmbientAlgebra r s) ∧ (∀ k, z * k = k * z) ∧ P.groupAction z = 1 := by
  obtain ⟨hu, hc, -, hp, -⟩ := hz
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [Unitary.mem_iff] at hu ⊢
    exact ⟨congrArg (fun p : SpinGaugeMonoid r s => p.2.2) hu.1, congrArg (fun p : SpinGaugeMonoid r s => p.2.2) hu.2⟩
  · have := congrArg (fun p : SpinGaugeMonoid r s => p.2.2) (hc (1, 1, k))
    simpa using this
  · simpa [QuaternionicRepresentation.positiveAction, hP.quaternionMul_one] using hp

theorem adjointAction_star_eq_self_of_central {z : GaugeAmbientAlgebra r s} (hzu : z ∈ unitary (GaugeAmbientAlgebra r s)) (hzc : ∀ k, z * k = k * z) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.adjointAction (star z) ξ = ξ := by
  simp only [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.mulLeftRight_apply, star_star]
  rw [star_mul_comm_of_forall_mul_comm hzc, mul_assoc, Unitary.star_mul_self_of_mem hzu, mul_one, ofAmbientAlgebra_toAmbientAlgebra]

theorem gaugeTransform_star_central_eq {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
    {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) {z : GaugeAmbientAlgebra r s} (hzu : z ∈ unitary (GaugeAmbientAlgebra r s))
    (hzc : ∀ k, z * k = k * z) (hza : P.groupAction z = 1) (c : Configuration 𝒜 r s V) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    (M.applyGauge (fun _ _ => star z) c).potential a x = c.potential a x ∧ (M.applyGauge (fun _ _ => star z) c).matterField a x = c.matterField a x := by
  refine ⟨?_, ?_⟩
  · simp only [CompatibleMetric.applyGauge, gaugeTransform, Frame.directionalDeriv, fderiv_const_apply, ContinuousLinearMap.zero_apply, zero_mul,
      map_zero, sub_zero, adjointAction_star_eq_self_of_central hzu hzc]
  · have : P.groupAction (star z) = 1 := by
      have h1 := hP.groupAction_mul (star z) z
      rw [Unitary.star_mul_self_of_mem hzu, hP.groupAction_one, hza, mul_one] at h1
      exact h1.symm
    simp [CompatibleMetric.applyGauge, this]

end ChartwiseGaugeLimit

open ChartwiseGaugeLimit in
theorem stabilizerActsTriviallyIsOpen_holds [Fact GaugeLimitsDifferByTransform] [Fact SmoothExtensionAcrossShadowRays] [Fact CurvatureGaugeCovariant] [Fact StabilizerNearOneEqExp]
    [Fact InfinitesimalFreenessIsOpen] [Fact HasGaugeActionLaws] [Fact FactorwiseNormalizeIsSmoothRetraction] : StabilizerActsTriviallyIsOpen := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev hconn b hb hfree
  have h1 := (Fact.out : InfinitesimalFreenessIsOpen) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev b hb hfree.1
  suffices h2 : ∀ᶠ n in (l : Filter ι), ∀ h, (Bn n).1.IsGaugeTransformation h →
      𝒜.EqOnTargets (cn n).potential (((Bn n).metric M (tn n)).applyGauge h (cn n)).potential →
      𝒜.EqOnTargets (cn n).matterField (((Bn n).metric M (tn n)).applyGauge h (cn n)).matterField → ∀ a, ∀ x ∈ 𝒜.chartTarget a, P.IsIneffectiveCentral (1, 1, h a x) by
    filter_upwards [h1, h2] with n hn1 hn2
    exact ⟨hn1, hn2⟩
  by_contra hc
  have hbad := Ultrafilter.eventually_not.2 hc
  classical
  let Q : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s) → Prop := fun n h => (Bn n).1.IsGaugeTransformation h ∧
    𝒜.EqOnTargets (cn n).potential (((Bn n).metric M (tn n)).applyGauge h (cn n)).potential ∧
    𝒜.EqOnTargets (cn n).matterField (((Bn n).metric M (tn n)).applyGauge h (cn n)).matterField ∧ ∃ a, ∃ x ∈ 𝒜.chartTarget a, ¬ P.IsIneffectiveCentral (1, 1, h a x)
  have hex : ∀ᶠ n in (l : Filter ι), ∃ h, Q n h := by
    filter_upwards [hbad] with n hn
    push_neg at hn
    obtain ⟨h, hg, hA, hΦ, a, x, hx, hk⟩ := hn
    exact ⟨h, hg, hA, hΦ, a, x, hx, hk⟩
  let hh : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s) := fun n => if H : ∃ h, Q n h then H.choose else fun _ _ => 1
  have hQ : ∀ᶠ n in (l : Filter ι), Q n (hh n) := by
    filter_upwards [hex] with n hn
    simp only [hh, dif_pos hn]
    exact hn.choose_spec
  obtain ⟨h', hg', hA', hΦ', hlim⟩ := stabilizer_limit_property r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR
    hev hh (by filter_upwards [hQ] with n hn; exact ⟨hn.1, hn.2.1, hn.2.2.1⟩)
  have hker := hfree.2 h' hg' hA' hΦ'
  have := hconn
  obtain ⟨a₀, x₀, hx₀⟩ := exists_mem_chartTargetOver_compl 𝒜 S.finite_toSet
  have hx₀U : x₀ ∈ 𝒜.chartTarget a₀ := chartTargetOver_subset 𝒜 _ a₀ hx₀
  obtain ⟨hzu, hzc, hza⟩ := unitary_central_groupAction_eq_one_of_ker hP (hker a₀ x₀ hx₀U)
  have hzc' := star_mul_comm_of_forall_mul_comm hzc
  obtain ⟨ε, hε, hstabExp⟩ := (Fact.out : StabilizerNearOneEqExp) r s V P 0 hP
  have NF := (Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s
  have GAall : HasGaugeActionLaws := @Fact.out HasGaugeActionLaws _
  have hsmall : ∀ᶠ n in (l : Filter ι), ‖hh n a₀ x₀ * star (h' a₀ x₀) - 1‖ < ε := by
    have T1 := (hlim a₀ x₀ hx₀).mul_const (star (h' a₀ x₀))
    rw [Unitary.mul_star_self_of_mem hzu] at T1
    have T2 := (tendsto_iff_norm_sub_tendsto_zero.1 T1).eventually_lt_const hε
    filter_upwards [T2, eventually_mem_unitary hR hx₀] with n hn hu
    set G := g n a₀ x₀
    set H := hh n a₀ x₀
    set z := h' a₀ x₀
    have hsu : star G ∈ unitary (GaugeAmbientAlgebra r s) := Unitary.star_mem hu
    have e : G * (H * star z - 1) * star G = G * H * star G * star z - 1 := by
      rw [mul_sub, sub_mul, mul_one, Unitary.mul_star_self_of_mem hu, mul_assoc G H, mul_assoc G (H * star G),
        mul_assoc H, ← hzc' (star G), ← mul_assoc H]
      simp only [mul_assoc]
    rw [← e, (NF.2.1 _ hsu).2.2 _ |>.2, (NF.2.1 _ hu).2.2 _ |>.1] at hn
    exact hn
  have hfalse : ∀ᶠ n in (l : Filter ι), False := by
    filter_upwards [hQ, hsmall, h1, hev] with n hQn hsn h1n hevn
    set z := h' a₀ x₀
    set Mn := (Bn n).metric M (tn n)
    have GA := GAall Mn 0 hP
    have hgz : (Bn n).1.IsGaugeTransformation (fun _ _ => star z) :=
      ⟨fun _ => contDiffOn_const, fun _ _ _ => Unitary.star_mem hzu, fun _ _ _ _ => hzc' _⟩
    have hq : (Bn n).1.IsGaugeTransformation (fun a x => hh n a x * star z) := GA.isGaugeTransformation_mul hQn.1 hgz
    have gm := GA.gaugeTransform_mul hQn.1 hgz (cn n)
    have hqA : 𝒜.EqOnTargets (cn n).potential (Mn.applyGauge (fun a x => hh n a x * star z) (cn n)).potential := by
      intro a x hx
      rw [gm.1 a hx]
      show (cn n).potential a x = gaugeTransform (Mn.frame a) (hh n a) ((Mn.applyGauge (fun _ _ => star z) (cn n)).potential a) x
      rw [gaugeTransform_apply_congr _ _ (gaugeTransform_star_central_eq Mn hP hzu hzc hza (cn n) a x).1]
      exact hQn.2.1 a hx
    have hqΦ : 𝒜.EqOnTargets (cn n).matterField (Mn.applyGauge (fun a x => hh n a x * star z) (cn n)).matterField := by
      intro a x hx
      rw [gm.2 a hx]
      show (cn n).matterField a x = P.groupAction (hh n a x) ((Mn.applyGauge (fun _ _ => star z) (cn n)).matterField a x)
      rw [(gaugeTransform_star_central_eq Mn hP hzu hzc hza (cn n) a x).2]
      exact hQn.2.2.1 a hx
    obtain ⟨ξ, hξ, hξ'⟩ := hstabExp X 𝒜 (Bn n).1 Mn (cn n) _ hevn.2 hq hqA hqΦ ⟨a₀, x₀, hx₀U, hsn⟩
    have hξ0 := h1n ξ hξ fun a x hx => (hξ' a x hx).1
    obtain ⟨a, x, hx, hnk⟩ := hQn.2.2.2
    have e1 : hh n a x * star z = 1 := by
      rw [(hξ' a x hx).2, hξ0]
      simp
    have e2 : hh n a x = z := by
      calc hh n a x = hh n a x * star z * z := by
            rw [mul_assoc, Unitary.star_mul_self_of_mem hzu, mul_one]
        _ = z := by rw [e1, one_mul]
    exact hnk (e2 ▸ hker a₀ x₀ hx₀U)
  obtain ⟨_, hn⟩ := hfalse.exists
  exact hn

instance instFactFreeLocusIsOpen
    [Fact GaugeLimitsDifferByTransform] [Fact SmoothExtensionAcrossShadowRays] [Fact CurvatureGaugeCovariant] [Fact StabilizerNearOneEqExp] [Fact InfinitesimalFreenessIsOpen]
    [Fact HasGaugeActionLaws] [Fact FactorwiseNormalizeIsSmoothRetraction] : Fact StabilizerActsTriviallyIsOpen := ⟨stabilizerActsTriviallyIsOpen_holds⟩

end MonopoleEquations
