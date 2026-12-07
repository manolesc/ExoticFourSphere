import MonopoleEquations.BubblingCompactness.InversionExtensionRadialRescale
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InversionPullbackExtension
variable {r s : ℕ}

def inversionPullbackPotential (A : GaugePotential r s) : GaugePotential r s := pullbackPotential A quaternionNegInv (fderiv ℝ quaternionNegInv)

def puncturedInversionConfiguration (A : GaugePotential r s) : LocalConfiguration r s ZeroSpace := ⟨ball 0 1 \ {0}, Frame.flat, inversionPullbackPotential A, 0⟩

theorem contDiffOn_involutive_norm_quaternionNegInv [Fact NegInvPullbackIsConformal] :
    ContDiffOn ℝ ∞ quaternionNegInv {0}ᶜ ∧ ∀ y, quaternionNegInv (quaternionNegInv y) = y ∧ ‖quaternionNegInv y‖ = ‖y‖⁻¹ :=
  ((Fact.out : NegInvPullbackIsConformal) 0 0 (0 : GaugePotential 0 0) univ isOpen_univ contDiffOn_const).1

theorem quaternionNegInv_ne_zero [Fact NegInvPullbackIsConformal] {y : RealFourSpace} (hy : y ≠ 0) : quaternionNegInv y ≠ 0 := by
  rw [← norm_ne_zero_iff, (contDiffOn_involutive_norm_quaternionNegInv.2 y).2]
  exact inv_ne_zero (norm_ne_zero_iff.2 hy)

theorem mapsTo_quaternionNegInv_compl_zero [Fact NegInvPullbackIsConformal] : MapsTo quaternionNegInv ({0}ᶜ : Set RealFourSpace) {0}ᶜ := fun _ hy => quaternionNegInv_ne_zero hy

section
variable [Fact NegInvPullbackIsConformal] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A)
include hA

theorem contDiffOn_inversionPullbackPotential : ContDiffOn ℝ ∞ (inversionPullbackPotential A) {0}ᶜ :=
  ((Fact.out : NegInvPullbackIsConformal) r s A univ isOpen_univ hA.contDiffOn).2.1.mono fun _ hy => ⟨trivial, hy⟩

theorem pullbackPotential_inversionPullbackPotential (y : RealFourSpace) (hy : y ≠ 0) : pullbackPotential (inversionPullbackPotential A) quaternionNegInv (fderiv ℝ quaternionNegInv) y = A y :=
  ((Fact.out : NegInvPullbackIsConformal) r s A univ isOpen_univ hA.contDiffOn).2.2.2.1 y ⟨trivial, hy⟩

theorem selfDualFieldStrength_inversionPullbackPotential_eq_zero (hfP : ∀ y, selfDualFieldStrength Frame.flat A y = 0) (y : RealFourSpace) (hy : y ≠ 0) :
    selfDualFieldStrength Frame.flat (inversionPullbackPotential A) y = 0 :=
  eq_zero_of_factorNormSq fun f => by
    show factorNormSq f (selfDualFieldStrength Frame.flat (pullbackPotential A quaternionNegInv (fderiv ℝ quaternionNegInv)) y) = 0
    rw [(((Fact.out : NegInvPullbackIsConformal) r s A univ isOpen_univ hA.contDiffOn).2.2.1 y ⟨trivial, hy⟩ f).1,
      hfP, factorNormSq_zero, zero_div]

theorem flatFieldStrengthNormSq_inversionPullbackPotential (y : RealFourSpace) (hy : y ≠ 0) : flatFieldStrengthNormSq (inversionPullbackPotential A) y = flatFieldStrengthNormSq A (quaternionNegInv y) / ‖y‖ ^ 8 := by
  by_cases hF : Nonempty (GaugeFactor r s)
  · obtain ⟨f⟩ := hF
    exact (((Fact.out : NegInvPullbackIsConformal) r s A univ isOpen_univ hA.contDiffOn).2.2.1 y ⟨trivial, hy⟩ f).2.2
  · have : IsEmpty (GaugeAlgebraBasisIndex r s) := ⟨fun α => hF ⟨α.factor⟩⟩
    have hn : ∀ ξ : InfinitesimalGaugeAlgebra r s, ‖ξ‖ = 0 := fun ξ => by
      have : ξ = 0 := by ext α; exact isEmptyElim α
      rw [this, norm_zero]
    simp only [flatFieldStrengthNormSq, hn]
    simp

theorem integrableOn_flatFieldStrengthNormSq_inversionPullback (hI : Integrable (flatFieldStrengthNormSq A)) : IntegrableOn (flatFieldStrengthNormSq (inversionPullbackPotential A)) (ball 0 1 \ {0}) := by
  have hT : MeasurableSet {y : RealFourSpace | 1 < ‖y‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hpre : quaternionNegInv ⁻¹' {y : RealFourSpace | 1 < ‖y‖} = ball 0 1 \ {0} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff,
      (contDiffOn_involutive_norm_quaternionNegInv.2 y).2]
    by_cases hy : y = 0
    · simp [hy]
    · rw [one_lt_inv₀ (norm_pos_iff.2 hy)]; simp [hy]
  have h1 := (((Fact.out : NegInvPullbackIsConformal) r s A univ isOpen_univ hA.contDiffOn).2.2.2.2 (flatFieldStrengthNormSq A) _
    hT).1.1 hI.integrableOn
  rw [hpre] at h1
  exact h1.congr_fun (fun y hy => (flatFieldStrengthNormSq_inversionPullbackPotential hA y hy.2).symm)
    (measurableSet_ball.diff (measurableSet_singleton 0))

omit hA in
theorem jetsBoundedByScale_of_eqOn_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) {U : Set RealFourSpace} (hU : IsOpen U) {u : RealFourSpace → W} (hu : ∀ y ∈ U, u y = 0) {x : RealFourSpace}
    (hx : x ∈ U) (w d : ℕ) : JetsBoundedByScale e Γ u w d x 1 := fun I _ => by
  rw [iteratedCovariantDerivAlong_eq_zero_of_eqOn_zero e Γ hU hu I x hx, norm_zero, one_pow]; exact zero_le_one

omit hA in
theorem jetsBoundedByScale_zeroSpace (e : Frame) (Γ : Connection ZeroSpace) (u : RealFourSpace → ZeroSpace) (x : RealFourSpace) (w d : ℕ) :
    JetsBoundedByScale e Γ u w d x 1 := fun I _ => by
  rw [norm_zeroSpace, one_pow]; exact zero_le_one

theorem jetNormSq_puncturedInversionConfiguration (y : RealFourSpace) : (puncturedInversionConfiguration A).jetNormSq (trivialRepresentation r s) 0 y = flatFieldStrengthNormSq (inversionPullbackPotential A) y := by
  simp [LocalConfiguration.jetNormSq, iteratedCovariantDerivNormSq, norm_zeroSpace, flatFieldStrengthNormSq, LocalConfiguration.fieldStrengthComponent, puncturedInversionConfiguration, iteratedCovariantDerivAlong]

theorem puncturedInversionConfiguration_onPuncturedBall (hfP : ∀ y, selfDualFieldStrength Frame.flat A y = 0) (hI : Integrable (flatFieldStrengthNormSq A)) :
    (puncturedInversionConfiguration A).OnPuncturedBall (trivialRepresentation r s) (fun _ => 0) 1 where
  radius_pos := one_pos
  isSmooth := ⟨flat_isSmoothOn (isOpen_ball.sdiff isClosed_singleton), (contDiffOn_inversionPullbackPotential hA).mono fun _ hy => hy.2,
    contDiffOn_const⟩
  domain_eq := rfl
  frame_isSmoothOn := flat_isSmoothOn isOpen_ball
  exists_backgroundJetBoundOn := fun d => ⟨1, fun y hy => ⟨⟨zero_le_one,
    fun i j k => jetsBoundedByScale_of_eqOn_zero _ _ isOpen_univ (fun z _ => structureCoeff_flat i j k z) (mem_univ y) 1 d,
    fun a => jetsBoundedByScale_of_eqOn_zero _ _ isOpen_compl_singleton (fun z hz => by
      show ((trivialRepresentation r s).curvatureResidual (fun _ => 0) Frame.flat (inversionPullbackPotential A) 0 z) a = 0
      simp [QuaternionicRepresentation.curvatureResidual, QuaternionicRepresentation.scaledMomentMap, selfDualFieldStrength_inversionPullbackPotential_eq_zero hA hfP z hz]) hy.2 2 (d + 1),
    jetsBoundedByScale_zeroSpace _ _ _ _ 3 (d + 1)⟩, by rw [norm_zeroSpace]; exact zero_le_one⟩⟩
  integrableOn_jetNormSq := by
    rw [show (puncturedInversionConfiguration A).jetNormSq (trivialRepresentation r s) 0 = flatFieldStrengthNormSq (inversionPullbackPotential A) from funext (jetNormSq_puncturedInversionConfiguration hA)]
    exact integrableOn_flatFieldStrengthNormSq_inversionPullback hA hI

end
end InversionPullbackExtension

open InversionPullbackExtension in
theorem finiteEnergyAntiSelfDualExtends [Fact NegInvPullbackIsConformal] [Fact RemovablePointSingularity] [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] :
    FiniteEnergyAntiSelfDualExtends := by
  intro r s A hA hfP hI
  obtain ⟨g0, A0, Φ0, hg0, hA0, -, hEq, -⟩ := (Fact.out : RemovablePointSingularity) r s ZeroSpace (trivialRepresentation r s)
    (fun _ => 0) trivialRepresentation_isQuaternionicUnitary (puncturedInversionConfiguration A) 1 (puncturedInversionConfiguration_onPuncturedBall hA hfP hI)
  have hEq' : ∀ y ∈ ball (0 : RealFourSpace) (1 / 4) \ {0}, A0 y = gaugeTransform Frame.flat g0 (inversionPullbackPotential A) y := hEq
  have hg0' : IsSmoothUnitaryOn g0 (ball (0 : RealFourSpace) (1 / 4) \ {0}) := hg0
  have hA0' : ContDiffOn ℝ ∞ A0 (ball (0 : RealFourSpace) (1 / 4)) := hA0
  let g1 : RealFourSpace → GaugeAmbientAlgebra r s := fun w => g0 (radialRescale w)
  have hg1 : IsSmoothUnitaryOn g1 {0}ᶜ :=
    ⟨hg0'.contDiffOn.comp contDiff_radialRescale.contDiffOn mapsTo_radialRescale, fun w hw => hg0'.mem_unitary _ (mapsTo_radialRescale hw)⟩
  have hO : IsOpen ({0}ᶜ : Set RealFourSpace) := isOpen_compl_singleton
  have hGC := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat {0}ᶜ (inversionPullbackPotential A) g1 (flat_isSmoothOn hO)
    (contDiffOn_inversionPullbackPotential hA) hg1
  let A₁ : GaugePotential r s := fun w => if w = 0 then A0 0 else gaugeTransform Frame.flat g1 (inversionPullbackPotential A) w
  have hnear : ∀ y : RealFourSpace, y ≠ 0 → ‖y‖ < 1 / 16 → gaugeTransform Frame.flat g1 (inversionPullbackPotential A) y = A0 y := by
    intro y hy hy'
    have hev : g1 =ᶠ[𝓝 y] g0 := (radialRescale_eventuallyEq_id hy').fun_comp g0
    rw [gaugeTransform_congr_of_eventuallyEq Frame.flat (inversionPullbackPotential A) hev, hEq' y ⟨mem_ball_zero_iff.2 (by linarith), hy⟩]
  have hA₁ : ContDiff ℝ ∞ A₁ := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w = 0
    · subst hw
      have hev : A₁ =ᶠ[𝓝 0] A0 := Filter.eventually_of_mem
        (ball_mem_nhds (0 : RealFourSpace) (by norm_num : (0 : ℝ) < 1 / 16)) fun y hy => by
          by_cases hy0 : y = 0
          · simp [A₁, hy0]
          · simp only [A₁, if_neg hy0]; exact hnear y hy0 (mem_ball_zero_iff.1 hy)
      exact (hA0'.contDiffAt (ball_mem_nhds 0 (by norm_num))).congr_of_eventuallyEq hev
    · have hev : A₁ =ᶠ[𝓝 w] gaugeTransform Frame.flat g1 (inversionPullbackPotential A) :=
        Filter.eventually_of_mem (hO.mem_nhds hw) fun y hy => by
          simp only [A₁, if_neg (show y ≠ 0 from hy)]
      exact (hGC.1.contDiffAt (hO.mem_nhds hw)).congr_of_eventuallyEq hev
  have hq := contDiffOn_involutive_norm_quaternionNegInv
  have hh : IsSmoothUnitaryOn (fun y => g1 (quaternionNegInv y)) {0}ᶜ :=
    ⟨hg1.contDiffOn.comp hq.1 mapsTo_quaternionNegInv_compl_zero, fun y hy => hg1.mem_unitary _ (mapsTo_quaternionNegInv_compl_zero hy)⟩
  refine ⟨fun y => star (g1 (quaternionNegInv y)), A₁,
    ⟨(starCLM r s).contDiff.comp_contDiffOn hh.contDiffOn, fun y hy => Unitary.star_mem (hh.mem_unitary y hy)⟩,
    hA₁, fun y hy => ?_⟩
  have hPC := ((Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat Frame.flat {0}ᶜ {0}ᶜ quaternionNegInv (fderiv ℝ quaternionNegInv)
    (inversionPullbackPotential A) (flat_isSmoothOn hO) (flat_isSmoothOn hO) hq.1 mapsTo_quaternionNegInv_compl_zero (fun x _ => by
      show fderiv ℝ quaternionNegInv x ∘L ContinuousLinearMap.id ℝ RealFourSpace =
        ContinuousLinearMap.id ℝ RealFourSpace ∘L fderiv ℝ quaternionNegInv x
      rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]) (contDiffOn_inversionPullbackPotential hA)).2.2.2 g1
    hg1.contDiffOn
  have hpB : ContDiffOn ℝ ∞ (pullbackPotential (inversionPullbackPotential A) quaternionNegInv (fderiv ℝ quaternionNegInv)) {0}ᶜ :=
    hA.contDiffOn.congr fun y hy => pullbackPotential_inversionPullbackPotential hA y hy
  have hGC2 := ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat {0}ᶜ (pullbackPotential (inversionPullbackPotential A) quaternionNegInv (fderiv ℝ quaternionNegInv))
    (fun y => g1 (quaternionNegInv y)) (flat_isSmoothOn hO) hpB hh).2.2.2.2.1
  have hq1 : pullbackPotential A₁ quaternionNegInv (fderiv ℝ quaternionNegInv) y =
      gaugeTransform Frame.flat (fun y => g1 (quaternionNegInv y)) (pullbackPotential (inversionPullbackPotential A) quaternionNegInv (fderiv ℝ quaternionNegInv)) y := by
    have h1 : A₁ (quaternionNegInv y) = gaugeTransform Frame.flat g1 (inversionPullbackPotential A) (quaternionNegInv y) := by
      simp only [A₁, if_neg (quaternionNegInv_ne_zero hy)]
    have h2 : pullbackPotential A₁ quaternionNegInv (fderiv ℝ quaternionNegInv) y =
        pullbackPotential (gaugeTransform Frame.flat g1 (inversionPullbackPotential A)) quaternionNegInv (fderiv ℝ quaternionNegInv) y := by
      simp only [pullbackPotential, h1]
    rw [h2]
    exact hPC hy
  rw [gaugeTransform_congr_of_apply_eq _ _ hq1, hGC2 hy, pullbackPotential_inversionPullbackPotential hA y hy]

instance instFactExtendsAcrossInfinity
    [Fact NegInvPullbackIsConformal] [Fact RemovablePointSingularity] [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] : Fact FiniteEnergyAntiSelfDualExtends :=
  ⟨finiteEnergyAntiSelfDualExtends⟩

end MonopoleEquations
