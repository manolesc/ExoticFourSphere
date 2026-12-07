import MonopoleEquations.ControlledCharts.HolomorphicVolumePreservingMaps
open scoped ContDiff Topology
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NegInversionSymmetryInvariance
open MonopoleEquations.BubbleGluing

lemma isOpen_genericLocus : IsOpen genericLocus := by
  have e : genericLocus = {u : ComplexTwoSpace | u.1 ≠ 0} ∩ {u : ComplexTwoSpace | u.2 ≠ 1} ∩ {u : ComplexTwoSpace | u.1 * u.2 ≠ 1} ∩
      {u : ComplexTwoSpace | (1 + u.1) * u.2 ≠ 1} := by
    ext u; simp [genericLocus, and_assoc]
  rw [e]
  refine (((isOpen_ne_fun ?_ ?_).inter (isOpen_ne_fun ?_ ?_)).inter (isOpen_ne_fun ?_ ?_)).inter
    (isOpen_ne_fun ?_ ?_) <;> fun_prop

lemma contDiff_logTwoFormCoefficients (i : Fin 5) : ContDiff ℝ ∞ (fun u : ComplexTwoSpace => logTwoFormCoefficients u i) := by
  revert i
  refine forall_fin_five_of ?_ ?_ ?_ ?_ ?_ <;> simp [logTwoFormCoefficients] <;> fun_prop

lemma contDiff_potentialDenominator : ContDiff ℝ ∞ potentialDenominator := by
  unfold potentialDenominator; fun_prop

lemma contDiffAt_logSumSqTwoForms {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : ContDiffAt ℝ ∞ logSumSqTwoForms u := by
  have h : ContDiff ℝ ∞ (fun u : ComplexTwoSpace => ∑ i, ‖logTwoFormCoefficients u i‖ ^ 2) :=
    ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_logTwoFormCoefficients i)
  exact h.contDiffAt.log (sum_norm_sq_logTwoFormCoefficients_pos hu.1).ne'

lemma contDiffAt_logVolumeDensity {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : ContDiffAt ℝ ∞ logVolumeDensity u := by
  have h1 := contDiffAt_logSumSqTwoForms hu
  have h2 : ContDiffAt ℝ ∞ (fun y => logNorm (potentialDenominator y)) u :=
    (contDiff_potentialDenominator.contDiffAt.norm ℝ (potentialDenominator_ne_zero hu)).log (norm_ne_zero_iff.mpr (potentialDenominator_ne_zero hu))
  exact h1.sub (contDiffAt_const.mul h2)

lemma eventually_mem_genericLocus {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : ∀ᶠ y in 𝓝 u, y ∈ genericLocus := isOpen_genericLocus.mem_nhds hu

lemma isSmoothNear_logSumSqTwoForms {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : IsSmoothNear logSumSqTwoForms u := (eventually_mem_genericLocus hu).mono fun _ hy => contDiffAt_logSumSqTwoForms hy
lemma isSmoothNear_logVolumeDensity {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : IsSmoothNear logVolumeDensity u := (eventually_mem_genericLocus hu).mono fun _ hy => contDiffAt_logVolumeDensity hy

lemma analyticAt_of_isHolomorphicWithSignAt_one {Φ : ComplexTwoSpace → ComplexTwoSpace} {u : ComplexTwoSpace} (h : IsHolomorphicWithSignAt Φ 1 u) : AnalyticAt ℂ Φ u := by
  rcases h with ⟨_, ha, _⟩ | ⟨h, _⟩
  · exact ha
  · norm_num at h

lemma isSmoothNear_comp_of_isHolomorphicVolumePreserving {Φ : ComplexTwoSpace → ComplexTwoSpace} (hΦ : IsHolomorphicVolumePreserving Φ) {f : ComplexTwoSpace → ℝ} (hf : ∀ y ∈ genericLocus, ContDiffAt ℝ ∞ f y) {u : ComplexTwoSpace} (hu : u ∈ genericLocus) :
    IsSmoothNear (f ∘ Φ) u := by
  refine (eventually_mem_genericLocus hu).mono fun y hy => ?_
  obtain ⟨m, h, _⟩ := hΦ y hy
  exact (hf _ m).comp y (((analyticAt_of_isHolomorphicWithSignAt_one h).contDiffAt).restrict_scalars ℝ)

section
variable [Fact OrthogonalComplexStructureFacts]

lemma realFourSpaceToComplexPair_complexPairToRealFourSpace (u : ComplexTwoSpace) : realFourSpaceToComplexPair (complexPairToRealFourSpace u) = u := by
  obtain ⟨L, hL, hLs⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← hL, ← hLs]; exact L.symm_apply_apply u

lemma contDiff_realFourSpaceToComplexPair : ContDiff ℝ ∞ realFourSpaceToComplexPair := by
  obtain ⟨L, hL, hLs⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← hLs]; exact L.symm.contDiff

lemma isSmoothNear_comp_realFourSpaceToComplexPair {f : ComplexTwoSpace → ℝ} {u : ComplexTwoSpace} (h : IsSmoothNear f u) : IsSmoothNear (f ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) := by
  have ht : Tendsto realFourSpaceToComplexPair (𝓝 (complexPairToRealFourSpace u)) (𝓝 u) := by
    have := contDiff_realFourSpaceToComplexPair.continuous.tendsto (complexPairToRealFourSpace u); rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace] at this
  exact (ht.eventually h).mono fun x hx => hx.comp x contDiff_realFourSpaceToComplexPair.contDiffAt

lemma eventually_realFourSpaceToComplexPair_mem_genericLocus {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : ∀ᶠ x in 𝓝 (complexPairToRealFourSpace u), realFourSpaceToComplexPair x ∈ genericLocus := by
  have ht : Tendsto realFourSpaceToComplexPair (𝓝 (complexPairToRealFourSpace u)) (𝓝 u) := by
    have := contDiff_realFourSpaceToComplexPair.continuous.tendsto (complexPairToRealFourSpace u); rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace] at this
  exact ht.eventually (eventually_mem_genericLocus hu)

variable [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus]

lemma complexSecondDeriv_sub_two_mul_logNorm {F : RealFourSpace → ℝ} {h : ComplexTwoSpace → ℂ} {x : RealFourSpace} (hF : IsSmoothNear F x) (ha : AnalyticAt ℂ h (realFourSpaceToComplexPair x))
    (h0 : h (realFourSpaceToComplexPair x) ≠ 0) : complexSecondDeriv (fun y => F y - 2 * logNorm (h (realFourSpaceToComplexPair y))) x = complexSecondDeriv F x := by
  have pl := ((Fact.out : HolomorphicMapCalculus).complexSecondDeriv_of_analyticAt ha).2.2.2.1 h0
  have LA : ComplexSecondDerivCalculus := Fact.out
  have hG : IsSmoothNear (fun y => 2 * logNorm (h (realFourSpaceToComplexPair y))) x := pl.1.mono fun y hy => contDiffAt_const.mul hy
  rw [(LA.complexSecondDeriv_add_sub hF hG).2]
  have : complexSecondDeriv (fun y => 2 * logNorm (h (realFourSpaceToComplexPair y))) x = 0 := by
    show complexSecondDeriv (fun y => 2 * Real.log ‖h (realFourSpaceToComplexPair y)‖) x = 0
    rw [LA.complexSecondDeriv_const_mul 2 pl.1, pl.2, smul_zero]
  rw [this, sub_zero]

lemma analyticAt_potentialDenominator {u : ComplexTwoSpace} : AnalyticAt ℂ potentialDenominator u := by
  unfold potentialDenominator
  exact ((((analyticAt_const.mul analyticAt_fst).mul (analyticAt_snd.sub analyticAt_const)).mul
    ((analyticAt_fst.mul analyticAt_snd).sub analyticAt_const)).mul
    (((analyticAt_const.add analyticAt_fst).mul analyticAt_snd).sub analyticAt_const))

lemma complexSecondDeriv_logVolumeDensity_eq {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : complexSecondDeriv (logVolumeDensity ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) = complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) := by
  have := complexSecondDeriv_sub_two_mul_logNorm (F := logSumSqTwoForms ∘ realFourSpaceToComplexPair) (h := potentialDenominator) (isSmoothNear_comp_realFourSpaceToComplexPair (isSmoothNear_logSumSqTwoForms hu)) (by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact analyticAt_potentialDenominator)
    (by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact potentialDenominator_ne_zero hu)
  exact this

variable [Fact LogAbsDetFDerivPullbackProperties]

lemma complexSecondDeriv_logSumSqTwoForms_comp_eq {Φ : ComplexTwoSpace → ComplexTwoSpace} (hΦ : IsHolomorphicVolumePreserving Φ) {u : ComplexTwoSpace} (hu : u ∈ genericLocus) :
    complexSecondDeriv (logSumSqTwoForms ∘ Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) = complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) := by
  obtain ⟨m, hol, _⟩ := hΦ u hu
  have LA : ComplexSecondDerivCalculus := Fact.out
  have e1 : complexSecondDeriv (logVolumeDensity ∘ Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) = complexSecondDeriv (logSumSqTwoForms ∘ Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) := by
    have := complexSecondDeriv_sub_two_mul_logNorm (F := logSumSqTwoForms ∘ Φ ∘ realFourSpaceToComplexPair) (h := potentialDenominator ∘ Φ) (isSmoothNear_comp_realFourSpaceToComplexPair (isSmoothNear_comp_of_isHolomorphicVolumePreserving hΦ (fun y hy => contDiffAt_logSumSqTwoForms hy) hu))
      (by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact analyticAt_potentialDenominator.comp (analyticAt_of_isHolomorphicWithSignAt_one hol)) (by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact potentialDenominator_ne_zero m)
    exact this
  have e2 := ((Fact.out : LogAbsDetFDerivPullbackProperties).complexSecondDeriv_pullbackPotential logVolumeDensity Φ 1 u hol (isSmoothNear_logVolumeDensity m)).2.2.1
  have e3 : (volumeFormPullback logVolumeDensity Φ ∘ realFourSpaceToComplexPair) =ᶠ[𝓝 (complexPairToRealFourSpace u)] (logVolumeDensity ∘ realFourSpaceToComplexPair) :=
    (eventually_realFourSpaceToComplexPair_mem_genericLocus hu).mono fun x hx => (hΦ _ hx).2.2
  rw [← e1, e2, (LA.complexSecondDeriv_congr_eventuallyEq e3).self_of_nhds, complexSecondDeriv_logVolumeDensity_eq hu]

end

end MonopoleEquations.NegInversionSymmetryInvariance
