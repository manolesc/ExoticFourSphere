import MonopoleEquations.BubblingCompactness.QuaternionPullbackPotential

open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace TopologicalChargePullbackIntegral
open GaugeAlgebraBracketFormulas MonopoleEquations.InfinitesimalGaugeAlgebra
variable {r s : ℕ}

theorem flat_isSmoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem integrableOn_of_continuousOn_of_eq_zero_off_compact {φ : RealFourSpace → ℝ} {Ω L : Set RealFourSpace} (hΩ : IsOpen Ω) (hL : IsCompact L) (hLΩ : L ⊆ Ω)
    (hc : ContinuousOn φ Ω) (h0 : ∀ x ∈ Ω \ L, φ x = 0) : IntegrableOn φ Ω :=
  ((hc.mono hLΩ).integrableOn_compact hL).of_forall_sdiff_eq_zero hΩ.measurableSet h0

theorem integral_flatTopologicalChargeDensity_eq_integral_pullback [Fact FlatChargeInvariantUnderCompactVariation] [Fact FieldStrengthPullbackNaturality] {Ω K : Set RealFourSpace} {A : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (f : GaugeFactor r s) (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hA : ContDiffOn ℝ ∞ A Ω)
    (hg : IsSmoothUnitaryOn g (Ω \ K)) (hAg : EqOn A (gaugeTransform Frame.flat g 0) (Ω \ K)) {A0 : GaugePotential 1 0}
    (hA0s : ContDiff ℝ ∞ A0) (hA0 : ∀ y : RealFourSpace, 1 / 2 ≤ ‖y‖ → ∀ i k,
      A0 y i (.inl (0, k)) = -(imCoords (quaternionBasis i * star (coordsToQuaternion y)) k) / ‖y‖ ^ 2)
    (hA0z : ∀ y : RealFourSpace, 1 / 2 ≤ ‖y‖ → flatTopologicalChargeDensity (.inl 0) A0 y = 0) :
    ∃ (L2 : Set RealFourSpace) (G : RealFourSpace → RealFourSpace), IsCompact L2 ∧ L2 ⊆ Ω ∧ ContDiffOn ℝ ∞ G Ω ∧
      (∀ x ∈ Ω \ L2, ‖G x‖ = 1) ∧ (f.isRight → ∀ y, G y 2 = 0) ∧
      ∫ x in Ω, flatTopologicalChargeDensity f A x = ∫ x in Ω, flatTopologicalChargeDensity (.inl 0) A0 (G x) * (fderiv ℝ G x).det := by
  obtain ⟨L1, L2, χ, hL2, hL2Ω, hKL1, hL12, hχ, hχ0, hχ1⟩ := exists_contDiff_eqOn_zero_eqOn_one_compl hK hΩ hKΩ
  set G : RealFourSpace → RealFourSpace := fun x => χ x • ofQuaternionCLM (factorQuaternion f (g x)) with hGdef
  have hΩK : IsOpen (Ω \ K) := hΩ.sdiff hK.isClosed
  have hKL2 : K ⊆ L2 := hKL1.trans (interior_subset.trans (hL12.trans interior_subset))
  have hsub : Ω \ L2 ⊆ Ω \ K := sdiff_subset_sdiff_right hKL2
  have hΩL : IsOpen (Ω \ L2) := hΩ.sdiff hL2.isClosed
  have hGs : ContDiffOn ℝ ∞ G Ω := by
    intro x hx
    by_cases h1 : x ∈ interior L1
    · have : G =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isOpen_interior.mem_nhds h1] with y hy
        have : χ y = 0 := hχ0 (interior_subset hy)
        simp [hGdef, this]
      exact (contDiffAt_const.congr_of_eventuallyEq this).contDiffWithinAt
    · have hxK : x ∈ Ω \ K := ⟨hx, fun h => h1 (hKL1 h)⟩
      have h2 : ContDiffOn ℝ ∞ (fun x => ofQuaternionCLM (factorQuaternion f (g x))) (Ω \ K) :=
        (ofQuaternionCLM.comp (factorQuaternion f)).contDiff.comp_contDiffOn hg.contDiffOn
      exact ((hχ.contDiffOn.smul h2).contDiffAt (hΩK.mem_nhds hxK)).contDiffWithinAt
  have hoff : ∀ x ∈ Ω \ L2, G =ᶠ[𝓝 x] fun y => ofQuaternionCLM (factorQuaternion f (g y)) := by
    intro x hx
    filter_upwards [hΩL.mem_nhds hx] with y hy
    have : χ y = 1 := hχ1 (fun h => hy.2 (interior_subset h))
    simp [hGdef, this]
  have hgd : ∀ x ∈ Ω \ K, DifferentiableAt ℝ g x := fun x hx =>
    (hg.contDiffOn.differentiableOn (by simp)).differentiableAt (hΩK.mem_nhds hx)
  have hDG : ∀ x ∈ Ω \ L2, ∀ v, fderiv ℝ G x v = ofQuaternionCLM (factorQuaternion f (fderiv ℝ g x v)) := by
    intro x hx v
    rw [(hoff x hx).fderiv_eq,
      show (fun y => ofQuaternionCLM (factorQuaternion f (g y))) = (ofQuaternionCLM.comp (factorQuaternion f)) ∘ g from rfl,
      ((ofQuaternionCLM.comp (factorQuaternion f)).hasFDerivAt.comp x (hgd x (hsub hx)).hasFDerivAt).fderiv]
    rfl
  have hGx : ∀ x ∈ Ω \ L2, G x = ofQuaternionCLM (factorQuaternion f (g x)) := fun x hx => (hoff x hx).eq_of_nhds
  have hnr : ∀ x ∈ Ω \ L2, ‖factorQuaternion f (g x)‖ = 1 := fun x hx =>
    norm_factorQuaternion_of_mem_unitary f (hg.mem_unitary x (hsub hx))
  have hnG : ∀ x ∈ Ω \ L2, ‖G x‖ = 1 := fun x hx => by rw [hGx x hx, norm_ofQuaternionCLM, hnr x hx]
  set A1 : GaugePotential 1 0 := fun y => slotwiseLinearMap (projFactorInfinitesimal f) (A y) with hA1
  set Bp : GaugePotential 1 0 := pullbackPotential A0 G (fderiv ℝ G) with hBp
  have hA1s : ContDiffOn ℝ ∞ A1 Ω := (slotwiseLinearMap (projFactorInfinitesimal f)).contDiff.comp_contDiffOn hA
  obtain ⟨hBs, -, hBcw, -⟩ := (Fact.out : FieldStrengthPullbackNaturality) 1 0 Frame.flat Frame.flat Ω univ G
    (fderiv ℝ G) A0 (flat_isSmoothOn hΩ) (flat_isSmoothOn isOpen_univ) hGs (mapsTo_univ _ _)
    (fun x _ => by simp [Frame.flat]) hA0s.contDiffOn
  have hBA1 : EqOn A1 Bp (Ω \ L2) := fun x hx => by
    show slotwiseLinearMap (projFactorInfinitesimal f) (A x) = pullbackPotential A0 G (fderiv ℝ G) x
    rw [pullbackPotential_eq_cotangentTensorMap_gaugeTransform hA0 (hDG x hx) (hGx x hx) (hnr x hx), hAg (hsub hx)]
  have hBcw' : ∀ x ∈ Ω, flatTopologicalChargeDensity (.inl 0) Bp x = flatTopologicalChargeDensity (.inl 0) A0 (G x) * (fderiv ℝ G x).det :=
    fun x hx => by rw [flatTopologicalChargeDensity, hBcw x hx, mul_comm]; rfl
  have hB0 : ∀ x ∈ Ω \ L2, flatTopologicalChargeDensity (.inl 0) Bp x = 0 := fun x hx => by
    rw [hBcw' x hx.1, hA0z _ (by rw [hnG x hx]; norm_num), zero_mul]
  have hA10 : ∀ x ∈ Ω \ L2, flatTopologicalChargeDensity (.inl 0) A1 x = 0 := fun x hx => by
    rw [flatTopologicalChargeDensity_congr_of_eqOn hΩL hBA1 hx, hB0 x hx]
  have hiB : IntegrableOn (flatTopologicalChargeDensity (.inl 0) Bp) Ω := integrableOn_of_continuousOn_of_eq_zero_off_compact hΩ hL2 hL2Ω (continuousOn_flatTopologicalChargeDensity hΩ hBs _) hB0
  have hiA1 : IntegrableOn (flatTopologicalChargeDensity (.inl 0) A1) Ω := integrableOn_of_continuousOn_of_eq_zero_off_compact hΩ hL2 hL2Ω (continuousOn_flatTopologicalChargeDensity hΩ hA1s _) hA10
  have hvar := (Fact.out : FlatChargeInvariantUnderCompactVariation) 1 0 Ω L2 A1 Bp (.inl 0) hΩ hL2 hL2Ω hA1s hBs hBA1
  rw [integral_sub hiA1 hiB, sub_eq_zero] at hvar
  refine ⟨L2, G, hL2, hL2Ω, hGs, hnG, ?_, ?_⟩
  · intro hf y
    obtain ⟨b, rfl⟩ : ∃ b, f = .inr b := by
      cases f with
      | inl a => simp at hf
      | inr b => exact ⟨b, rfl⟩
    simp [hGdef, ofQuaternionCLM_apply, factorQuaternion_inr]
  · calc ∫ x in Ω, flatTopologicalChargeDensity f A x = ∫ x in Ω, flatTopologicalChargeDensity (.inl 0) A1 x :=
          setIntegral_congr_fun hΩ.measurableSet fun x hx =>
            flatTopologicalChargeDensity_eq_projFactorInfinitesimal ((hA.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hx)) f
      _ = ∫ x in Ω, flatTopologicalChargeDensity (.inl 0) Bp x := hvar
      _ = _ := setIntegral_congr_fun hΩ.measurableSet hBcw'

end TopologicalChargePullbackIntegral

theorem flatChargeIntegrality [Fact DegreeIsInteger] [Fact FlatChargeInvariantUnderCompactVariation] [Fact ExistsUnitChargeModelPotential] [Fact FieldStrengthPullbackNaturality] : FlatChargeIntegrality := by
  intro r s Ω K A g f hΩ hK hKΩ hA hg hAg
  obtain ⟨A0, hA0s, hA0, hA0z, hA0i⟩ := (Fact.out : ExistsUnitChargeModelPotential)
  obtain ⟨L2, G, hL2, hL2Ω, hGs, hnG, hG2, hint⟩ :=
    TopologicalChargePullbackIntegral.integral_flatTopologicalChargeDensity_eq_integral_pullback f hΩ hK hKΩ hA hg hAg hA0s hA0 hA0z
  rw [hint]
  cases f with
  | inr b =>
    refine ⟨0, fun _ => rfl, ?_⟩
    rw [Int.cast_zero, mul_zero]
    have : ∀ x ∈ Ω, flatTopologicalChargeDensity (.inl 0) A0 (G x) * (fderiv ℝ G x).det = 0 := fun x hx => by
      rw [TopologicalChargePullbackIntegral.det_fderiv_eq_zero_of_forall_apply_two_eq_zero ((hGs.differentiableOn (by simp)).differentiableAt
        (hΩ.mem_nhds hx)) (hG2 rfl), mul_zero]
    rw [setIntegral_congr_fun hΩ.measurableSet this]
    simp
  | inl a =>
    obtain ⟨n, hn⟩ := (Fact.out : DegreeIsInteger) Ω L2 G hΩ hL2 hL2Ω hGs (fun x hx => (hnG x hx).ge)
    have hφc : Continuous (flatTopologicalChargeDensity (.inl 0) A0) :=
      continuousOn_univ.1 (TopologicalChargePullbackIntegral.continuousOn_flatTopologicalChargeDensity isOpen_univ hA0s.contDiffOn _)
    have hsupp : tsupport (flatTopologicalChargeDensity (.inl 0) A0) ⊆ ball 0 1 := by
      refine (closure_minimal ?_ isClosed_closedBall).trans
        (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))
      intro y hy
      rw [mem_closedBall, dist_zero_right]
      by_contra h
      push Not at h
      exact hy (hA0z y h.le)
    rw [hn _ hφc hsupp]
    rcases (abs_eq (by positivity)).1 hA0i with h | h
    · exact ⟨n, fun h' => by simp at h', by rw [h]; ring⟩
    · exact ⟨-n, fun h' => by simp at h', by rw [h]; push_cast; ring⟩

instance instFactFlatChargeIntegrality [Fact DegreeIsInteger] [Fact FlatChargeInvariantUnderCompactVariation] [Fact ExistsUnitChargeModelPotential]
    [Fact FieldStrengthPullbackNaturality] : Fact FlatChargeIntegrality := ⟨flatChargeIntegrality⟩

end MonopoleEquations
