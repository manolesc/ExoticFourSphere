import MonopoleEquations.ControlledCharts.RealFourSpaceDeterminant
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ComplexPairDerivativeDeterminant
open MonopoleEquations.BubbleGluing

theorem analyticAt_complexDerivDet {Φ : ℂ × ℂ → ℂ × ℂ} {z : ℂ × ℂ} (h : AnalyticAt ℂ Φ z) :
    AnalyticAt ℂ (complexDerivDet Φ) z := by
  have hd := h.fderiv
  have e : ∀ w : ℂ × ℂ, AnalyticAt ℂ (fun z => fderiv ℂ Φ z w) z := fun w =>
    ((ContinuousLinearMap.apply ℂ (ℂ × ℂ) w).analyticAt _).comp hd
  have e1 : ∀ w : ℂ × ℂ, AnalyticAt ℂ (fun z => (fderiv ℂ Φ z w).1) z := fun w =>
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (e w)
  have e2 : ∀ w : ℂ × ℂ, AnalyticAt ℂ (fun z => (fderiv ℂ Φ z w).2) z := fun w =>
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp (e w)
  exact ((e1 _).mul (e2 _)).sub ((e1 _).mul (e2 _))

section
variable [Fact OrthogonalComplexStructureFacts]

theorem contDiffAt_of_contDiffAt_realMapOfComplexPairMap {Φ : ComplexTwoSpace → ComplexTwoSpace} {z : ComplexTwoSpace} (h : ContDiffAt ℝ ∞ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace z)) :
    ContDiffAt ℝ ∞ Φ z := by
  have h2 : ContDiffAt ℝ ∞ realFourSpaceToComplexPair ((realMapOfComplexPairMap Φ ∘ complexPairToRealFourSpace) z) := by
    rw [← coe_complexPairEquivRealFourSpace_symm]; exact complexPairEquivRealFourSpace.symm.contDiff.contDiffAt
  refine (h2.comp z (contDiffAt_comp_complexPairToRealFourSpace h)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem realMapOfComplexPairMap_eventuallyEq {Φ Φ' : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (h : Φ =ᶠ[𝓝 p] Φ') :
    realMapOfComplexPairMap Φ =ᶠ[𝓝 (complexPairToRealFourSpace p)] realMapOfComplexPairMap Φ' := by
  filter_upwards [eventually_comp_realFourSpaceToComplexPair h] with y hy
  simp only [realMapOfComplexPairMap, Function.comp_apply, hy]

variable [Fact HolomorphicMapCalculus]

theorem complexLinear_det_eq_sq_norm_complexDerivDet_of_analyticAt {Φ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (ha : AnalyticAt ℂ Φ p) :
    IsSmoothNear (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p) ∧
    (∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), ∀ v, fderiv ℝ (realMapOfComplexPairMap Φ) y (complexStructure v) = complexStructure (fderiv ℝ (realMapOfComplexPairMap Φ) y v)) ∧
    ∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), (fderiv ℝ (realMapOfComplexPairMap Φ) y).det = ‖complexDerivDet Φ (realFourSpaceToComplexPair y)‖ ^ 2 := by
  have hm := (Fact.out : HolomorphicMapCalculus).smooth_complexLinear_realMap_of_analyticAt (x := complexPairToRealFourSpace p) (by rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace])
  refine ⟨hm.1, hm.2.1, ?_⟩
  have hev : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), AnalyticAt ℂ Φ (realFourSpaceToComplexPair y) := eventually_comp_realFourSpaceToComplexPair ha.eventually_analyticAt
  filter_upwards [hev] with y hy using ((Fact.out : HolomorphicMapCalculus).smooth_complexLinear_realMap_of_analyticAt hy).2.2.2.1

theorem antilinear_det_eq_sq_norm_complexDerivDet_of_eq_conj_comp {Φ Ψ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (he : Φ =ᶠ[𝓝 p] conjComplexPair ∘ Ψ) (ha : AnalyticAt ℂ Ψ p) :
    IsSmoothNear (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p) ∧
    (∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), ∀ v, fderiv ℝ (realMapOfComplexPairMap Φ) y (complexStructure v) = -complexStructure (fderiv ℝ (realMapOfComplexPairMap Φ) y v)) ∧
    ∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), (fderiv ℝ (realMapOfComplexPairMap Φ) y).det = ‖complexDerivDet Ψ (realFourSpaceToComplexPair y)‖ ^ 2 := by
  have hr := realMapOfComplexPairMap_eventuallyEq he
  have hf := hr.fderiv (𝕜 := ℝ)
  have hA := (Fact.out : HolomorphicMapCalculus).smooth_antilinear_conjComp_of_analyticAt (Φ := Ψ) (x := complexPairToRealFourSpace p) (by rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace])
  have hev : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), AnalyticAt ℂ Ψ (realFourSpaceToComplexPair y) := eventually_comp_realFourSpaceToComplexPair ha.eventually_analyticAt
  refine ⟨isSmoothNear_congr_of_eventuallyEq hr hA.1, ?_, ?_⟩
  · filter_upwards [hf, hA.2.1] with y hy h2; rw [hy]; exact h2
  · filter_upwards [hf, hev] with y hy h2; rw [hy]; exact ((Fact.out : HolomorphicMapCalculus).smooth_antilinear_conjComp_of_analyticAt h2).2.2

theorem exists_analyticAt_det_eq_sq_norm_of_isHolomorphicWithSignAt {Φ : ComplexTwoSpace → ComplexTwoSpace} {σ : ℝ} {p : ComplexTwoSpace} (h : IsHolomorphicWithSignAt Φ σ p) :
    IsSmoothNear (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p) ∧ (∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), NormalizesComplexStructure (fderiv ℝ (realMapOfComplexPairMap Φ) y)) ∧
    ∃ g : ComplexTwoSpace → ℂ, AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
      ∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), (fderiv ℝ (realMapOfComplexPairMap Φ) y).det = ‖g (realFourSpaceToComplexPair y)‖ ^ 2 := by
  rcases h with ⟨-, ha, hc⟩ | ⟨-, Ψ, he, ha, hc⟩
  · obtain ⟨h1, h2, h3⟩ := complexLinear_det_eq_sq_norm_complexDerivDet_of_analyticAt ha
    exact ⟨h1, h2.mono fun y hy => Or.inl hy, complexDerivDet Φ, analyticAt_complexDerivDet ha, hc, h3⟩
  · obtain ⟨h1, h2, h3⟩ := antilinear_det_eq_sq_norm_complexDerivDet_of_eq_conj_comp he ha
    exact ⟨h1, h2.mono fun y hy => Or.inr hy, complexDerivDet Ψ, analyticAt_complexDerivDet ha, hc, h3⟩

theorem det_fderiv_pos_of_isHolomorphicWithSignAt {Φ : ComplexTwoSpace → ComplexTwoSpace} {σ : ℝ} {p : ComplexTwoSpace} (h : IsHolomorphicWithSignAt Φ σ p) :
    0 < (fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p)).det := by
  obtain ⟨-, -, g, -, hg, h3⟩ := exists_analyticAt_det_eq_sq_norm_of_isHolomorphicWithSignAt h
  rw [h3.self_of_nhds, realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact pow_pos (norm_pos_iff.2 hg) 2

theorem isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt {Φ : ComplexTwoSpace → ComplexTwoSpace} {σ : ℝ} {p : ComplexTwoSpace} (h : IsHolomorphicWithSignAt Φ σ p) : IsSmoothLocalDiffeomorphAt Φ p := by
  obtain ⟨h1, -, -⟩ := exists_analyticAt_det_eq_sq_norm_of_isHolomorphicWithSignAt h
  have hd := det_fderiv_pos_of_isHolomorphicWithSignAt h
  rw [det_fderiv_realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace] at hd
  refine isSmoothLocalDiffeomorphAt_of_det_ne_zero ?_ hd.ne'
  have := eventually_comp_complexPairToRealFourSpace (P := fun y => ContDiffAt ℝ ∞ (realMapOfComplexPairMap Φ) y) h1
  rw [realFourSpaceToComplexPair_complexPairToRealFourSpace] at this
  filter_upwards [this] with z hz using contDiffAt_of_contDiffAt_realMapOfComplexPairMap hz

theorem logAbsDetFDeriv_eventuallyEq_two_mul_log_norm {Φ : ComplexTwoSpace → ComplexTwoSpace} {σ : ℝ} {p : ComplexTwoSpace} (h : IsHolomorphicWithSignAt Φ σ p) :
    ∃ g : ComplexTwoSpace → ℂ, AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
      logAbsDetFDeriv Φ ∘ realFourSpaceToComplexPair =ᶠ[𝓝 (complexPairToRealFourSpace p)] fun y => 2 * Real.log ‖g (realFourSpaceToComplexPair y)‖ := by
  obtain ⟨-, -, g, ha, hg, h3⟩ := exists_analyticAt_det_eq_sq_norm_of_isHolomorphicWithSignAt h
  refine ⟨g, ha, hg, ?_⟩
  filter_upwards [h3] with y hy
  simp only [Function.comp_apply, logAbsDetFDeriv_eq_log_abs_det_fderiv, complexPairToRealFourSpace_realFourSpaceToComplexPair, hy, abs_pow, abs_norm, Real.log_pow]
  push_cast; ring

variable [Fact ComplexSecondDerivCalculus]

theorem complexSecondDeriv_logAbsDetFDeriv_eq_zero {Φ : ComplexTwoSpace → ComplexTwoSpace} {σ : ℝ} {p : ComplexTwoSpace} (h : IsHolomorphicWithSignAt Φ σ p) :
    IsSmoothNear (logAbsDetFDeriv Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) ∧ complexSecondDeriv (logAbsDetFDeriv Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) = 0 := by
  obtain ⟨g, ha, hg, he⟩ := logAbsDetFDeriv_eventuallyEq_two_mul_log_norm h
  have ha' : AnalyticAt ℂ g (realFourSpaceToComplexPair (complexPairToRealFourSpace p)) := by rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have hP := (Fact.out : HolomorphicMapCalculus).complexSecondDeriv_of_analyticAt ha'
  have hg' : g (realFourSpaceToComplexPair (complexPairToRealFourSpace p)) ≠ 0 := by rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace]
  obtain ⟨hs, hl⟩ := hP.2.2.2.1 hg'
  have hs2 : IsSmoothNear (fun y => 2 * Real.log ‖g (realFourSpaceToComplexPair y)‖) (complexPairToRealFourSpace p) := by
    filter_upwards [hs] with y hy using contDiffAt_const.mul hy
  refine ⟨isSmoothNear_congr_of_eventuallyEq he hs2, ?_⟩
  rw [((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_congr_eventuallyEq he).self_of_nhds, (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_const_mul 2 hs, hl, smul_zero]

end
end MonopoleEquations.ComplexPairDerivativeDeterminant
