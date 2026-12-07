import MonopoleEquations.ControlledCharts.FractionalLinearCornerTransition
import MonopoleEquations.ControlledCharts.InverseShiftCornerTransition
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerCoordinateChanges
open MonopoleEquations MonopoleEquations.BubbleGluing

def prodSwap (z : ComplexTwoSpace) : ComplexTwoSpace := (z.2, z.1)
def negSwap (z : ComplexTwoSpace) : ComplexTwoSpace := (-z.2, -z.1)

def neighborCornerCoordMap : Bool → Fin 3 → ComplexTwoSpace → ComplexTwoSpace
  | true, 0 => negSwap
  | true, _ => prodSwap
  | false, 0 => prodSwap
  | false, _ => negSwap

def neighborCornerIndex (j : Fin 3) : Fin 3 := ![1, 0, 2] j

def cornerLogPotential : Bool → Fin 3 → ComplexTwoSpace → ℝ
  | true, 0 => mobiusCornerLogNormSq
  | true, 1 => invShiftLogPotential
  | true, _ => quadraticCornerLogNormSq
  | false, 0 => fun z => invShiftLogPotential (prodSwap z)
  | false, 1 => fun z => mobiusCornerLogNormSq (negSwap z)
  | false, _ => fractionalLinearLogPotential

def cornerLogPotentialConst : Bool → Fin 3 → ℝ
  | true, 2 => 2 * logNorm 2
  | _, _ => 0

theorem neighborCornerCoordMap_eq_prodSwap_or_negSwap (b : Bool) (j : Fin 3) : neighborCornerCoordMap b j = prodSwap ∨ neighborCornerCoordMap b j = negSwap := by
  cases b <;> fin_cases j <;> simp [neighborCornerCoordMap]

theorem continuous_prodSwap : Continuous prodSwap := by unfold prodSwap; fun_prop
theorem continuous_negSwap : Continuous negSwap := by unfold negSwap; fun_prop
theorem continuous_neighborCornerCoordMap (b : Bool) (j : Fin 3) : Continuous (neighborCornerCoordMap b j) := by
  rcases neighborCornerCoordMap_eq_prodSwap_or_negSwap b j with h | h
  · rw [h]; exact continuous_prodSwap
  · rw [h]; exact continuous_negSwap
theorem neighborCornerCoordMap_zero (b : Bool) (j : Fin 3) : neighborCornerCoordMap b j 0 = 0 := by
  rcases neighborCornerCoordMap_eq_prodSwap_or_negSwap b j with h | h <;> rw [h] <;> simp [prodSwap, negSwap]
theorem tendsto_neighborCornerCoordMap_zero (b : Bool) (j : Fin 3) : Tendsto (neighborCornerCoordMap b j) (𝓝 0) (𝓝 0) := by
  have := (continuous_neighborCornerCoordMap b j).tendsto 0; rwa [neighborCornerCoordMap_zero] at this

theorem prodSwap_isHolomorphic_and_logAbsDetFDeriv_eq_zero [Fact LogAbsDetFDerivPullbackProperties] (z : ComplexTwoSpace) : IsHolomorphicWithSignAt prodSwap 1 z ∧ logAbsDetFDeriv prodSwap z = 0 := by
  have han : AnalyticAt ℂ prodSwap z := analyticAt_snd.prod analyticAt_fst
  have hJ : complexDerivDet prodSwap z = -1 := by
    rw [complexDerivDet_eq_of_hasDerivAt han.differentiableAt (a := 0) (b := 1) (c := 1) (d := 0)
      (by simpa [prodSwap] using hasDerivAt_const z.1 z.2) (by simpa [prodSwap] using hasDerivAt_id' z.2)
      (by simpa [prodSwap] using hasDerivAt_id' z.1) (by simpa [prodSwap] using hasDerivAt_const z.2 z.1)]
    ring
  have h := isHolomorphicWithSignAt_one_of_analyticAt han (by rw [hJ]; norm_num)
  refine ⟨h, ?_⟩
  rw [(isSmoothLocalDiffeomorphAt_and_logAbsDetFDeriv_eq h).2, hJ]; simp [logNorm]

theorem negSwap_isHolomorphic_and_logAbsDetFDeriv_eq_zero [Fact LogAbsDetFDerivPullbackProperties] (z : ComplexTwoSpace) : IsHolomorphicWithSignAt negSwap 1 z ∧ logAbsDetFDeriv negSwap z = 0 := by
  have han : AnalyticAt ℂ negSwap z := analyticAt_snd.neg.prod analyticAt_fst.neg
  have hJ : complexDerivDet negSwap z = -1 := by
    rw [complexDerivDet_eq_of_hasDerivAt han.differentiableAt (a := 0) (b := -1) (c := -1) (d := 0)
      (by simpa [negSwap] using hasDerivAt_const z.1 (-z.2)) (by simpa [negSwap] using hasDerivAt_neg z.2)
      (by simpa [negSwap] using hasDerivAt_neg z.1) (by simpa [negSwap] using hasDerivAt_const z.2 (-z.1))]
    ring
  have h := isHolomorphicWithSignAt_one_of_analyticAt han (by rw [hJ]; norm_num)
  refine ⟨h, ?_⟩
  rw [(isSmoothLocalDiffeomorphAt_and_logAbsDetFDeriv_eq h).2, hJ]; simp [logNorm]

theorem neighborCornerCoordMap_isHolomorphic_and_logAbsDetFDeriv_eq_zero [Fact LogAbsDetFDerivPullbackProperties] (b : Bool) (j : Fin 3) (z : ComplexTwoSpace) : IsHolomorphicWithSignAt (neighborCornerCoordMap b j) 1 z ∧ logAbsDetFDeriv (neighborCornerCoordMap b j) z = 0 := by
  rcases neighborCornerCoordMap_eq_prodSwap_or_negSwap b j with h | h
  · rw [h]; exact prodSwap_isHolomorphic_and_logAbsDetFDeriv_eq_zero z
  · rw [h]; exact negSwap_isHolomorphic_and_logAbsDetFDeriv_eq_zero z

theorem logNorm_add_logNorm_neighborCornerCoordMap (b : Bool) (j : Fin 3) (z : ComplexTwoSpace) : logNorm (neighborCornerCoordMap b j z).1 + logNorm (neighborCornerCoordMap b j z).2 = logNorm z.1 + logNorm z.2 := by
  rcases neighborCornerCoordMap_eq_prodSwap_or_negSwap b j with h | h <;> rw [h] <;> simp [prodSwap, negSwap, logNorm] <;> ring

theorem isSmoothNear_comp_of_contDiff_of_tendsto_zero {f : ComplexTwoSpace → ℝ} {σ : ComplexTwoSpace → ComplexTwoSpace} (hσ : ContDiff ℝ ∞ σ) (h0 : Tendsto σ (𝓝 0) (𝓝 0))
    (hf : IsSmoothNear f 0) : IsSmoothNear (fun z => f (σ z)) 0 := by
  have := h0.eventually hf
  filter_upwards [this] with y hy
  exact hy.comp y hσ.contDiffAt

theorem tendsto_prodSwap_zero : Tendsto prodSwap (𝓝 0) (𝓝 0) := by
  have := continuous_prodSwap.tendsto 0; rwa [show prodSwap 0 = 0 by simp [prodSwap]] at this
theorem tendsto_negSwap_zero : Tendsto negSwap (𝓝 0) (𝓝 0) := by
  have := continuous_negSwap.tendsto 0; rwa [show negSwap 0 = 0 by simp [negSwap]] at this
theorem contDiff_prodSwap : ContDiff ℝ ∞ prodSwap := by unfold prodSwap; fun_prop
theorem contDiff_negSwap : ContDiff ℝ ∞ negSwap := by unfold negSwap; fun_prop

theorem cornerLogPotential_isSmoothNear_zero_and_eq_zero (b : Bool) (j : Fin 3) : IsSmoothNear (cornerLogPotential b j) 0 ∧ cornerLogPotential b j 0 = 0 := by
  cases b <;> fin_cases j
  · refine ⟨isSmoothNear_comp_of_contDiff_of_tendsto_zero (σ := prodSwap) contDiff_prodSwap tendsto_prodSwap_zero invShiftLogPotential_isSmoothNear_zero_and_eq_zero.1, ?_⟩
    show invShiftLogPotential (prodSwap 0) = 0; rw [show prodSwap 0 = 0 by simp [prodSwap]]; exact invShiftLogPotential_isSmoothNear_zero_and_eq_zero.2
  · refine ⟨isSmoothNear_comp_of_contDiff_of_tendsto_zero (σ := negSwap) contDiff_negSwap tendsto_negSwap_zero mobiusCornerLogNormSq_isSmoothNear_zero_and_eq_zero.1, ?_⟩
    show mobiusCornerLogNormSq (negSwap 0) = 0; rw [show negSwap 0 = 0 by simp [negSwap]]; exact mobiusCornerLogNormSq_isSmoothNear_zero_and_eq_zero.2
  · exact fractionalLinearLogPotential_isSmoothNear_zero_and_eq_zero
  · exact mobiusCornerLogNormSq_isSmoothNear_zero_and_eq_zero
  · exact invShiftLogPotential_isSmoothNear_zero_and_eq_zero
  · exact quadraticCornerLogNormSq_isSmoothNear_zero_and_eq_zero

theorem extendByZero_tubeChart_of_mem_tubeDomain (k : Parameters) (hk : TubeAtlas k) (E : TubeFace) (g : ComplexTwoSpace → ℝ) (p : ComplexTwoSpace) (hp : p ∈ tubeDomain k E) :
    BubbleGluing.extendByZero k E g (tubeChart k E p) = g p := by
  have h : ∃ p' ∈ tubeDomain k E, tubeChart k E p' = tubeChart k E p := ⟨p, hp, rfl⟩
  simp only [BubbleGluing.extendByZero, dif_pos h]
  congr 1
  exact (hk.tubesAreOpenCharts E).2.2.1 h.choose_spec.1 hp h.choose_spec.2

end MonopoleEquations.CornerCoordinateChanges
