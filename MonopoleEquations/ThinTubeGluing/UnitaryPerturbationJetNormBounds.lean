import MonopoleEquations.ThinTubeGluing.SmallUnitaryPerturbationLinearization
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations.UnitaryPerturbationJetBounds
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

theorem contDiff_pullback [hC : Fact CoverCoordinateDeckProperties] {z : ℂ → FieldSpace} (hz : ContDiff ℝ ∞ z) : ContDiff ℝ ∞ (pullback z) := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := hC.out
  exact hz.comp h9

theorem deformationOperator_eq_sub_fderiv (e : Frame) (N : RealFourSpace → MatterSpace → EquationSpace) (c w : RealFourSpace → FieldSpace) (x : RealFourSpace) :
    deformationOperator e N c w x = deformationOperator e 0 c w x - equationInclusion (fderiv ℝ (N x) (c x).snd (w x).snd) := by
  have h0 : fderiv ℝ ((0 : RealFourSpace → MatterSpace → EquationSpace) x) (c x).snd = 0 := by simp
  refine withLp_prod_ext (withLp_prod_ext ?_ ?_) ?_
  · show balancedGaugeCondition e c w x = balancedGaugeCondition e c w x - 0; rw [sub_zero]
  · show (periodicLinearizedEquations e N c w x).fst = (periodicLinearizedEquations e 0 c w x).fst - (fderiv ℝ (N x) (c x).snd (w x).snd).fst
    simp only [periodicLinearizedEquations, h0, ContinuousLinearMap.zero_apply, sub_zero, WithLp.sub_fst]
  · show (periodicLinearizedEquations e N c w x).snd = (periodicLinearizedEquations e 0 c w x).snd - (fderiv ℝ (N x) (c x).snd (w x).snd).snd
    simp only [periodicLinearizedEquations, h0, ContinuousLinearMap.zero_apply, sub_zero, WithLp.sub_snd]

theorem exists_deformationOperator_eq_symbolFrameOperator [hO : Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] {Z : RealFourSpace → FieldSpace} (hZ : ContDiff ℝ ∞ Z)
    {N₀ : RealFourSpace → MatterSpace → EquationSpace} (hN : ContDiff ℝ ∞ fun p : RealFourSpace × MatterSpace => N₀ p.1 p.2) :
    ∃ b0 : RealFourSpace → FieldSpace →L[ℝ] DeformationTarget, ContDiff ℝ ∞ b0 ∧
      ∀ (w : RealFourSpace → FieldSpace) x, DifferentiableAt ℝ w x → deformationOperator branchedCoverMetric.orthonormalFrame N₀ Z w x = symbolFrameOperator branchedCoverMetric.orthonormalFrame deformationSymbol b0 w x := by
  have h0 : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => (0 : RealFourSpace → MatterSpace → EquationSpace) p.1 p.2) (univ ×ˢ univ) := by
    simpa using (contDiffOn_const (c := (0 : EquationSpace)) (s := (univ : Set (RealFourSpace × MatterSpace))))
  obtain ⟨⟨b, hb, hbT⟩, -⟩ := hO.out.2 branchedCoverMetric.orthonormalFrame univ 0 Z isSmoothOn_univ_orthonormalFrame h0 hZ.contDiffOn
    (fun x _ g _ v => by simp)
  have hD : ContDiff ℝ ∞ fun x => fderiv ℝ (N₀ x) (Z x).snd :=
    ContDiff.fderiv (f := N₀) (g := fun x => (Z x).snd) hN ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp hZ) (by simp)
  refine ⟨fun x => b x - equationInclusion ∘L (fderiv ℝ (N₀ x) (Z x).snd ∘L orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace), ?_, ?_⟩
  · exact (contDiffOn_univ.1 hb).sub (contDiff_const.clm_comp (hD.clm_comp contDiff_const))
  · intro w x hw
    rw [deformationOperator_eq_sub_fderiv, hbT w x (mem_univ x) hw]
    simp only [symbolFrameOperator, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
    rw [add_sub_assoc]
    rfl

theorem integralJetNormSq_le_potentialPart_add_spinorPart {U K : Set RealFourSpace} (hU : IsOpen U) {v : RealFourSpace → FieldSpace} (hv : ContDiffOn ℝ ∞ v U) (hK : IsCompact K)
    (hKU : K ⊆ U) (k : ℕ) : integralJetNormSq K k v ≤ 2 * integralJetNormSq K k (potentialPart v) + 2 * integralJetNormSq K k (spinorPart v) := by
  have hA : ContDiffOn ℝ ∞ (potentialPart v) U := (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hv
  have hP : ContDiffOn ℝ ∞ (spinorPart v) U := (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hv
  have e : v = fun x => connectionInclusion (potentialPart v x) + matterInclusion (spinorPart v x) := funext fun x => eq_connectionInclusion_fst_add_matterInclusion_snd (v x)
  have h1 := integralJetNormSq_add_le hU (connectionInclusion.contDiff.comp_contDiffOn hA) (matterInclusion.contDiff.comp_contDiffOn hP) hK hKU k
  have h2 := integralJetNormSq_comp_clm_le connectionInclusion hU hA hK hKU k
  have h3 := integralJetNormSq_comp_clm_le matterInclusion hU hP hK hKU k
  have n1 : ‖connectionInclusion‖ ^ 2 ≤ 1 := by nlinarith [norm_connectionInclusion_le_one, norm_nonneg connectionInclusion]
  have n2 : ‖matterInclusion‖ ^ 2 ≤ 1 := by nlinarith [norm_matterInclusion_le_one, norm_nonneg matterInclusion]
  have f1 := integralJetNormSq_nonneg K k (potentialPart v)
  have f2 := integralJetNormSq_nonneg K k (spinorPart v)
  have e' : integralJetNormSq K k v = integralJetNormSq K k (fun x => connectionInclusion (potentialPart v x) + matterInclusion (spinorPart v x)) := congrArg (integralJetNormSq K k) e
  rw [e']
  calc integralJetNormSq K k (fun x => connectionInclusion (potentialPart v x) + matterInclusion (spinorPart v x))
      ≤ 2 * integralJetNormSq K k (fun x => connectionInclusion (potentialPart v x)) + 2 * integralJetNormSq K k (fun x => matterInclusion (spinorPart v x)) := h1
    _ ≤ 2 * (‖connectionInclusion‖ ^ 2 * integralJetNormSq K k (potentialPart v)) + 2 * (‖matterInclusion‖ ^ 2 * integralJetNormSq K k (spinorPart v)) := by gcongr
    _ ≤ 2 * integralJetNormSq K k (potentialPart v) + 2 * integralJetNormSq K k (spinorPart v) := by nlinarith

theorem integralJetNormSq_le_two_mul_mixedIntegralJetNormSq {U K : Set RealFourSpace} (hU : IsOpen U) {v : RealFourSpace → FieldSpace} (hv : ContDiffOn ℝ ∞ v U) (hK : IsCompact K)
    (hKU : K ⊆ U) : integralJetNormSq K 8 v ≤ 2 * mixedIntegralJetNormSq K 8 v := by
  have := integralJetNormSq_le_potentialPart_add_spinorPart hU hv hK hKU 8
  have := integralJetNormSq_mono_order hU ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hv) hK hKU (show 8 ≤ 8 + 1 by norm_num)
  unfold mixedIntegralJetNormSq
  have : integralJetNormSq K 8 (spinorPart v) ≤ integralJetNormSq K (8 + 1) (spinorPart v) := this
  linarith

theorem iteratedFDerivNormLeUpTo_spinorPart {c : RealFourSpace → FieldSpace} {x : RealFourSpace} (hc : ContDiffAt ℝ ∞ c x) {n : ℕ} {a : ℝ} (h : IteratedFDerivNormLeUpTo c x n a) :
    IteratedFDerivNormLeUpTo (spinorPart c) x n a := by
  have := iteratedFDerivNormLeUpTo_continuousLinearMap_comp (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace) hc h
  exact this.mono le_rfl (by nlinarith [norm_orthogonalSumSnd_le_one (α := CotangentTensor GaugeAlgebra) (β := MatterSpace), h.nonneg, norm_nonneg (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace)])

end MonopoleEquations.UnitaryPerturbationJetBounds
