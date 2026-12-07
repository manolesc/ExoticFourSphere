import MonopoleEquations.ConnectionsAndCurvature.InterpolatedMetric
open scoped RealInnerProductSpace ContDiff Manifold Topology
open Set
noncomputable section
namespace MonopoleEquations
open MetricInterpolationPath

theorem metricJoinedToAnyMetric_of_existsSmoothInvSqrt [Fact ExistsSmoothInvSqrt] : MetricJoinedToAnyMetric := by
  intro X _ _ _ _ _ r s V _ _ P 𝒜 𝒜' B M G'
  have hβ : ∀ τ, Real.smoothTransition τ ∈ Icc (0 : ℝ) 1 :=
    fun τ => ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  let N : ℝ → CompatibleMetric B := fun τ => interpolatedMetric M G' ⟨_, hβ τ⟩
  have hN1 : N 1 = interpolatedMetric M G' ⟨1, zero_le_one, le_rfl⟩ := by
    simp only [N]; congr 1; exact Subtype.ext Real.smoothTransition.one
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · intro a
    have hS := contDiffOn_pulledMetricOperator M.frame G' (M.frame_isSmoothOn a)
    have hβs : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => Real.smoothTransition z.1) (univ ×ˢ 𝒜.chartTarget a) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => z.2) (univ ×ˢ 𝒜.chartTarget a) := contDiff_snd.contDiffOn
    have hmap : MapsTo (fun z : ℝ × RealFourSpace => z.2) (univ ×ˢ 𝒜.chartTarget a) (𝒜.chartTarget a) := fun z hz => hz.2
    have hSt' : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (1 - Real.smoothTransition z.1) •
        (1 : RealFourSpace →L[ℝ] RealFourSpace) + Real.smoothTransition z.1 • pulledMetricOperator M.frame G' a z.2) (univ ×ˢ 𝒜.chartTarget a) :=
      ((contDiffOn_const.sub hβs).smul contDiffOn_const).add (hβs.smul (hS.comp h2 hmap))
    have hSt : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => interpolatedOperator M G' (Real.smoothTransition z.1) a z.2)
        (univ ×ˢ 𝒜.chartTarget a) := hSt'
    have hq : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => invSqrt (interpolatedOperator M G' (Real.smoothTransition z.1) a z.2))
        (univ ×ˢ 𝒜.chartTarget a) := invSqrt_spec.1.comp hSt fun z hz => interpolatedOperator_mem_posDefOperators M G' (hβ z.1) hz.2
    have he : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => M.frame a z.2) (univ ×ˢ 𝒜.chartTarget a) :=
      (M.frame_isSmoothOn a).contDiffOn.comp h2 hmap
    have h3 : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace =>
        M.frame a z.2 ∘L invSqrt (interpolatedOperator M G' (Real.smoothTransition z.1) a z.2)) (univ ×ˢ 𝒜.chartTarget a) :=
      he.clm_comp hq
    exact h3
  · intro τ hτ a x _
    show M.frame a x ∘L invSqrt (interpolatedOperator M G' (Real.smoothTransition τ) a x) = M.frame a x
    rw [Real.smoothTransition.zero_of_nonpos hτ]
    have h1 : interpolatedOperator M G' 0 a x = 1 := by simp [interpolatedOperator]
    rw [h1, invSqrt_spec.2.1]
    ext v; simp
  · intro τ hτ
    simp only [N]; congr 1
    exact Subtype.ext (by simp only [Real.smoothTransition.one_of_one_le hτ,
      Real.smoothTransition.one])
  · rw [hN1]; exact metricInner_interpolatedMetric_one M G'

instance instFactMetricJoinedToAnyMetric [Fact ExistsSmoothInvSqrt] : Fact MetricJoinedToAnyMetric := ⟨metricJoinedToAnyMetric_of_existsSmoothInvSqrt⟩

end MonopoleEquations
