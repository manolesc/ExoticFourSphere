import MonopoleEquations.NeckSplicingLimits.DeformationKernelSubmodules
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace DeformationKernelSubmodules
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem isContinuous_const_mul {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (k : ℝ) : 𝒜.IsContinuous fun a x => k * f a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx], fun a => (hf.2 a).const_smul k⟩

section
variable [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {N : ℕ}

theorem adjointFormParameterInner_comm (α β : AdjointFormsWithParameters 𝒜 r s N) : ThickeningChoice.adjointFormParameterInner M α β = ThickeningChoice.adjointFormParameterInner M β α := by
  simp only [ThickeningChoice.adjointFormParameterInner, real_inner_comm]

theorem adjointFormParameterInner_add_smul_left (hMA : M.frameGeometry.IntegralProperties) (hCA : TransitionCocycle.SmoothSectionCalculus M.frameGeometry B.cotangentAdjointCocycle B.cotangentAdjointCocycle) (hv : B.cotangentAdjointCocycle.IsOrthogonalCocycle)
    {α β γ : AdjointFormsWithParameters 𝒜 r s N} (hα : α.1 ∈ B.cotangentAdjointCocycle.smoothSections) (hβ : β.1 ∈ B.cotangentAdjointCocycle.smoothSections) (hγ : γ.1 ∈ B.cotangentAdjointCocycle.smoothSections) (k : ℝ) :
    ThickeningChoice.adjointFormParameterInner M (α + k • β) γ = ThickeningChoice.adjointFormParameterInner M α γ + k * ThickeningChoice.adjointFormParameterInner M β γ := by
  have h1 := (hCA.isSmooth_inner hv hα.1 hγ.1).1
  have h2 := isContinuous_const_mul (hCA.isSmooth_inner hv hβ.1 hγ.1).1 k
  have hf : (fun a x => ⟪(α + k • β).1 a x, γ.1 a x⟫) =
      fun a x => ⟪α.1 a x, γ.1 a x⟫ + k * ⟪β.1 a x, γ.1 a x⟫ := by
    funext a x; simp [inner_add_left, real_inner_smul_left]
  unfold ThickeningChoice.adjointFormParameterInner
  rw [hf, hMA.integral_add h1 h2, hMA.integral_const_mul]
  simp only [Prod.snd_add, Prod.smul_snd, inner_add_left, real_inner_smul_left]
  ring

theorem adjointFormParameterInner_self_nonneg_and_eq_zero (hMA : M.frameGeometry.IntegralProperties) (hCA : TransitionCocycle.SmoothSectionCalculus M.frameGeometry B.cotangentAdjointCocycle B.cotangentAdjointCocycle) (hv : B.cotangentAdjointCocycle.IsOrthogonalCocycle)
    {α : AdjointFormsWithParameters 𝒜 r s N} (hα : α.1 ∈ B.cotangentAdjointCocycle.smoothSections) :
    0 ≤ ThickeningChoice.adjointFormParameterInner M α α ∧ (ThickeningChoice.adjointFormParameterInner M α α = 0 → α = 0) := by
  have h0 : 0 ≤ M.frameGeometry.integral fun a x => ⟪α.1 a x, α.1 a x⟫ :=
    hMA.integral_nonneg fun a x _ => real_inner_self_nonneg
  have h2 : 0 ≤ ⟪α.2, α.2⟫ := real_inner_self_nonneg
  refine ⟨by unfold ThickeningChoice.adjointFormParameterInner; linarith, fun h => ?_⟩
  unfold ThickeningChoice.adjointFormParameterInner at h
  have hi : M.frameGeometry.integral (fun a x => ⟪α.1 a x, α.1 a x⟫) ≤ 0 := by linarith
  have hz := hMA.eq_zero_of_integral_nonpos (hCA.isSmooth_inner hv hα.1 hα.1).1 (fun a x _ => real_inner_self_nonneg) hi
  have h3 : ⟪α.2, α.2⟫ = 0 := by linarith
  refine Prod.ext (funext fun a => funext fun x => ?_) (inner_self_eq_zero.1 h3)
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact inner_self_eq_zero.1 (hz a x hx)
  · exact hα.2 a x hx

theorem adjointFormParameterInner_comm_add_smul_of_mem_span (hMA : M.frameGeometry.IntegralProperties) (hCA : TransitionCocycle.SmoothSectionCalculus M.frameGeometry B.cotangentAdjointCocycle B.cotangentAdjointCocycle) (hv : B.cotangentAdjointCocycle.IsOrthogonalCocycle)
    (p : ThickeningChoice 𝒜 r s V) (c : Configuration 𝒜 r s V) :
    ∀ u ∈ Submodule.span ℝ (p.gaugeDifferentialKernel M c), ∀ v ∈ Submodule.span ℝ (p.gaugeDifferentialKernel M c),
      ThickeningChoice.adjointFormParameterInner M u v = ThickeningChoice.adjointFormParameterInner M v u ∧ ∀ w ∈ Submodule.span ℝ (p.gaugeDifferentialKernel M c), ∀ k : ℝ,
        ThickeningChoice.adjointFormParameterInner M (u + k • v) w = ThickeningChoice.adjointFormParameterInner M u w + k * ThickeningChoice.adjointFormParameterInner M v w := by
  intro u hu v hv'
  rw [span_gaugeDifferentialKernel] at hu hv'
  refine ⟨adjointFormParameterInner_comm M u v, fun w hw k => ?_⟩
  rw [span_gaugeDifferentialKernel] at hw
  exact adjointFormParameterInner_add_smul_left M hMA hCA hv hu.1 hv'.1 hw.1 k

theorem adjointFormParameterInner_self_nonneg_of_mem_span (hMA : M.frameGeometry.IntegralProperties) (hCA : TransitionCocycle.SmoothSectionCalculus M.frameGeometry B.cotangentAdjointCocycle B.cotangentAdjointCocycle) (hv : B.cotangentAdjointCocycle.IsOrthogonalCocycle)
    (p : ThickeningChoice 𝒜 r s V) (c : Configuration 𝒜 r s V) :
    ∀ u ∈ Submodule.span ℝ (p.gaugeDifferentialKernel M c), 0 ≤ ThickeningChoice.adjointFormParameterInner M u u ∧ (ThickeningChoice.adjointFormParameterInner M u u = 0 → u = 0) := by
  intro u hu
  rw [span_gaugeDifferentialKernel] at hu
  exact adjointFormParameterInner_self_nonneg_and_eq_zero M hMA hCA hv hu.1

theorem integral_zero (hMA : M.frameGeometry.IntegralProperties) : M.frameGeometry.integral (fun _ _ => (0 : ℝ)) = 0 := by
  simpa using hMA.integral_const_mul 0 (fun _ _ => (0 : ℝ))

theorem adjointFormParameterInner_zero_left (hMA : M.frameGeometry.IntegralProperties) (α : AdjointFormsWithParameters 𝒜 r s N) : ThickeningChoice.adjointFormParameterInner M 0 α = 0 := by
  simp only [ThickeningChoice.adjointFormParameterInner, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, inner_zero_left, integral_zero M hMA,
    add_zero]

theorem adjointFormParameterInner_zero_right (hMA : M.frameGeometry.IntegralProperties) (α : AdjointFormsWithParameters 𝒜 r s N) : ThickeningChoice.adjointFormParameterInner M α 0 = 0 := by
  rw [adjointFormParameterInner_comm, adjointFormParameterInner_zero_left M hMA]
end

def embedAdjointForms {N : ℕ} (α : AdjointFormsWithParameters 𝒜 r s N) : ThickenedDeformationTargetSpace 𝒜 r s V N := (fun a x => orthogonalSumMk (0 : V) (α.1 a x), 0, α.2)

def embedFibre (u : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) : RealFourSpace → DeformationTargetFiber r s V := fun y => orthogonalSumMk (0 : V) (u y)

section
variable [MeasurableSpace X] (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V)

theorem formBlockInner_embedAdjointForms (α β : AdjointFormsWithParameters 𝒜 r s p.numWords) : M.formBlockInner (embedAdjointForms (V := V) α) (embedAdjointForms β) = ThickeningChoice.adjointFormParameterInner M α β := rfl

theorem embedAdjointForms_mem_thickenedAdjointKernel (hD : ∀ u : 𝒜.LocalFamily (DeformationTargetFiber r s V), B.negativeFieldCocycle.IsSmoothSection u ↔
      B.negativeActionCocycle.IsSmoothSection (fun a x => (u a x).fst) ∧ B.cotangentAdjointCocycle.IsSmoothSection fun a x => (u a x).snd)
    {α : AdjointFormsWithParameters 𝒜 r s p.numWords} (hα : α ∈ p.gaugeDifferentialKernel M c) : embedAdjointForms (V := V) α ∈ p.thickenedAdjointKernel M c := by
  refine ⟨⟨(hD _).2 ⟨⟨fun a => contDiffOn_const, fun a b x _ => by
    show (0 : V) = B.negativeActionCocycle a b x 0; simp⟩, hα.1.1⟩, fun a x hx => ?_⟩,
    fun a x hx => ?_⟩
  · show orthogonalSumMk (0 : V) (α.1 a x) = 0
    rw [hα.1.2 a x hx]; rfl
  · show orthogonalSumMk (P.chiralOperatorAdjoint (M.frame a) (c.potential a) (fun _ => 0) x) (codiffSelfDualOperator (M.frame a) (adjointConnection (c.potential a)) (α.1 a) x) -
      orthogonalSumMk (p.wordCombination M c 0 a x).fst (p.wordCombination M c α.2 a x).snd = 0
    rw [chiralOperatorAdjoint_zero, wordCombination_zero, hα.2 a x hx]
    exact sub_self _

theorem snd_mem_gaugeDifferentialKernel_of_mem_thickenedAdjointKernel (hD : ∀ u : 𝒜.LocalFamily (DeformationTargetFiber r s V), B.negativeFieldCocycle.IsSmoothSection u ↔
      B.negativeActionCocycle.IsSmoothSection (fun a x => (u a x).fst) ∧ B.cotangentAdjointCocycle.IsSmoothSection fun a x => (u a x).snd)
    {ϖ : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords} (hϖ : ϖ ∈ p.thickenedAdjointKernel M c) :
    ((fun a x => (ϖ.1 a x).snd, ϖ.2.2) : AdjointFormsWithParameters 𝒜 r s p.numWords) ∈ p.gaugeDifferentialKernel M c := by
  refine ⟨⟨((hD _).1 hϖ.1.1).2, fun a x hx => ?_⟩, fun a x hx => ?_⟩
  · show (ϖ.1 a x).snd = 0
    rw [hϖ.1.2 a x hx]; rfl
  · have h := sub_eq_zero.1 (hϖ.2 a x hx)
    exact congrArg (fun w : DeformationDomainFiber r s V => w.snd) h

theorem formBlockInner_eq_adjointFormParameterInner_snd (ϖ ϖ' : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords) :
    M.formBlockInner ϖ ϖ' = ThickeningChoice.adjointFormParameterInner M ((fun a x => (ϖ.1 a x).snd, ϖ.2.2) : AdjointFormsWithParameters 𝒜 r s p.numWords)
      (fun a x => (ϖ'.1 a x).snd, ϖ'.2.2) := rfl
end

theorem embedFibre_mem_l2AdjointKernel (v : TwoChartConnection r s) {u : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)} (hu : u ∈ v.codiffSelfDualL2Kernel) : embedFibre (V := V) u ∈ v.l2AdjointKernel P := by
  refine ⟨WithLp.contDiff_toLp.comp (contDiff_const.prodMk hu.1), fun y => ?_, ?_⟩
  · show orthogonalSumMk (P.chiralOperatorAdjoint Frame.flat v.potential (fun _ => 0) y) (codiffSelfDualOperator Frame.flat (adjointConnection v.potential) u y) = 0
    rw [chiralOperatorAdjoint_zero, hu.2.1 y]; rfl
  · simpa [embedFibre, orthogonalSumMk, WithLp.norm_toLp_snd] using hu.2.2

end DeformationKernelSubmodules
end MonopoleEquations
