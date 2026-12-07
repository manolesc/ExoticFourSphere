import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace DeformationKernelSubmodules
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem firstOrderOperator_add_smul {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) {u v : RealFourSpace → W} {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (c : ℝ) :
    covariantFirstOrderOperator e Γ γ (fun y => u y + c • v y) x = covariantFirstOrderOperator e Γ γ u x + c • covariantFirstOrderOperator e Γ γ v x := by
  have hcv : DifferentiableAt ℝ (fun y => c • v y) x := hv.const_smul c
  have h1 : fderiv ℝ (fun y => u y + c • v y) x = fderiv ℝ u x + c • fderiv ℝ v x := by
    rw [fderiv_fun_add hu hcv, fderiv_fun_const_smul hv]
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, h1]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_apply, smul_apply, map_add, map_smul, smul_add]
  abel

theorem firstOrderOperator_zero {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) (x : RealFourSpace) :
    covariantFirstOrderOperator e Γ γ (fun _ => (0 : W)) x = 0 := by
  simp [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]

theorem codiffSelfDualOperator_add_smul {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W)
    {u v : RealFourSpace → CotangentTensor W} {x : RealFourSpace} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (c : ℝ) :
    codiffSelfDualOperator e Γ (fun y => u y + c • v y) x = codiffSelfDualOperator e Γ u x + c • codiffSelfDualOperator e Γ v x :=
  firstOrderOperator_add_smul e (Γ.cotangentTensor e) _ hu hv c

theorem codiffSelfDualOperator_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W)
    (x : RealFourSpace) : codiffSelfDualOperator e Γ (fun _ => (0 : CotangentTensor W)) x = 0 :=
  firstOrderOperator_zero e (Γ.cotangentTensor e) _ x

theorem chiralOperatorAdjoint_zero (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : P.chiralOperatorAdjoint e A (fun _ => (0 : V)) x = 0 := by
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, firstOrderOperator_zero, neg_zero]

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem wordCombination_add_smul (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (γ γ' : StandardInnerSpace p.numWords) (k : ℝ)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) : p.wordCombination M c (γ + k • γ') a x = p.wordCombination M c γ a x + k • p.wordCombination M c γ' a x := by
  simp only [ThickeningChoice.wordCombination, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

theorem wordCombination_zero (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    p.wordCombination M c 0 a x = 0 := by
  simp [ThickeningChoice.wordCombination]

theorem differentiableAt_of_mem_smoothSections {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W}
    {u : 𝒜.LocalFamily W} (hu : u ∈ κ.smoothSections) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    DifferentiableAt ℝ (u a) x :=
  ((hu.1.1 a).differentiableOn (by simp)).differentiableAt ((isOpen_chartTarget a).mem_nhds hx)

theorem add_smul_mem_gaugeDifferentialKernel (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) {α β : AdjointFormsWithParameters 𝒜 r s p.numWords}
    (hα : α ∈ p.gaugeDifferentialKernel M c) (hβ : β ∈ p.gaugeDifferentialKernel M c) (k : ℝ) : α + k • β ∈ p.gaugeDifferentialKernel M c := by
  refine ⟨B.cotangentAdjointCocycle.smoothSections.add_mem hα.1 (B.cotangentAdjointCocycle.smoothSections.smul_mem k hβ.1), fun a x hx => ?_⟩
  show codiffSelfDualOperator (M.frame a) (adjointConnection (c.potential a)) (fun y => α.1 a y + k • β.1 a y) x =
    (p.wordCombination M c (α.2 + k • β.2) a x).snd
  rw [codiffSelfDualOperator_add_smul _ _ (differentiableAt_of_mem_smoothSections hα.1 hx) (differentiableAt_of_mem_smoothSections hβ.1 hx), hα.2 a x hx, hβ.2 a x hx, wordCombination_add_smul]
  rfl

theorem zero_mem_gaugeDifferentialKernel (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) :
    (0 : AdjointFormsWithParameters 𝒜 r s p.numWords) ∈ p.gaugeDifferentialKernel M c := by
  refine ⟨B.cotangentAdjointCocycle.smoothSections.zero_mem, fun a x _ => ?_⟩
  show codiffSelfDualOperator (M.frame a) (adjointConnection (c.potential a)) (fun _ => 0) x = (p.wordCombination M c 0 a x).snd
  rw [codiffSelfDualOperator_zero, wordCombination_zero]; rfl

def thickenedTangentSubmodule (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) : Submodule ℝ (AdjointFormsWithParameters 𝒜 r s p.numWords) where
  carrier := p.gaugeDifferentialKernel M c
  add_mem' := fun {α β} hα hβ => by simpa using add_smul_mem_gaugeDifferentialKernel p M c hα hβ 1
  zero_mem' := zero_mem_gaugeDifferentialKernel p M c
  smul_mem' := fun k β hβ => by simpa using add_smul_mem_gaugeDifferentialKernel p M c (zero_mem_gaugeDifferentialKernel p M c) hβ k

theorem span_gaugeDifferentialKernel (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) :
    Submodule.span ℝ (p.gaugeDifferentialKernel M c) = thickenedTangentSubmodule p M c :=
  Submodule.span_eq (thickenedTangentSubmodule p M c)

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem integrable_norm_add_smul_sq {u w : RealFourSpace → W} (hu : Continuous u) (hw : Continuous w)
    (hu2 : Integrable fun y => ‖u y‖ ^ 2) (hw2 : Integrable fun y => ‖w y‖ ^ 2) (k : ℝ) :
    Integrable fun y => ‖u y + k • w y‖ ^ 2 := by
  refine Integrable.mono' ((hu2.const_mul 2).add (hw2.const_mul (2 * k ^ 2)))
    ((hu.add (hw.const_smul k)).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h := norm_add_le (u y) (k • w y)
  rw [norm_smul, Real.norm_eq_abs] at h
  have h2 : ‖u y + k • w y‖ ^ 2 ≤ (‖u y‖ + |k| * ‖w y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  have hk : |k| ^ 2 = k ^ 2 := sq_abs k
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖u y‖ - |k| * ‖w y‖), norm_nonneg (w y)]

theorem integrable_inner {u w : RealFourSpace → W} (hu : Continuous u) (hw : Continuous w)
    (hu2 : Integrable fun y => ‖u y‖ ^ 2) (hw2 : Integrable fun y => ‖w y‖ ^ 2) :
    Integrable fun y => ⟪u y, w y⟫ := by
  refine Integrable.mono' (hu2.add hw2) (hu.inner hw).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]
  have h := abs_real_inner_le_norm (u y) (w y)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖u y‖ - ‖w y‖), norm_nonneg (u y), norm_nonneg (w y)]

def smoothSqIntegrable : Set (RealFourSpace → W) := {u | ContDiff ℝ ∞ u ∧ Integrable fun y => ‖u y‖ ^ 2}

theorem add_smul_mem_smoothSqIntegrable {u w : RealFourSpace → W} (hu : u ∈ smoothSqIntegrable) (hw : w ∈ smoothSqIntegrable) (k : ℝ) :
    (fun y => u y + k • w y) ∈ (smoothSqIntegrable : Set (RealFourSpace → W)) :=
  ⟨hu.1.add (hw.1.const_smul k), integrable_norm_add_smul_sq hu.1.continuous hw.1.continuous hu.2 hw.2 k⟩

theorem integral_inner_add_smul_left {u w z : RealFourSpace → W} (hu : u ∈ smoothSqIntegrable) (hw : w ∈ smoothSqIntegrable) (hz : z ∈ smoothSqIntegrable) (k : ℝ) :
    (∫ y, ⟪(u + k • w) y, z y⟫) = (∫ y, ⟪u y, z y⟫) + k * ∫ y, ⟪w y, z y⟫ := by
  simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, real_inner_smul_left]
  rw [integral_add (integrable_inner hu.1.continuous hz.1.continuous hu.2 hz.2)
    ((integrable_inner hw.1.continuous hz.1.continuous hw.2 hz.2).const_mul k), integral_const_mul]

theorem integral_inner_self_nonneg_and_eq_zero {u : RealFourSpace → W} (hu : u ∈ smoothSqIntegrable) :
    0 ≤ (∫ y, ⟪u y, u y⟫) ∧ ((∫ y, ⟪u y, u y⟫) = 0 → u = 0) := by
  have hnn : 0 ≤ fun y => ⟪u y, u y⟫ := fun y => real_inner_self_nonneg
  refine ⟨integral_nonneg hnn, fun h => ?_⟩
  have hae := (integral_eq_zero_iff_of_nonneg hnn (integrable_inner hu.1.continuous hu.1.continuous hu.2 hu.2)).1 h
  have heq := (Continuous.ae_eq_iff_eq volume (hu.1.continuous.inner hu.1.continuous)
    continuous_const).1 hae
  funext y
  exact inner_self_eq_zero.1 (congrFun heq y)
end

theorem codiffSelfDualL2Kernel_subset_smoothSqIntegrable (v : TwoChartConnection r s) : v.codiffSelfDualL2Kernel ⊆ (smoothSqIntegrable : Set (RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s))) := fun _ h => ⟨h.1, h.2.2⟩

theorem add_smul_mem_codiffSelfDualL2Kernel (v : TwoChartConnection r s) {u w : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)} (hu : u ∈ v.codiffSelfDualL2Kernel) (hw : w ∈ v.codiffSelfDualL2Kernel) (k : ℝ) :
    u + k • w ∈ v.codiffSelfDualL2Kernel := by
  refine ⟨hu.1.add (hw.1.const_smul k), fun y => ?_, (add_smul_mem_smoothSqIntegrable (codiffSelfDualL2Kernel_subset_smoothSqIntegrable v hu) (codiffSelfDualL2Kernel_subset_smoothSqIntegrable v hw) k).2⟩
  show codiffSelfDualOperator Frame.flat (adjointConnection v.potential) (fun y => u y + k • w y) y = 0
  rw [codiffSelfDualOperator_add_smul _ _ ((hu.1.differentiable (by simp)) y) ((hw.1.differentiable (by simp)) y),
    hu.2.1 y, hw.2.1 y, smul_zero, add_zero]

theorem zero_mem_codiffSelfDualL2Kernel (v : TwoChartConnection r s) : (0 : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) ∈ v.codiffSelfDualL2Kernel :=
  ⟨contDiff_const, fun y => codiffSelfDualOperator_zero _ _ y, by simp⟩

def oneFormKernelSubmodule (v : TwoChartConnection r s) : Submodule ℝ (RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) where
  carrier := v.codiffSelfDualL2Kernel
  add_mem' := fun {α β} hα hβ => by simpa using add_smul_mem_codiffSelfDualL2Kernel v hα hβ 1
  zero_mem' := zero_mem_codiffSelfDualL2Kernel v
  smul_mem' := fun k β hβ => by simpa using add_smul_mem_codiffSelfDualL2Kernel v (zero_mem_codiffSelfDualL2Kernel v) hβ k

theorem span_codiffSelfDualL2Kernel (v : TwoChartConnection r s) : Submodule.span ℝ v.codiffSelfDualL2Kernel = oneFormKernelSubmodule v := Submodule.span_eq (oneFormKernelSubmodule v)

end DeformationKernelSubmodules
end MonopoleEquations
