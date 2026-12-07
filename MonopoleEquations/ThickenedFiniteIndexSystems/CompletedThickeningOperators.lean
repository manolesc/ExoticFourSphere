import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedThickeningLevelExtension
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace CompletedThickeningFiniteIndex

section
variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}
  (Θ : ThickeningData SX SY SA SW SP N) (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (k : ℕ)

def finiteRankOperatorPart (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) : Θ.ExtendedLevel k →L[ℝ] Θ.targetScale.CompletedLevel k :=
  ∑ i, ((EuclideanSpace.proj i).comp ((ContinuousLinearMap.fst ℝ (RealCoordinateSpace N) (RealCoordinateSpace N)).comp
    (ContinuousLinearMap.snd ℝ (Θ.sectionScale.CompletedLevel (k + 1)) (RealCoordinateSpace N × RealCoordinateSpace N)))).smulRight
    (Θ.targetScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension Θ.targetScale (k + 1) (Θ.thickeningSection i) t x))

def completedKernelOperator (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) : Θ.ExtendedLevel k →L[ℝ] Θ.targetScale.CompletedLevel k :=
  (Θ.operator.completedOperator 𝒮.configScale Θ.sectionScale Θ.targetScale (k + 1) k t x).comp (ContinuousLinearMap.fst ℝ _ _) - finiteRankOperatorPart Θ 𝒮 k t x

theorem completedKernelOperator_apply (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) (ξ : Θ.ExtendedLevel k) : completedKernelOperator Θ 𝒮 k t x ξ =
    Θ.operator.completedOperator 𝒮.configScale Θ.sectionScale Θ.targetScale (k + 1) k t x ξ.1 -
    ∑ i, ξ.2.1 i • Θ.targetScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension Θ.targetScale (k + 1) (Θ.thickeningSection i) t x) := by
  simp [completedKernelOperator, finiteRankOperatorPart]

def finiteRankEvaluationPart (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) : Θ.ExtendedLevel k →L[ℝ] 𝒮.equationScale.CompletedLevel k :=
  ∑ i, ((EuclideanSpace.proj i).comp ((ContinuousLinearMap.snd ℝ (RealCoordinateSpace N) (RealCoordinateSpace N)).comp
    (ContinuousLinearMap.snd ℝ (Θ.sectionScale.CompletedLevel (k + 1)) (RealCoordinateSpace N × RealCoordinateSpace N)))).smulRight
    (𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) (Θ.thickeningEquationSection i) t x))

def completedEvaluation (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) : Θ.ExtendedLevel k →L[ℝ] 𝒮.equationScale.CompletedLevel k :=
  (Θ.sectionScale.continuousExtension 𝒮.equationScale (k + 1) k Θ.sectionInclusion).comp (ContinuousLinearMap.fst ℝ _ _) + finiteRankEvaluationPart Θ 𝒮 k t x

theorem completedEvaluation_apply (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) (ξ : Θ.ExtendedLevel k) : completedEvaluation Θ 𝒮 k t x ξ =
    Θ.sectionScale.continuousExtension 𝒮.equationScale (k + 1) k Θ.sectionInclusion ξ.1 +
    ∑ i, ξ.2.2 i • 𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) (Θ.thickeningEquationSection i) t x) := by
  simp [completedEvaluation, finiteRankEvaluationPart]

def innerProductFinitePart : Θ.ExtendedLevel k →L[ℝ] Θ.ExtendedLevel k →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp ((ContinuousLinearMap.fst ℝ (RealCoordinateSpace N) (RealCoordinateSpace N)).comp (ContinuousLinearMap.snd ℝ _ _))
      ((ContinuousLinearMap.fst ℝ (RealCoordinateSpace N) (RealCoordinateSpace N)).comp (ContinuousLinearMap.snd ℝ _ _)) +
    (innerSL ℝ).bilinearComp ((ContinuousLinearMap.snd ℝ (RealCoordinateSpace N) (RealCoordinateSpace N)).comp (ContinuousLinearMap.snd ℝ _ _))
      ((ContinuousLinearMap.snd ℝ (RealCoordinateSpace N) (RealCoordinateSpace N)).comp (ContinuousLinearMap.snd ℝ _ _))

def completedInnerProduct (t : ℝ) : Θ.ExtendedLevel k →L[ℝ] Θ.ExtendedLevel k →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp ((Θ.sectionScale.continuousExtension Θ.sectionScale (k + 1) 0 (Θ.weight t)).comp (ContinuousLinearMap.fst ℝ _ _))
      ((Θ.sectionScale.inclusion (k + 1) 0).comp (ContinuousLinearMap.fst ℝ _ _)) + innerProductFinitePart Θ k

theorem completedInnerProduct_apply (t : ℝ) (ξ ξ' : Θ.ExtendedLevel k) : completedInnerProduct Θ k t ξ ξ' =
    ⟪Θ.sectionScale.continuousExtension Θ.sectionScale (k + 1) 0 (Θ.weight t) ξ.1, Θ.sectionScale.inclusion (k + 1) 0 ξ'.1⟫ +
    ⟪ξ.2.1, ξ'.2.1⟫ + ⟪ξ.2.2, ξ'.2.2⟫ := by
  simp [completedInnerProduct, innerProductFinitePart, add_assoc]
end

section
variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}
  {Θ : ThickeningData SX SY SA SW SP N} {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {k : ℕ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}
  {O₀ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))} {ε : ℝ} {r : ℕ}
  {T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)}
  (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T)
include hT

theorem kernelOperator_eq_completedKernelOperator : T.kernelOperator = completedKernelOperator Θ 𝒮 k := by
  funext t x; refine ContinuousLinearMap.ext fun ξ => ?_; rw [hT.kernelOperator_eq, completedKernelOperator_apply]
theorem perturbation_eq_completedEvaluation : T.perturbation = completedEvaluation Θ 𝒮 k := by
  funext t x; refine ContinuousLinearMap.ext fun ξ => ?_; rw [hT.perturbation_eq, completedEvaluation_apply]
theorem innerProduct_eq_completedInnerProduct : T.innerProduct = completedInnerProduct Θ k := by
  funext t
  refine ContinuousLinearMap.ext fun ξ => ContinuousLinearMap.ext fun ξ' => ?_
  rw [hT.innerProduct_eq, completedInnerProduct_apply]
end

lemma isSmoothExtension_smoothExtension [hL : Fact SmoothLiftCalculus] {SX S : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup S]
    [Module ℝ S] (σX : InnerProductScale SX) (σ : InnerProductScale S) (F : ℝ → SX → S) (hF : σX.ExtendsSmoothly σ F) (m : ℕ)
    (hm : 8 ≤ m) : σX.IsSmoothExtension σ m F (σX.smoothExtension σ m F) :=
  (((Fact.out : SmoothLiftCalculus) SX σX S σ S σ S σ).1 F hF m hm).1

lemma contDiff_flip {E F G' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {f : ℝ → E →L[ℝ] F →L[ℝ] G'}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun t => (f t).flip :=
  (ContinuousLinearMap.flipₗᵢ ℝ E F G').contDiff.comp hf

section
variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}
  (Θ : ThickeningData SX SY SA SW SP N) (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (k : ℕ) [Fact SmoothLiftCalculus] [Fact ContinuousExtensionProperties]

theorem contDiff_finiteRankOperatorPart (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) :
    ContDiff ℝ ∞ fun z : ℝ × 𝒮.configScale.CompletedLevel (k + 1) => finiteRankOperatorPart Θ 𝒮 k z.1 z.2 := by
  unfold finiteRankOperatorPart
  refine ContDiff.sum fun i _ => ContDiff.smulRight contDiff_const ?_
  exact (Θ.targetScale.inclusion (k + 1) k).contDiff.comp
    (isSmoothExtension_smoothExtension 𝒮.configScale Θ.targetScale (Θ.thickeningSection i) (hΘ.correction_lifts i).1 (k + 1) (by omega)).1

theorem contDiff_finiteRankEvaluationPart (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) :
    ContDiff ℝ ∞ fun z : ℝ × 𝒮.configScale.CompletedLevel (k + 1) => finiteRankEvaluationPart Θ 𝒮 k z.1 z.2 := by
  unfold finiteRankEvaluationPart
  refine ContDiff.sum fun i _ => ContDiff.smulRight contDiff_const ?_
  exact (𝒮.equationScale.inclusion (k + 1) k).contDiff.comp
    (isSmoothExtension_smoothExtension 𝒮.configScale 𝒮.equationScale (Θ.thickeningEquationSection i) (hΘ.correction_lifts i).2 (k + 1) (by omega)).1

theorem contDiff_completedKernelOperator (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) :
    ContDiff ℝ ∞ fun z : ℝ × 𝒮.configScale.CompletedLevel (k + 1) => completedKernelOperator Θ 𝒮 k z.1 z.2 := by
  unfold completedKernelOperator AffineFirstOrderOperator.completedOperator
  have h1 : ContDiff ℝ ∞ fun t => Θ.sectionScale.continuousExtension Θ.targetScale (k + 1) k (Θ.operator.baseOperator t) := (hΘ.operator_isValid.1 k).2
  refine ContDiff.sub (ContDiff.clm_comp (ContDiff.add (h1.comp contDiff_fst) ?_) contDiff_const)
    (contDiff_finiteRankOperatorPart Θ 𝒮 k hΘ hk)
  exact (𝒮.configScale.bilinearExtension Θ.sectionScale Θ.targetScale (k + 1) (k + 1) k Θ.operator.coupling).contDiff.comp contDiff_snd

theorem contDiff_completedEvaluation (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) :
    ContDiff ℝ ∞ fun z : ℝ × 𝒮.configScale.CompletedLevel (k + 1) => completedEvaluation Θ 𝒮 k z.1 z.2 := by
  unfold completedEvaluation
  exact ContDiff.add contDiff_const (contDiff_finiteRankEvaluationPart Θ 𝒮 k hΘ hk)

theorem contDiff_completedInnerProduct (hΘ : Θ.IsAdmissible 𝒮) : ContDiff ℝ ∞ (completedInnerProduct Θ k) := by
  have hw : ∀ t, Θ.sectionScale.continuousExtension Θ.sectionScale (k + 1) 0 (Θ.weight t) =
      Θ.sectionScale.continuousExtension Θ.sectionScale 0 0 (Θ.weight t) ∘L Θ.sectionScale.inclusion (k + 1) 0 := fun t =>
    continuousExtension_eq_comp_inclusion Θ.sectionScale Θ.sectionScale (Θ.weight t) ((hΘ.weight_smoothPath 0).1 t) (Nat.zero_le _)
  have h0 : ContDiff ℝ ∞ fun t => Θ.sectionScale.continuousExtension Θ.sectionScale 0 0 (Θ.weight t) := (hΘ.weight_smoothPath 0).2
  have e : ∀ t, completedInnerProduct Θ k t = ((innerSL ℝ ∘L ((Θ.sectionScale.continuousExtension Θ.sectionScale 0 0 (Θ.weight t) ∘L Θ.sectionScale.inclusion (k + 1) 0).comp
      (ContinuousLinearMap.fst ℝ _ _))).flip ∘L
      ((Θ.sectionScale.inclusion (k + 1) 0).comp (ContinuousLinearMap.fst ℝ _ _))).flip + innerProductFinitePart Θ k := by
    intro t
    refine ContinuousLinearMap.ext fun ξ => ContinuousLinearMap.ext fun ξ' => ?_
    simp [completedInnerProduct, hw] <;> rfl
  rw [show completedInnerProduct Θ k = fun t => _ from funext e]
  refine ContDiff.add (contDiff_flip ?_) contDiff_const
  refine ContDiff.clm_comp (contDiff_flip ?_) contDiff_const
  refine ContDiff.clm_comp contDiff_const ?_
  exact ContDiff.clm_comp (ContDiff.clm_comp h0 contDiff_const) contDiff_const
end
end CompletedThickeningFiniteIndex
end MonopoleEquations
