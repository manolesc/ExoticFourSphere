import MonopoleEquations.WeightedAnalysis.ContinuousExtensionDerivative
open scoped Topology ContDiff RealInnerProductSpace
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace SmoothFamilyMultiplicationOperator
open WeightedPuncturedPlane

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'}

theorem contDiff_continuousExtension_of_representsMultiplication (hG : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) (hT : ScaledDerivBoundedCalculus) (hO : StandardScaleOperatorBounds) (hE : ContinuousExtensionProperties)
    {s : InnerProductScale (rapidEquivariantSubmodule σ)} {s' : InnerProductScale (rapidEquivariantSubmodule σ')} (hs : IsStandardScale s) (hs' : IsStandardScale s') (k d : ℕ) (n : ℕ) :
    ∀ (P : ℝ → rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') (B : ℝ → ℂ → W →L[ℝ] W'), IsScaledDerivBoundedFamily d B →
      (∀ t, RepresentsMultiplication (P t) (B t)) → ContDiff ℝ n (fun t => s.continuousExtension s' (k + d) k (P t)) := by
  induction n with
  | zero =>
    intro P B hB hR
    obtain ⟨P', hP'⟩ := exists_representsMultiplication_paramDeriv hT hB hR
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_continuousExtension_of_representsMultiplication hG hJ hT hO hE hs hs' hB hR hP' k t).continuousAt)
  | succ n ih =>
    intro P B hB hR
    obtain ⟨P', hP'⟩ := exists_representsMultiplication_paramDeriv hT hB hR
    have hd := fun t => hasDerivAt_continuousExtension_of_representsMultiplication hG hJ hT hO hE hs hs' hB hR hP' k t
    have hderiv : deriv (fun t => s.continuousExtension s' (k + d) k (P t)) = fun t => s.continuousExtension s' (k + d) k (P' t) :=
      funext fun t => (hd t).deriv
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, by simp, ?_⟩
    rw [hderiv]
    exact ih P' (paramDeriv B) (isScaledDerivBoundedFamily_paramDeriv hB) hP'

end SmoothFamilyMultiplicationOperator

open SmoothFamilyMultiplicationOperator WeightedPuncturedPlane in
theorem standardScaleSmoothOperatorPaths [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact StandardScaleOperatorBounds]
    [Fact ContinuousExtensionProperties] : StandardScaleSmoothOperatorPaths := by
  intro W _ _ _ σ s hs W' _ _ _ σ' s' hs' P B
  have hG : ScaleFunctionsProperties := Fact.out
  have hJ : ScaledJetCalculus := Fact.out
  have hW : WeightClassProperties := Fact.out
  have hT : ScaledDerivBoundedCalculus := Fact.out
  have hO : StandardScaleOperatorBounds := Fact.out
  have hE : ContinuousExtensionProperties := Fact.out
  refine ⟨fun d hB hR k => contDiff_infty.2 fun n => contDiff_continuousExtension_of_representsMultiplication hG hJ hT hO hE hs hs' k d n P B hB hR,
    fun γ hB hR k => ?_⟩
  have hbd5 := (hO W σ s hs W' σ' s' hs').2.2.2.2.1
  have hbd6 := (hO W σ s hs W' σ' s' hs').2.2.2.2.2.1
  have hTL := hT (W →L[ℝ] W') (W →L[ℝ] W') (W →L[ℝ] W')
  have hBt : ∀ t, IsScaledDerivBounded 0 (B t) := (hTL.2.2.2.2.2.2.2.2.2.2.2.1 0 B hB).1
  set Bc : ℝ → ℂ → W →L[ℝ] W' := fun t z => slowWeight z • (B t z - B 0 z) with hBc
  have hRc : ∀ t, RepresentsMultiplication (P t - P 0) (Bc t) := by
    intro t u z hz
    simp only [LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply, hBc]
    rw [hR t u z hz, hR 0 u z hz]
    simp only [firstOrderOperator, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply]
    module
  have hTc : IsScaledDerivBoundedFamily ((1 : ℕ) : ℝ) Bc := by
    have hneg : IsScaledDerivBounded 0 (fun z => (-ContinuousLinearMap.id ℝ (W →L[ℝ] W')) (B 0 z)) :=
      hTL.2.2.2.2.1 _ 0 _ (hBt 0)
    have hF0 := hTL.2.2.2.2.2.2.2.2.2.2.1 0 _ hneg
    have hsum := (hTL.2.2.2.2.2.2.2.2.2.2.2.1 0 B hB).2.2.2.2.1 _ hF0
    have hrho : IsScaledDerivBounded 1 slowWeight := hW.2.2.2.2.1 slowWeight 1 1 hG.2.2.2.2.2.2.1
      (fun z _ => by rw [Real.rpow_one, one_mul])
    have hrF := (hT ℝ ℝ ℝ).2.2.2.2.2.2.2.2.2.2.1 1 slowWeight hrho
    have hprod := (((hT ℝ (W →L[ℝ] W') (W →L[ℝ] W')).2.2.2.2.2.2.2.2.2.2.2.1 1 _ hrF).2.2.2.2.2.2
      (ContinuousLinearMap.lsmul ℝ ℝ) 0 _ hsum)
    have := ((hTL.2.2.2.2.2.2.2.2.2.2.2.1 _ _ hprod).2.2.2.2.2.1 Bc
      (fun t z _ => by simp [hBc, sub_eq_add_neg]))
    simpa using this
  have hbP : ∀ t, s.IsBoundedLinear s' (k + 1) k (P t) := fun t => hbd6 (P t) γ (B t) (hR t) (hBt t) k
  have hbK : ∀ t, s.IsBoundedLinear s' (k + 1) k (P t - P 0) := fun t =>
    hbd5 _ (Bc t) 1 (hRc t) ((hTL.2.2.2.2.2.2.2.2.2.2.2.1 _ _ hTc).1 t) k
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlin, -⟩ := hE (rapidEquivariantSubmodule σ) s (rapidEquivariantSubmodule σ') s' (k + 1) k
  refine ⟨hbP, ?_⟩
  have e : ∀ t, s.continuousExtension s' (k + 1) k (P t) =
      s.continuousExtension s' (k + 1) k (P 0) + s.continuousExtension s' (k + 1) k (P t - P 0) := by
    intro t
    obtain ⟨-, he⟩ := hlin (P 0) (P t - P 0) 1 (hbP 0) (hbK t)
    rw [one_smul, one_smul] at he
    rw [← he]; congr 1; abel
  rw [funext e]
  exact contDiff_const.add
    (contDiff_infty.2 fun n => contDiff_continuousExtension_of_representsMultiplication hG hJ hT hO hE hs hs' k 1 n (fun t => P t - P 0) Bc hTc hRc)

instance instFactStandardScaleSmoothLinearPaths
    [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact StandardScaleOperatorBounds] [Fact ContinuousExtensionProperties] :
    Fact StandardScaleSmoothOperatorPaths := ⟨standardScaleSmoothOperatorPaths⟩

end MonopoleEquations
