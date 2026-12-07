import MonopoleEquations.ThinTubeGluing.InteriorEstimateAtLevel
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace InteriorRegularityInduction

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem interiorEstimateAtLevel_zero {U : Set RealFourSpace} {e : Frame} {γ : Fin 4 → W →L[ℝ] W'} {b : RealFourSpace → W →L[ℝ] W'}
    {K1 K' : Set RealFourSpace} (N : CompactNesting K1 K' U) : InteriorEstimateAtLevel U e γ b K1 K' 0 0 := by
  refine ⟨1, one_pos, 1, zero_le_one, fun a b' _ _ _ f hf => ?_⟩
  have h := FirstOrderOperatorEstimate.integralJetNormSq_mono_set N.isCompact_outer (N.subset_interior.trans interior_subset)
    (FirstOrderOperatorEstimate.integrableOn_jetNormSq_of_contDiffOn N.isCompact_outer N.isOpen N.subset_open hf 0)
  have h0 := FirstOrderOperatorEstimate.integralJetNormSq_nonneg N.isCompact_outer 0 (residual e γ b a b' f)
  linarith

theorem interiorEstimateAtLevel_succ_self_of_succ {U : Set RealFourSpace} {e : Frame} {γ : Fin 4 → W →L[ℝ] W'} {b : RealFourSpace → W →L[ℝ] W'}
    (he : e.IsSmoothOn U) (hb : ContDiffOn ℝ ∞ b U) {K1 K' : Set RealFourSpace} (N : CompactNesting K1 K' U) (m : ℕ)
    (h : InteriorEstimateAtLevel U e γ b K1 K' m (m + 1)) : InteriorEstimateAtLevel U e γ b K1 K' (m + 1) (m + 1) := by
  obtain ⟨θ, hθ, C, hC, hE⟩ := h
  refine ⟨θ, hθ, C, hC, fun a b' ha hb' hj f hf => ?_⟩
  have h1 := hE a b' ha hb' (fun x hx => ⟨(FirstOrderOperatorEstimate.jetNormSq_le_succ m a x).trans (hj x hx).1,
    (FirstOrderOperatorEstimate.jetNormSq_le_succ m b' x).trans (hj x hx).2⟩) f hf
  have h2 := FirstOrderOperatorEstimate.integralJetNormSq_le_succ N.isCompact_outer (k := m)
    (FirstOrderOperatorEstimate.integrableOn_jetNormSq_of_contDiffOn N.isCompact_outer N.isOpen N.subset_open (contDiffOn_residual (γ := γ) N.isOpen he.contDiffOn hb ha hb' hf) (m + 1))
  have h3 := mul_le_mul_of_nonneg_left h2 hC
  nlinarith

theorem interiorEstimateAtLevel_self_succ [Fact InteriorEllipticEstimate] [Fact LocalJetEstimates] {U : Set RealFourSpace} {e : Frame} {γ : Fin 4 → W →L[ℝ] W'}
    {b : RealFourSpace → W →L[ℝ] W'} (he : e.IsSmoothOn U) (hb : ContDiffOn ℝ ∞ b U) (hγ : SatisfiesAnticommutationRelations γ) (k : ℕ) :
    ∀ K K', CompactNesting K K' U → InteriorEstimateAtLevel U e γ b K K' k (k + 1) := by
  induction k with
  | zero => exact fun K K' N => interiorEstimateAtLevel_self_succ_of_forall_self he hb hγ 0 N fun K1 N1 => interiorEstimateAtLevel_zero N1
  | succ m ih => exact fun K K' N => interiorEstimateAtLevel_self_succ_of_forall_self he hb hγ (m + 1) N fun K1 N1 => interiorEstimateAtLevel_succ_self_of_succ he hb N1 m (ih K1 K' N1)

end InteriorRegularityInduction

open InteriorRegularityInduction in
theorem perturbedInteriorEstimate_holds [Fact InteriorEllipticEstimate] [Fact LocalJetEstimates] : PerturbedInteriorEstimate := by
  intro W _ _ _ W' _ _ _ K K' U k e γ b N he hb hγ
  obtain ⟨θ, hθ, C, hC, h⟩ := interiorEstimateAtLevel_self_succ he hb hγ k K K' N
  exact ⟨θ, hθ, C, hC, fun a b' ha hb' hj f hf => h a b' ha hb' hj f hf⟩

instance instFactPerturbedInteriorEstimate [Fact InteriorEllipticEstimate] [Fact LocalJetEstimates] : Fact PerturbedInteriorEstimate :=
  ⟨perturbedInteriorEstimate_holds⟩

end MonopoleEquations
