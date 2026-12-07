import MonopoleEquations.ThinTubeGluing.GaugeExpansionJetNormComparison
open scoped ContDiff Topology
open MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeExponentialExpansion

variable {W₀ W W' : Type} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [FiniteDimensional ℝ W₀]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem exists_integralJetNormSq_clm_apply_le [Fact JetProductRuleBound] [Fact LocalJetEstimates] (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (K U : Set RealFourSpace) (M : ℝ) (f : RealFourSpace → W)
    (b : RealFourSpace → W →L[ℝ] W'), IsCompact K → IsOpen U → K ⊆ U → ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ b U →
    (∀ x ∈ K, ∀ j ≤ k, ‖iteratedFDeriv ℝ j b x‖ ≤ M) →
    integralJetNormSq K k (fun y => b y (f y)) ≤ C * M ^ 2 * integralJetNormSq K k f := by
  obtain ⟨C, hC0, hC⟩ := (Fact.out : JetProductRuleBound) W W' k
  refine ⟨C, hC0, fun K U M f b hK hU hKU hf hb hM => ?_⟩
  exact integralJetNormSq_le_of_forall_jetNormSq_le hK hU hKU hf fun x hx => (hC U M f x hU (hKU hx) hf).1 b hb (hM x hx)

theorem exists_integralJetNormSq_firstOrderOp_le [Fact JetProductRuleBound] [Fact LocalJetEstimates] (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (K U : Set RealFourSpace) (M : ℝ) (f : RealFourSpace → W)
    (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W'), IsCompact K → IsOpen U → K ⊆ U →
    ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ a U → ContDiffOn ℝ ∞ b U →
    (∀ x ∈ K, ∀ j ≤ k, ‖iteratedFDeriv ℝ j a x‖ ≤ M ∧ ‖iteratedFDeriv ℝ j b x‖ ≤ M) →
    integralJetNormSq K k (firstOrderOp a b f) ≤ C * M ^ 2 * integralJetNormSq K (k + 1) f := by
  obtain ⟨C, hC0, hC⟩ := (Fact.out : JetProductRuleBound) W W' k
  refine ⟨C, hC0, fun K U M f a b hK hU hKU hf ha hb hM => ?_⟩
  exact integralJetNormSq_le_of_forall_jetNormSq_le hK hU hKU hf fun x hx => (hC U M f x hU (hKU hx) hf).2 a b ha hb (hM x hx)

def fieldPair (η : RealFourSpace → W₀) (f : RealFourSpace → W) : RealFourSpace → OrthogonalSum W₀ W := fun x => WithLp.toLp 2 (η x, f x)

def inlL : W₀ →L[ℝ] OrthogonalSum W₀ W := orthogonalSumProd (ContinuousLinearMap.id ℝ W₀) 0
def inrL : W →L[ℝ] OrthogonalSum W₀ W := orthogonalSumProd 0 (ContinuousLinearMap.id ℝ W)

theorem fieldPair_eq (η : RealFourSpace → W₀) (f : RealFourSpace → W) : fieldPair η f = fun x => inlL (η x) + inrL (f x) := by
  funext x
  simp [fieldPair, inlL, inrL, orthogonalSumProd, ← WithLp.toLp_add]

theorem norm_inlL_le_one : ‖(inlL : W₀ →L[ℝ] OrthogonalSum W₀ W)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  have h := WithLp.prod_norm_sq_eq_of_L2 ((inlL : W₀ →L[ℝ] OrthogonalSum W₀ W) w)
  have e1 : ((inlL : W₀ →L[ℝ] OrthogonalSum W₀ W) w).fst = w := rfl
  have e2 : ((inlL : W₀ →L[ℝ] OrthogonalSum W₀ W) w).snd = 0 := rfl
  rw [e1, e2, norm_zero] at h
  have h4 : ‖(inlL : W₀ →L[ℝ] OrthogonalSum W₀ W) w‖ = ‖w‖ := by
    have : ‖(inlL : W₀ →L[ℝ] OrthogonalSum W₀ W) w‖ ^ 2 = ‖w‖ ^ 2 := by rw [h]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  rw [h4, one_mul]

theorem norm_inrL_le_one : ‖(inrL : W →L[ℝ] OrthogonalSum W₀ W)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  have h := WithLp.prod_norm_sq_eq_of_L2 ((inrL : W →L[ℝ] OrthogonalSum W₀ W) w)
  have e1 : ((inrL : W →L[ℝ] OrthogonalSum W₀ W) w).fst = 0 := rfl
  have e2 : ((inrL : W →L[ℝ] OrthogonalSum W₀ W) w).snd = w := rfl
  rw [e1, e2, norm_zero] at h
  have h4 : ‖(inrL : W →L[ℝ] OrthogonalSum W₀ W) w‖ = ‖w‖ := by
    have : ‖(inrL : W →L[ℝ] OrthogonalSum W₀ W) w‖ ^ 2 = ‖w‖ ^ 2 := by rw [h]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  rw [h4, one_mul]

theorem sq_le_one_of_nonneg_of_le_one {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1) : x ^ 2 ≤ 1 := by nlinarith

theorem contDiffOn_fieldPair {U : Set RealFourSpace} {η : RealFourSpace → W₀} {f : RealFourSpace → W} (hη : ContDiffOn ℝ ∞ η U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (fieldPair η f) U := by
  rw [fieldPair_eq]
  exact ((inlL : W₀ →L[ℝ] OrthogonalSum W₀ W).contDiff.comp_contDiffOn hη).add
    ((inrL : W →L[ℝ] OrthogonalSum W₀ W).contDiff.comp_contDiffOn hf)

theorem integralJetNormSq_fieldPair_le [Fact LocalJetEstimates] {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {η : RealFourSpace → W₀} {f : RealFourSpace → W} (hη : ContDiffOn ℝ ∞ η U) (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) :
    integralJetNormSq K k (fieldPair η f) ≤ 2 * integralJetNormSq K k η + 2 * integralJetNormSq K k f := by
  have h1 : ContDiffOn ℝ ∞ (fun x => (inlL : W₀ →L[ℝ] OrthogonalSum W₀ W) (η x)) U :=
    (inlL : W₀ →L[ℝ] OrthogonalSum W₀ W).contDiff.comp_contDiffOn hη
  have h2 : ContDiffOn ℝ ∞ (fun x => (inrL : W →L[ℝ] OrthogonalSum W₀ W) (f x)) U :=
    (inrL : W →L[ℝ] OrthogonalSum W₀ W).contDiff.comp_contDiffOn hf
  have hs := ((Fact.out : LocalJetEstimates) (OrthogonalSum W₀ W) (OrthogonalSum W₀ W) (OrthogonalSum W₀ W) K U k hK hU hKU).2.2.2.2 _ _ h1 h2
  rw [fieldPair_eq]
  refine hs.2.2.1.trans ?_
  have e1 : integralJetNormSq K k (fun x => (inlL : W₀ →L[ℝ] OrthogonalSum W₀ W) (η x)) ≤ 1 * integralJetNormSq K k η := by
    refine integralJetNormSq_le_of_forall_jetNormSq_le hK hU hKU hη fun x hx => ?_
    refine (jetNormSq_clm_comp_le _ k (hη.contDiffAt (hU.mem_nhds (hKU hx)))).trans ?_
    exact mul_le_mul_of_nonneg_right (sq_le_one_of_nonneg_of_le_one (norm_nonneg _) norm_inlL_le_one) (NonlinearCompositionEstimate.jetNormSq_nonneg _ _ _)
  have e2 : integralJetNormSq K k (fun x => (inrL : W →L[ℝ] OrthogonalSum W₀ W) (f x)) ≤ 1 * integralJetNormSq K k f := by
    refine integralJetNormSq_le_of_forall_jetNormSq_le hK hU hKU hf fun x hx => ?_
    refine (jetNormSq_clm_comp_le _ k (hf.contDiffAt (hU.mem_nhds (hKU hx)))).trans ?_
    exact mul_le_mul_of_nonneg_right (sq_le_one_of_nonneg_of_le_one (norm_nonneg _) norm_inrL_le_one) (NonlinearCompositionEstimate.jetNormSq_nonneg _ _ _)
  change 2 * integralJetNormSq K k (fun x => (inlL : W₀ →L[ℝ] OrthogonalSum W₀ W) (η x)) +
    2 * integralJetNormSq K k (fun x => (inrL : W →L[ℝ] OrthogonalSum W₀ W) (f x)) ≤ _
  linarith

end GaugeExponentialExpansion
end MonopoleEquations
