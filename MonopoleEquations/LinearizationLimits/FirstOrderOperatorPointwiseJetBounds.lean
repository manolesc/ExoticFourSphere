import MonopoleEquations.LinearizationLimits.JetNormEstimates
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorJetEstimates

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

def symbolOfFrame (γ : Fin 4 → W →L[ℝ] W') : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] (RealFourSpace →L[ℝ] W) →L[ℝ] W' :=
  ∑ i, (ContinuousLinearMap.compL ℝ (RealFourSpace →L[ℝ] W) W W' (γ i)) ∘L (ContinuousLinearMap.apply ℝ W) ∘L
    (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i (1 : ℝ) : RealFourSpace))

theorem firstOrderOperator_eq (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W') (f : RealFourSpace → W) :
    firstOrderOperatorWithPotential e γ b f = fun x => symbolOfFrame γ (e x) (fderiv ℝ f x) + b x (f x) := by
  funext x
  simp [firstOrderOperatorWithPotential, symbolOfFrame, Frame.directionalDeriv, Frame.basisVector, ContinuousLinearMap.sum_apply]

variable {V : Set RealFourSpace} {γ : Fin 4 → W →L[ℝ] W'}

theorem contDiffOn_symbolOfFrame {e : Frame} (he : ContDiffOn ℝ ∞ e V) : ContDiffOn ℝ ∞ (fun x => symbolOfFrame γ (e x)) V :=
  (symbolOfFrame γ).contDiff.comp_contDiffOn he

theorem contDiffOn_firstOrderOperator_of_contDiffOn (hV : IsOpen V) {e : Frame} {b : RealFourSpace → W →L[ℝ] W'} {f : RealFourSpace → W}
    (he : ContDiffOn ℝ ∞ e V) (hb : ContDiffOn ℝ ∞ b V) (hf : ContDiffOn ℝ ∞ f V) :
    ContDiffOn ℝ ∞ (firstOrderOperatorWithPotential e γ b f) V := by
  rw [firstOrderOperator_eq]
  exact ((contDiffOn_symbolOfFrame he).clm_apply (contDiffOn_fderiv_of_isOpen hV hf)).add (hb.clm_apply hf)

theorem firstOrderOperator_eq_add_sub (e e' : Frame) (b b' : RealFourSpace → W →L[ℝ] W') (f : RealFourSpace → W) :
    firstOrderOperatorWithPotential e' γ b' f = fun x => firstOrderOperatorWithPotential e γ b f x + firstOrderOperatorWithPotential (e' - e) γ (b' - b) f x := by
  funext x
  simp only [firstOrderOperator_eq, Pi.sub_apply, map_sub, ContinuousLinearMap.sub_apply]
  abel

theorem exists_jetNormSq_symbolOfFrame_le {K : Set RealFourSpace} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) (γ : Fin 4 → W →L[ℝ] W')
    (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (e : Frame) (g : RealFourSpace → RealFourSpace →L[ℝ] W), ContDiffOn ℝ ∞ e V → ContDiffOn ℝ ∞ g V →
      ∀ x ∈ K, jetNormSq k (fun y => symbolOfFrame γ (e y) (g y)) x ≤ C * jetNormSq k e x * jetNormSq k g x := by
  obtain ⟨C, hC, h⟩ := exists_const_jetNormSq_clm_apply_le hK hV hKV k (b := fun _ => symbolOfFrame γ) contDiffOn_const
  refine ⟨productRuleConstant k * C, mul_nonneg (productRuleConstant_nonneg k) hC, fun e g he hg x hx => ?_⟩
  refine (jetNormSq_clm_apply_le hV k (contDiffOn_symbolOfFrame he) hg (hKV hx)).trans ?_
  rw [mul_assoc (productRuleConstant k) C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h e he x hx) (productRuleConstant_nonneg k))
    (jetNormSq_nonneg _ _ _)

theorem exists_jetNormSq_firstOrderOperator_le {K : Set RealFourSpace} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) (γ : Fin 4 → W →L[ℝ] W')
    (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (e : Frame) (b : RealFourSpace → W →L[ℝ] W') (g : RealFourSpace → W), ContDiffOn ℝ ∞ e V →
      ContDiffOn ℝ ∞ b V → ContDiffOn ℝ ∞ g V → ∀ x ∈ K, ∀ δ, jetNormSq k e x ≤ δ → jetNormSq k b x ≤ δ →
        jetNormSq k (firstOrderOperatorWithPotential e γ b g) x ≤ C * δ * jetNormSq (k + 1) g x := by
  obtain ⟨C, hC, h⟩ := exists_jetNormSq_symbolOfFrame_le hK hV hKV γ k
  have hc := productRuleConstant_nonneg k
  refine ⟨2 * C + 2 * productRuleConstant k, by positivity, fun e b g he hb hg x hx δ h1 h2 => ?_⟩
  have hδ : 0 ≤ δ := (jetNormSq_nonneg _ _ _).trans h1
  rw [firstOrderOperator_eq]
  have a1 := jetNormSq_add_le hV k ((contDiffOn_symbolOfFrame (γ := γ) he).clm_apply (contDiffOn_fderiv_of_isOpen hV hg)) (hb.clm_apply hg) (hKV hx)
  have a2 := (h e _ he (contDiffOn_fderiv_of_isOpen hV hg) x hx).trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 hC)
    (jetNormSq_fderiv_le_succ k g x) (jetNormSq_nonneg _ _ _) (by positivity))
  have a3 := (jetNormSq_clm_apply_le hV k hb hg (hKV hx)).trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 hc)
    (jetNormSq_mono (Nat.le_succ k) g x) (jetNormSq_nonneg _ _ _) (by positivity))
  linarith

theorem firstOrderOperator_smul_eventuallyEq (hV : IsOpen V) (e : Frame) (b : RealFourSpace → W →L[ℝ] W') {g : RealFourSpace → W} {χ : RealFourSpace → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hg : ContDiffOn ℝ ∞ g V) {x : RealFourSpace} (hx : x ∈ V) :
    firstOrderOperatorWithPotential e γ b (fun y => χ y • g y) =ᶠ[𝓝 x] fun y => ContinuousLinearMap.lsmul ℝ ℝ (χ y) (firstOrderOperatorWithPotential e γ b g y) +
      symbolOfFrame γ (e y) (ContinuousLinearMap.smulRightL ℝ RealFourSpace W (fderiv ℝ χ y) (g y)) := by
  filter_upwards [hV.mem_nhds hx] with y hy
  have hd : DifferentiableAt ℝ g y := (hg.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  simp only [firstOrderOperator_eq]
  rw [fderiv_fun_smul (hχ.differentiable (by simp) y) hd]
  simp only [map_add, map_smul, ContinuousLinearMap.lsmul_apply, smul_add,
    ContinuousLinearMap.smulRightL_apply_apply]
  abel

theorem exists_compactNesting_between {K K' : Set RealFourSpace} (N : CompactNesting K K' V) : ∃ K1, CompactNesting K K1 V ∧ CompactNesting K1 K' V := by
  obtain ⟨K1, h1, h2, h3⟩ := exists_compact_between N.isCompact_inner isOpen_interior N.subset_interior
  exact ⟨K1, ⟨N.isCompact_inner, h1, N.isOpen, h2, (h3.trans interior_subset).trans N.subset_open⟩, ⟨h1, N.isCompact_outer, N.isOpen, h3, N.subset_open⟩⟩

end FirstOrderOperatorJetEstimates
end MonopoleEquations
