import MonopoleEquations.WeightedAnalysis.ScaledJetNormCalculus
open scoped Topology ContDiff Nat
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledJetNormCalculus
open WeightedPuncturedPlane

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem scaledJetNormSq_succ (k : ℕ) (f : ℂ → A) (z : ℂ) :
    scaledJetNormSq (k + 1) f z = ‖f z‖ ^ 2 + lengthScale z ^ 2 * scaledJetNormSq k (fderiv ℝ f) z := by
  unfold scaledJetNormSq
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp [norm_iteratedFDeriv_zero]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_iteratedFDeriv_fderiv]; ring

theorem norm_coordDirection (i : Fin 2) : ‖coordDirection i‖ = 1 := by
  fin_cases i <;> simp [coordDirection]

def evalDirection (i : Fin 2) : (ℂ →L[ℝ] A) →L[ℝ] A := ContinuousLinearMap.apply ℝ A (coordDirection i)

theorem norm_evalDirection_le_one (i : Fin 2) : ‖(evalDirection i : (ℂ →L[ℝ] A) →L[ℝ] A)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    have := T.le_opNorm (coordDirection i)
    rw [norm_coordDirection, mul_one] at this
    simpa [evalDirection] using this

def smulRightCoord (i : Fin 2) : A →L[ℝ] (ℂ →L[ℝ] A) :=
  ContinuousLinearMap.smulRightL ℝ ℂ A (![Complex.reCLM, Complex.imCLM] i)

theorem eq_smulRightCoord_add_smulRightCoord (T : ℂ →L[ℝ] A) : T = smulRightCoord 0 (T (coordDirection 0)) + smulRightCoord 1 (T (coordDirection 1)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  simp only [smulRightCoord, coordDirection, ContinuousLinearMap.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  rfl

theorem exists_scaledJetNormSq_smul_fderiv_comparable (k : ℕ) (hwell : IsWeight lengthScale) : ∃ C, ∀ f : ℂ → A, ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement,
    scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w) z ≤ C * scaledJetNormSq (k + 1) f z ∧
    (∀ i, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w (coordDirection i)) z ≤ C * scaledJetNormSq (k + 1) f z) ∧
    scaledJetNormSq (k + 1) f z ≤ C * (‖f z‖ ^ 2 + ∑ i, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w (coordDirection i)) z) := by
  obtain ⟨Ce, hCe⟩ := hwell.scaledJetNormSq_le_sq k
  obtain ⟨C1, hC1⟩ := exists_scaledJetNormSq_smul_le (A := ℂ →L[ℝ] A) k hwell.contDiffOn hCe
  have hinvs : ContDiffOn ℝ ∞ (fun w => (lengthScale w)⁻¹) originComplement := hwell.contDiffOn.inv fun w _ => (lengthScale_pos w).ne'
  obtain ⟨Ci, hCi⟩ := exists_scaledJetNormSq_inv_le k hwell.contDiffOn hwell.pos hCe
  obtain ⟨C2, hC2⟩ := exists_scaledJetNormSq_smul_le (A := ℂ →L[ℝ] A) k hinvs hCi
  set CΦ : ℝ := ‖(smulRightCoord 0 : A →L[ℝ] (ℂ →L[ℝ] A))‖ ^ 2 + ‖(smulRightCoord 1 : A →L[ℝ] (ℂ →L[ℝ] A))‖ ^ 2
  have hCΦ : 0 ≤ CΦ := by positivity
  refine ⟨|C1| + 1 + 2 * |C2| * CΦ, fun f hf z hz => ?_⟩
  have hDf : ContDiffOn ℝ ∞ (fderiv ℝ f) originComplement := hf.fderiv_of_isOpen isOpen_puncturedPlane (by simp)
  set G : ℂ → ℂ →L[ℝ] A := fun w => lengthScale w • fderiv ℝ f w with hGdef
  have hG : ContDiffOn ℝ ∞ G originComplement := hwell.contDiffOn.smul hDf
  have hGi : ∀ i, ContDiffOn ℝ ∞ (fun w => lengthScale w • fderiv ℝ f w (coordDirection i)) originComplement := fun i =>
    hwell.contDiffOn.smul (hDf.clm_apply contDiffOn_const)
  have hJ := scaledJetNormSq_nonneg (k + 1) f z
  have hl2 := sq_nonneg (lengthScale z)
  have hsucc := scaledJetNormSq_succ k f z
  have hDfn := scaledJetNormSq_nonneg k (fderiv ℝ f) z
  have ha : scaledJetNormSq k G z ≤ |C1| * scaledJetNormSq (k + 1) f z := by
    calc scaledJetNormSq k G z ≤ C1 * lengthScale z ^ 2 * scaledJetNormSq k (fderiv ℝ f) z := hC1 _ hDf z hz
      _ ≤ |C1| * (lengthScale z ^ 2 * scaledJetNormSq k (fderiv ℝ f) z) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hl2 hDfn)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖f z‖]) (abs_nonneg _)
  have hb : ∀ i, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w (coordDirection i)) z ≤ scaledJetNormSq k G z := fun i => by
    have e : (fun w => lengthScale w • fderiv ℝ f w (coordDirection i)) = fun w => evalDirection i (G w) := rfl
    rw [e]
    have h := scaledJetNormSq_map_le k (evalDirection i) G hG hz
    have h1 := norm_evalDirection_le_one (A := A) i
    have h2 : ‖(evalDirection i : (ℂ →L[ℝ] A) →L[ℝ] A)‖ ^ 2 ≤ 1 := by
      have := norm_nonneg (evalDirection i : (ℂ →L[ℝ] A) →L[ℝ] A); nlinarith
    nlinarith [scaledJetNormSq_nonneg k G z]
  have hc : scaledJetNormSq (k + 1) f z ≤ (1 + 2 * |C2| * CΦ) *
      (‖f z‖ ^ 2 + ∑ i, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w (coordDirection i)) z) := by
    have eD : fderiv ℝ f = fun w => (lengthScale w)⁻¹ • G w := by
      funext w
      simp only [hGdef]
      rw [smul_smul, inv_mul_cancel₀ (lengthScale_pos w).ne', one_smul]
    have h1 : lengthScale z ^ 2 * scaledJetNormSq k (fderiv ℝ f) z ≤ |C2| * scaledJetNormSq k G z := by
      rw [eD]
      have := hC2 G hG z hz
      have hel := (lengthScale_pos z).ne'
      calc lengthScale z ^ 2 * scaledJetNormSq k (fun w => (lengthScale w)⁻¹ • G w) z
          ≤ lengthScale z ^ 2 * (C2 * (lengthScale z)⁻¹ ^ 2 * scaledJetNormSq k G z) := mul_le_mul_of_nonneg_left this hl2
        _ = C2 * scaledJetNormSq k G z := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) (scaledJetNormSq_nonneg _ _ _)
    have eG : G = (fun w => smulRightCoord 0 (lengthScale w • fderiv ℝ f w (coordDirection 0))) +
        (fun w => smulRightCoord 1 (lengthScale w • fderiv ℝ f w (coordDirection 1))) := by
      funext w
      exact eq_smulRightCoord_add_smulRightCoord (G w)
    have hP : ∀ i, ContDiffOn ℝ ∞ (fun w => smulRightCoord i (lengthScale w • fderiv ℝ f w (coordDirection i))) originComplement := fun i =>
      (ContinuousLinearMap.contDiff (smulRightCoord (A := A) i)).comp_contDiffOn (hGi i)
    have h2 : scaledJetNormSq k G z ≤ 2 * CΦ * ∑ i, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w (coordDirection i)) z := by
      rw [eG]
      refine (scaledJetNormSq_add_le (hP 0) (hP 1) k hz).trans ?_
      have l0 := scaledJetNormSq_map_le k (smulRightCoord 0) _ (hGi 0) hz
      have l1 := scaledJetNormSq_map_le k (smulRightCoord 1) _ (hGi 1) hz
      rw [Fin.sum_univ_two]
      have n0 := scaledJetNormSq_nonneg k (fun w => lengthScale w • fderiv ℝ f w (coordDirection 0)) z
      have n1 := scaledJetNormSq_nonneg k (fun w => lengthScale w • fderiv ℝ f w (coordDirection 1)) z
      have p0 := sq_nonneg ‖(smulRightCoord 0 : A →L[ℝ] (ℂ →L[ℝ] A))‖
      have p1 := sq_nonneg ‖(smulRightCoord 1 : A →L[ℝ] (ℂ →L[ℝ] A))‖
      simp only [CΦ]
      nlinarith
    have hS : 0 ≤ ∑ i, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w (coordDirection i)) z :=
      Finset.sum_nonneg fun i _ => scaledJetNormSq_nonneg _ _ _
    have hC2a := abs_nonneg C2
    have hf2 := sq_nonneg ‖f z‖
    have h3 : |C2| * scaledJetNormSq k G z ≤ |C2| * (2 * CΦ * ∑ i, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w (coordDirection i)) z) :=
      mul_le_mul_of_nonneg_left h2 hC2a
    have h4 : 0 ≤ 2 * |C2| * CΦ := by positivity
    nlinarith [mul_nonneg h4 hf2]
  have hC1a := abs_nonneg C1
  refine ⟨?_, fun i => ?_, ?_⟩
  · nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + 2 * |C2| * CΦ) hJ]
  · nlinarith [hb i, mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + 2 * |C2| * CΦ) hJ]
  · have hS : 0 ≤ ‖f z‖ ^ 2 + ∑ i, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w (coordDirection i)) z :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => scaledJetNormSq_nonneg _ _ _)
    nlinarith [mul_nonneg hC1a hS]

end ScaledJetNormCalculus

open ScaledJetNormCalculus in
theorem scaledJetCalculus_holds [Fact ScaleFunctionsProperties] : ScaledJetCalculus := by
  obtain ⟨-, -, -, -, -, hwell, -⟩ := (Fact.out : ScaleFunctionsProperties)
  intro A _ _ A' _ _ A'' _ _ k
  exact ⟨fun f hf => ⟨continuousOn_scaledJetNormSq hwell.contDiffOn.continuousOn hf k, fun z =>
      ⟨scaledJetNormSq_nonneg _ _ _, scaledJetNormSq_mono (by omega) _ _, scaledJetNormSq_zero _ _⟩⟩,
    fun f g z h => scaledJetNormSq_congr_of_eventuallyEq k h, fun f z => scaledJetNormSq_comp_neg k f z, fun L => exists_scaledJetNormSq_bilinear_le k L,
    fun L f hf z hz => scaledJetNormSq_map_le k L f hf hz, exists_scaledJetNormSq_smul_fderiv_comparable k hwell, fun m hm => exists_scaledJetNormSq_smul_comparable_of_isWeight k hm⟩

instance instFactScaledJetCalculus [Fact ScaleFunctionsProperties] : Fact ScaledJetCalculus := ⟨scaledJetCalculus_holds⟩

end MonopoleEquations
