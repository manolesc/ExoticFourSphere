import MonopoleEquations.ExponentialDecay.PolynomialPerturbationEvaluation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PolynomialPerturbationJets
open PlanarFieldEquations

instance instContinuousSMulPolynomialJet : ContinuousSMul ℝ BoundedPolynomialMap := IsBoundedSMul.continuousSMul

theorem contDiffOn_smulPolynomialProdMap (e : ℂ → BoundedPolynomialMap) (z₀ : ℂ) (c : ℝ) (he : ContDiffOn ℝ ∞ e (ball z₀ 5)) :
    ContDiffOn ℝ ∞ (smulPolynomialProdMap e c) (complexCoordBallProd z₀) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => c • e (complexCoordFstL p)) (complexCoordBallProd z₀) :=
    (he.const_smul c).comp complexCoordFstL.contDiff.contDiffOn (fun q hq => by rw [← preimage_complexCoordFstL_ball] at hq; exact hq)
  exact h1.prodMk contDiffOn_snd

theorem norm_iteratedFDeriv_smulPolynomialProdMap_le_one (e : ℂ → BoundedPolynomialMap) (z₀ : ℂ) (b b₁ : ℝ) (hb₁ : 0 < b₁) (hbb : b ≤ b₁)
    (he : ContDiffOn ℝ ∞ e (ball z₀ 5)) (hB : IteratedFDerivBoundedOn 6 b e (ball z₀ 5)) (p : RealFourSpace × MatterSpace) (hp : p ∈ complexCoordBallProd z₀)
    (i : ℕ) (hi : 1 ≤ i) (hi6 : i ≤ 6) : ‖iteratedFDeriv ℝ i (smulPolynomialProdMap e b₁⁻¹) p‖ ≤ 1 := by
  have hz : complexCoordFstL p ∈ ball z₀ 5 := by rw [← preimage_complexCoordFstL_ball] at hp; exact hp
  have hf1 : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => b₁⁻¹ • e (complexCoordFstL p)) (complexCoordBallProd z₀) :=
    (he.const_smul b₁⁻¹).comp complexCoordFstL.contDiff.contDiffOn (fun q hq => by rw [← preimage_complexCoordFstL_ball] at hq; exact hq)
  have hfa : ContDiffAt ℝ ∞ (fun p : RealFourSpace × MatterSpace => b₁⁻¹ • e (complexCoordFstL p)) p :=
    hf1.contDiffAt ((isOpen_complexCoordBallProd z₀).mem_nhds hp)
  have hi' : (i : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  show ‖iteratedFDeriv ℝ i (fun p : RealFourSpace × MatterSpace => (b₁⁻¹ • e (complexCoordFstL p), p.2)) p‖ ≤ 1
  rw [iteratedFDeriv_prodMk hfa contDiffAt_snd hi', ContinuousMultilinearMap.opNorm_prod]
  refine max_le ?_ ?_
  · rw [← iteratedFDerivWithin_of_isOpen i (isOpen_complexCoordBallProd z₀) hp, ← preimage_complexCoordFstL_ball]
    have hcomp : (fun p : RealFourSpace × MatterSpace => b₁⁻¹ • e (complexCoordFstL p)) = (fun z => b₁⁻¹ • e z) ∘ complexCoordFstL := rfl
    rw [hcomp, complexCoordFstL.iteratedFDerivWithin_comp_right (he.const_smul b₁⁻¹) isOpen_ball.uniqueDiffOn
      (by rw [preimage_complexCoordFstL_ball]; exact (isOpen_complexCoordBallProd z₀).uniqueDiffOn) hz hi']
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hz]
    have hez : ContDiffAt ℝ i e (complexCoordFstL p) := (he.contDiffAt (isOpen_ball.mem_nhds hz)).of_le hi'
    rw [iteratedFDeriv_const_smul_apply' hez, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hb₁]
    have h1 : b₁⁻¹ * ‖iteratedFDeriv ℝ i e (complexCoordFstL p)‖ ≤ 1 := by
      rw [inv_mul_le_iff₀ hb₁, mul_one]; exact (hB i hi6 _ hz).trans hbb
    have h2 : ∏ _j : Fin i, ‖complexCoordFstL‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => norm_complexCoordFstL_le_one
    calc b₁⁻¹ * ‖iteratedFDeriv ℝ i e (complexCoordFstL p)‖ * ∏ _j : Fin i, ‖complexCoordFstL‖ ≤ 1 * 1 :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have : (Prod.snd : RealFourSpace × MatterSpace → MatterSpace) = ⇑(ContinuousLinearMap.snd ℝ RealFourSpace MatterSpace) := rfl
    rw [this]; exact (norm_iteratedFDeriv_clm_le _ i hi p).trans norm_snd_le_one

theorem smoothBoundedNonlinearity_clm_comp_evalPolynomial [Fact FrameChangeActionProperties] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (L : EquationSpace →L[ℝ] W)
    (N : RealFourSpace × MatterSpace → W) (e : ℂ → BoundedPolynomialMap) (z₀ : ℂ) (b₁ b MB K : ℝ) (hb₁ : 0 < b₁) (hbb : b ≤ b₁)
    (hMB0 : 0 ≤ MB)
    (hMB : ∀ i ≤ 6, ∀ (q : BoundedPolynomialMap) (v : MatterSpace), ‖q‖ ≤ 1 → ‖v‖ ≤ K → ‖iteratedFDeriv ℝ i evalPolynomial (q, v)‖ ≤ MB)
    (hN : N = (b₁ • L) ∘ (evalPolynomial ∘ smulPolynomialProdMap e b₁⁻¹)) (he : ContDiffOn ℝ ∞ e (ball z₀ 5))
    (hB : IteratedFDerivBoundedOn 6 b e (ball z₀ 5)) (hfin : b₁ * ‖L‖ * (720 * MB) ≤ K) :
    SmoothBoundedNonlinearity N (planeComplexCoord ⁻¹' ball z₀ 5) 6 K := by
  have hG : ContDiffOn ℝ ∞ (evalPolynomial ∘ smulPolynomialProdMap e b₁⁻¹) (complexCoordBallProd z₀) :=
    contDiff_evalPolynomial.comp_contDiffOn (contDiffOn_smulPolynomialProdMap e z₀ b₁⁻¹ he)
  refine ⟨?_, fun j hj x hx v hv => ?_⟩
  · rw [hN]; exact (b₁ • L).contDiff.comp_contDiffOn hG
  have hp : (x, v) ∈ complexCoordBallProd z₀ := ⟨hx, Set.mem_univ _⟩
  have hj' : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  rw [hN]
  refine ((b₁ • L).norm_iteratedFDeriv_comp_left (hG.contDiffAt ((isOpen_complexCoordBallProd z₀).mem_nhds hp)) hj').trans ?_
  rw [← iteratedFDerivWithin_of_isOpen j (isOpen_complexCoordBallProd z₀) hp]
  have hC : ∀ i, i ≤ j → ‖iteratedFDerivWithin ℝ i evalPolynomial Set.univ (smulPolynomialProdMap e b₁⁻¹ (x, v))‖ ≤ MB := by
    intro i hi
    rw [iteratedFDerivWithin_univ]
    refine hMB i (by omega) _ _ ?_ hv
    have h0 := hB 0 (Nat.zero_le _) (planeComplexCoord x) hx
    rw [norm_iteratedFDeriv_zero] at h0
    show ‖b₁⁻¹ • e (planeComplexCoord x)‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hb₁, inv_mul_le_iff₀ hb₁, mul_one]
    exact h0.trans hbb
  have hD : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDerivWithin ℝ i (smulPolynomialProdMap e b₁⁻¹) (complexCoordBallProd z₀) (x, v)‖ ≤ 1 ^ i := by
    intro i h1 h2
    rw [iteratedFDerivWithin_of_isOpen i (isOpen_complexCoordBallProd z₀) hp, one_pow]
    exact norm_iteratedFDeriv_smulPolynomialProdMap_le_one e z₀ b b₁ hb₁ hbb he hB _ hp i h1 (by omega)
  have hcomp := norm_iteratedFDerivWithin_comp_le (g := evalPolynomial) (f := smulPolynomialProdMap e b₁⁻¹) (n := j) (s := complexCoordBallProd z₀)
    (t := Set.univ) (x := (x, v)) (N := ∞) (C := MB) (D := 1) contDiff_evalPolynomial.contDiffOn
    (contDiffOn_smulPolynomialProdMap e z₀ b₁⁻¹ he) hj' uniqueDiffOn_univ (isOpen_complexCoordBallProd z₀).uniqueDiffOn (Set.mapsTo_univ _ _) hp hC hD
  rw [one_pow, mul_one] at hcomp
  have hfact : (Nat.factorial j : ℝ) ≤ 720 := by
    exact_mod_cast (Nat.factorial_le hj).trans (by decide : Nat.factorial 6 ≤ 720)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb₁]
  calc b₁ * ‖L‖ * ‖iteratedFDerivWithin ℝ j (evalPolynomial ∘ smulPolynomialProdMap e b₁⁻¹) (complexCoordBallProd z₀) (x, v)‖ ≤
        b₁ * ‖L‖ * (720 * MB) := by
        refine mul_le_mul_of_nonneg_left (hcomp.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right hfact hMB0
    _ ≤ K := hfin

theorem div_mul_mul_le_of_le (K MB Lm l : ℝ) (hK : 0 < K) (hMB : 0 ≤ MB) (hl0 : 0 ≤ l) (hl : l ≤ Lm) :
    K / ((720 * MB + 1) * (Lm + 1)) * l * (720 * MB) ≤ K := by
  have hpos : 0 < (720 * MB + 1) * (Lm + 1) := by nlinarith
  have h1 : l * (720 * MB) ≤ (720 * MB + 1) * (Lm + 1) := by nlinarith
  rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ hpos]
  nlinarith

theorem exists_pos_smoothBoundedNonlinearity_perturbation [Fact FrameChangeActionProperties] (K : ℝ) (hK : 0 < K) : ∃ b₁ > 0, ∀ b ≤ b₁, ∀ (z₀ : ℂ) (e : ℂ → BoundedPolynomialMap),
    ContDiffOn ℝ ∞ e (ball z₀ 5) → IteratedFDerivBoundedOn 6 b e (ball z₀ 5) →
    (∀ a, SmoothBoundedNonlinearity (curvaturePerturbation e a) (planeComplexCoord ⁻¹' ball z₀ 5) 6 K) ∧ SmoothBoundedNonlinearity (matterPerturbation e) (planeComplexCoord ⁻¹' ball z₀ 5) 6 K := by
  obtain ⟨MB, hMB0, hMB⟩ := exists_norm_iteratedFDeriv_evalPolynomial_le K
  set Lm := ∑ a : Fin 3, ‖equationGaugeComponent a‖ + ‖equationMatterComponent‖ with hLm
  have hLm0 : 0 ≤ Lm := by positivity
  have hb₁ : 0 < K / ((720 * MB + 1) * (Lm + 1)) := by positivity
  refine ⟨_, hb₁, fun b hb z₀ e he hB => ⟨fun a => ?_, ?_⟩⟩
  · refine smoothBoundedNonlinearity_clm_comp_evalPolynomial (equationGaugeComponent a) (curvaturePerturbation e a) e z₀ _ b MB K hb₁ hb hMB0 hMB (curvaturePerturbation_eq_comp e _ hb₁.ne' a) he hB ?_
    refine div_mul_mul_le_of_le K MB Lm _ hK hMB0 (norm_nonneg _) ?_
    exact le_add_of_le_of_nonneg (Finset.single_le_sum (f := fun a => ‖equationGaugeComponent a‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ a)) (norm_nonneg _)
  · refine smoothBoundedNonlinearity_clm_comp_evalPolynomial equationMatterComponent (matterPerturbation e) e z₀ _ b MB K hb₁ hb hMB0 hMB (matterPerturbation_eq_comp e _ hb₁.ne') he hB ?_
    refine div_mul_mul_le_of_le K MB Lm _ hK hMB0 (norm_nonneg _) ?_
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)

end PolynomialPerturbationJets
end MonopoleEquations
