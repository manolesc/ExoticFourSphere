import MonopoleEquations.WeightedAnalysis.SlowWeight
open scoped Topology ContDiff
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace SlowWeightCutoff
open WeightedPuncturedPlane

theorem hasFDerivAt_slowWeight [Fact ScaleFunctionsProperties] {w : ℂ} (hw : w ∈ originComplement) :
    HasFDerivAt slowWeight (fderiv ℝ slowWeight w) w :=
  ((contDiffOn_slowWeight.contDiffAt (isOpen_puncturedPlane.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt

theorem fderiv_comp_slowWeight_div_apply [Fact ScaleFunctionsProperties] {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c : ℝ) {w : ℂ}
    (hw : w ∈ originComplement) (v : ℂ) :
    fderiv ℝ (fun w => g (slowWeight w / c)) w v = deriv g (slowWeight w / c) * (c⁻¹ * fderiv ℝ slowWeight w v) := by
  have h1 : HasFDerivAt (fun w => slowWeight w / c) (c⁻¹ • fderiv ℝ slowWeight w) w := by
    have := (hasFDerivAt_slowWeight hw).mul_const c⁻¹
    simpa [div_eq_mul_inv] using this
  have h2 := ((hg (slowWeight w / c)).hasDerivAt).comp_hasFDerivAt w h1
  rw [show (fun w => g (slowWeight w / c)) = g ∘ (fun w => slowWeight w / c) from rfl, h2.fderiv]
  simp [smul_eq_mul]

theorem contDiffOn_comp_slowWeight_div [Fact ScaleFunctionsProperties] {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) :
    ContDiffOn ℝ ∞ (fun w => g (slowWeight w / c)) originComplement :=
  hg.comp_contDiffOn (contDiffOn_slowWeight.div_const c)

def scaledPartialSlowWeight (i : Fin 2) (w : ℂ) : ℝ := (lengthScale w • fderiv ℝ slowWeight w) (coordDirection i)

theorem contDiffOn_scaledPartialSlowWeight [Fact ScaleFunctionsProperties] (i : Fin 2) : ContDiffOn ℝ ∞ (scaledPartialSlowWeight i) originComplement :=
  (ContinuousLinearMap.apply ℝ ℝ (coordDirection i)).contDiff.comp_contDiffOn isScaledDerivBounded_lengthScale_smul_fderiv_slowWeight.contDiffOn

theorem exists_scaledJetNormSq_scaledPartialSlowWeight_le [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] (k : ℕ) : ∃ D, ∀ i, ∀ z ∈ originComplement, scaledJetNormSq k (scaledPartialSlowWeight i) z ≤ D := by
  obtain ⟨C, hC⟩ := isScaledDerivBounded_lengthScale_smul_fderiv_slowWeight.scaledJetNormSq_le k
  let L : Fin 2 → (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.apply ℝ ℝ (coordDirection i)
  refine ⟨∑ i, ‖L i‖ ^ 2 * |C|, fun i z hz => ?_⟩
  have h1 := ((Fact.out : ScaledJetCalculus) (ℂ →L[ℝ] ℝ) ℝ ℝ k).2.2.2.2.1 (L i) _ isScaledDerivBounded_lengthScale_smul_fderiv_slowWeight.contDiffOn z hz
  have h2 := hC z hz
  simp only [mul_zero, Real.rpow_zero, mul_one] at h2
  have h3 : ‖L i‖ ^ 2 * |C| ≤ ∑ i, ‖L i‖ ^ 2 * |C| :=
    Finset.single_le_sum (f := fun i => ‖L i‖ ^ 2 * |C|) (fun _ _ => by positivity) (Finset.mem_univ i)
  have h4 : ‖L i‖ ^ 2 * C ≤ ‖L i‖ ^ 2 * |C| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  calc scaledJetNormSq k (scaledPartialSlowWeight i) z = scaledJetNormSq k (fun w => L i ((lengthScale w • fderiv ℝ slowWeight w))) z := rfl
    _ ≤ ‖L i‖ ^ 2 * scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ slowWeight w) z := h1
    _ ≤ ‖L i‖ ^ 2 * C := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := h4.trans h3

theorem lengthScale_smul_fderiv_comp_slowWeight_div [Fact ScaleFunctionsProperties] {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c : ℝ) (i : Fin 2) :
    ∀ w ∈ originComplement, lengthScale w • fderiv ℝ (fun w => g (slowWeight w / c)) w (coordDirection i) =
      ContinuousLinearMap.mul ℝ ℝ (deriv g (slowWeight w / c)) ((c⁻¹ • scaledPartialSlowWeight i) w) := by
  intro w hw
  rw [fderiv_comp_slowWeight_div_apply hg c hw]
  simp only [scaledPartialSlowWeight, ContinuousLinearMap.mul_apply', Pi.smul_apply, FunLike.coe_smul,
    smul_eq_mul]
  ring

theorem exists_scaledJetNormSq_comp_slowWeight_div_le [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] (k : ℕ) : ∀ g, IsSmoothBoundedWithCompactDeriv g →
    ∃ C, ∀ n : ℕ, ∀ z ∈ originComplement, scaledJetNormSq k (fun w => g (slowWeight w / (n + 1))) z ≤ C := by
  induction k with
  | zero =>
    intro g hg
    obtain ⟨M, hM⟩ := hg.2.2
    refine ⟨M ^ 2, fun n z _ => ?_⟩
    rw [scaledJetNormSq_zero, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2
  | succ k ih =>
    intro g hg
    obtain ⟨M, hM⟩ := hg.2.2
    obtain ⟨C0, hC0⟩ := ((Fact.out : ScaledJetCalculus) ℝ ℝ ℝ k).2.2.2.2.2.1
    obtain ⟨C2, hC2⟩ := ih (deriv g) hg.isSmoothBoundedWithCompactDeriv_deriv
    obtain ⟨D, hD⟩ := exists_scaledJetNormSq_scaledPartialSlowWeight_le k
    obtain ⟨Cp, hCp0, hCp⟩ := exists_scaledJetNormSq_bilinear_le (A := ℝ) (A'' := ℝ) (ContinuousLinearMap.mul ℝ ℝ) k
    refine ⟨|C0| * (M ^ 2 + 2 * (Cp * (C2 * D))), fun n z hz => ?_⟩
    have hgd : Differentiable ℝ g := hg.1.differentiable (by simp)
    have hF := contDiffOn_comp_slowWeight_div hg.1 ((n : ℝ) + 1)
    have hi : ∀ i, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ (fun w => g (slowWeight w / (n + 1))) w (coordDirection i)) z ≤
        Cp * (C2 * D) := by
      intro i
      rw [scaledJetNormSq_congr_of_eqOn k hz (lengthScale_smul_fderiv_comp_slowWeight_div hgd ((n : ℝ) + 1) i)]
      refine hCp (fun w => deriv g (slowWeight w / ((n : ℝ) + 1))) (((n : ℝ) + 1)⁻¹ • scaledPartialSlowWeight i) C2 D (contDiffOn_comp_slowWeight_div hg.isSmoothBoundedWithCompactDeriv_deriv.1 _) (by exact (contDiffOn_scaledPartialSlowWeight i).const_smul (((n : ℝ) + 1)⁻¹)) z hz (hC2 n z hz) ?_
      rw [scaledJetNormSq_smul (contDiffOn_scaledPartialSlowWeight i) _ k hz]
      have hc : ((n : ℝ) + 1)⁻¹ ^ 2 ≤ 1 := by
        apply pow_le_one₀ (by positivity)
        apply inv_le_one_of_one_le₀
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith
      calc ((n : ℝ) + 1)⁻¹ ^ 2 * scaledJetNormSq k (scaledPartialSlowWeight i) z ≤ 1 * scaledJetNormSq k (scaledPartialSlowWeight i) z :=
            mul_le_mul_of_nonneg_right hc (scaledJetNormSq_nonneg _ _ _)
        _ ≤ D := by rw [one_mul]; exact hD i z hz
    have h1 := (hC0 (fun w => g (slowWeight w / ((n : ℝ) + 1))) hF z hz).2.2
    have hs : ∑ i : Fin 2, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ (fun w => g (slowWeight w / ((n : ℝ) + 1))) w (coordDirection i)) z ≤
        2 * (Cp * (C2 * D)) := by
      rw [Fin.sum_univ_two]; linarith [hi 0, hi 1]
    have hm : ‖g (slowWeight z / ((n : ℝ) + 1))‖ ^ 2 ≤ M ^ 2 := by
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2
    have hX0 : 0 ≤ ‖g (slowWeight z / ((n : ℝ) + 1))‖ ^ 2 + ∑ i : Fin 2,
        scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ (fun w => g (slowWeight w / ((n : ℝ) + 1))) w (coordDirection i)) z :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => scaledJetNormSq_nonneg _ _ _)
    generalize ‖g (slowWeight z / ((n : ℝ) + 1))‖ ^ 2 = a at h1 hm hX0
    generalize ∑ i : Fin 2,
      scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ (fun w => g (slowWeight w / ((n : ℝ) + 1))) w (coordDirection i)) z = b at h1 hs hX0
    generalize scaledJetNormSq (k + 1) (fun w => g (slowWeight w / ((n : ℝ) + 1))) z = c at h1 ⊢
    have h2 : C0 * (a + b) ≤ |C0| * (a + b) := mul_le_mul_of_nonneg_right (le_abs_self _) hX0
    have h3 : |C0| * (a + b) ≤ |C0| * (M ^ 2 + 2 * (Cp * (C2 * D))) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    exact h1.trans (h2.trans h3)

end SlowWeightCutoff
end MonopoleEquations
