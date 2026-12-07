import MonopoleEquations.WeightedAnalysis.ScaledJetNormBilinearCalculus
open scoped Topology ContDiff Nat
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledJetNormCalculus
open WeightedPuncturedPlane

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem sum_mul_le_succ_mul (k : ℕ) {u v : ℕ → ℝ} {X : ℝ} (hu : ∀ i ≤ k, 0 ≤ u i ∧ u i ≤ X)
    (hv : ∀ i ≤ k, 0 ≤ v (k - i) ∧ v (k - i) ≤ v k) :
    ∑ i ∈ Finset.range (k + 1), u i * v (k - i) ≤ (k + 1) * (X * v k) := by
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), X * v k := Finset.sum_le_sum fun i hi => by
          have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          exact mul_le_mul (hu i hi').2 (hv i hi').2 (hv i hi').1 ((hu i hi').1.trans (hu i hi').2)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

theorem lengthScale_pow_mul_norm_iteratedFDeriv_le_sqrt_mul {k i : ℕ} (hi : i ≤ k) {m : ℂ → ℝ} {C : ℝ} {z : ℂ} (hpos : 0 < m z)
    (hbd : scaledJetNormSq k m z ≤ C * m z ^ 2) : lengthScale z ^ i * ‖iteratedFDeriv ℝ i m z‖ ≤ √C * m z := by
  have h := (sq_lengthScale_pow_mul_norm_iteratedFDeriv_le_scaledJetNormSq hi m z).trans hbd
  have hC : 0 ≤ C := by
    by_contra hc; push Not at hc
    nlinarith [sq_nonneg (lengthScale z ^ i * ‖iteratedFDeriv ℝ i m z‖), sq_pos_of_pos hpos]
  calc _ ≤ √(C * m z ^ 2) := le_sqrt_of_sq_le h
    _ = √C * m z := by rw [Real.sqrt_mul hC, Real.sqrt_sq hpos.le]

theorem exists_scaledJetNormSq_inv_le (k : ℕ) {m : ℂ → ℝ} (hm : ContDiffOn ℝ ∞ m originComplement) (hpos : ∀ z ∈ originComplement, 0 < m z) {C : ℝ}
    (hbd : ∀ z ∈ originComplement, scaledJetNormSq k m z ≤ C * m z ^ 2) :
    ∃ C', ∀ z ∈ originComplement, scaledJetNormSq k (fun w => (m w)⁻¹) z ≤ C' * (m z)⁻¹ ^ 2 := by
  set Cg : ℝ := ∑ i ∈ Finset.range (k + 1),
    ‖iteratedFDerivWithin ℝ i (fun x : ℝ => x⁻¹) {0}ᶜ 1‖ with hCg
  set M : ℝ := √C
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hCg0 : 0 ≤ Cg := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(k + 1) * (k ! * Cg * (1 + M) ^ k) ^ 2, fun z hz => ?_⟩
  set a := m z
  have ha : 0 < a := hpos z hz
  set h : ℂ → ℝ := fun w => a⁻¹ * m w
  have hh : ContDiffOn ℝ ∞ h originComplement := contDiffOn_const.mul hm
  have hgh : ContDiffOn ℝ ∞ (fun w => (h w)⁻¹) originComplement :=
    hh.inv fun w hw => (mul_pos (inv_pos.2 ha) (hpos w hw)).ne'
  have e : (fun w => (m w)⁻¹) = a⁻¹ • fun w => (h w)⁻¹ := by
    funext w
    simp only [Pi.smul_apply, smul_eq_mul, h, mul_inv, inv_inv]
    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  rw [e, scaledJetNormSq_smul hgh _ k hz]
  have hz1 : h z = 1 := inv_mul_cancel₀ ha.ne'
  have hl := lengthScale_pos z
  have key : scaledJetNormSq k (fun w => (h w)⁻¹) z ≤ (k + 1) * (k ! * Cg * (1 + M) ^ k) ^ 2 := by
    have := scaledJetNormSq_le_of_forall_le_mul_sqrt (F := fun w => (h w)⁻¹) (k := k) (z := z) (c := k ! * Cg * (1 + M) ^ k)
      (J := 1) zero_le_one fun j hj => ?_
    · simpa using this
    rw [Real.sqrt_one, mul_one]
    have hcomp := norm_iteratedFDerivWithin_comp_le (g := fun x : ℝ => x⁻¹) (f := h) (n := j)
      (s := originComplement) (t := {0}ᶜ) (x := z) (N := ∞) (contDiffOn_inv ℝ) hh (mod_cast le_top)
      isOpen_compl_singleton.uniqueDiffOn isOpen_puncturedPlane.uniqueDiffOn
      (fun w hw => (mul_pos (inv_pos.2 ha) (hpos w hw)).ne') hz (C := Cg) (D := (1 + M) / lengthScale z)
      (fun i hi => by
        rw [hz1]
        exact Finset.single_le_sum (f := fun i => ‖iteratedFDerivWithin ℝ i (fun x : ℝ => x⁻¹) {0}ᶜ 1‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega)))
      (fun i hi1 hij => by
        rw [iteratedFDerivWithin_puncturedPlane_eq hz]
        have e2 : h = a⁻¹ • m := rfl
        rw [e2, iteratedFDeriv_const_smul_apply ((hm.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).of_le
          (mod_cast le_top)), norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha)]
        have t := lengthScale_pow_mul_norm_iteratedFDeriv_le_sqrt_mul (hij.trans hj) (hpos z hz) (hbd z hz)
        have hli := pow_pos hl i
        rw [div_pow]
        rw [le_div_iff₀ hli]
        have h1 : M ≤ (1 + M) ^ i := by
          calc M ≤ 1 + M := by linarith
            _ ≤ (1 + M) ^ i := le_self_pow₀ (by linarith) (by omega)
        calc a⁻¹ * ‖iteratedFDeriv ℝ i m z‖ * lengthScale z ^ i
            = a⁻¹ * (lengthScale z ^ i * ‖iteratedFDeriv ℝ i m z‖) := by ring
          _ ≤ a⁻¹ * (M * a) := mul_le_mul_of_nonneg_left t (inv_pos.2 ha).le
          _ = M := by field_simp
          _ ≤ _ := h1)
    have e3 : ((fun x : ℝ => x⁻¹) ∘ h) = fun w => (h w)⁻¹ := rfl
    rw [e3, iteratedFDerivWithin_puncturedPlane_eq hz] at hcomp
    have hlj := pow_pos hl j
    calc lengthScale z ^ j * ‖iteratedFDeriv ℝ j (fun w => (h w)⁻¹) z‖
        ≤ lengthScale z ^ j * (j ! * Cg * ((1 + M) / lengthScale z) ^ j) := mul_le_mul_of_nonneg_left hcomp hlj.le
      _ = j ! * Cg * (1 + M) ^ j := by rw [div_pow]; field_simp
      _ ≤ k ! * Cg * (1 + M) ^ k := by
          gcongr
          all_goals first | exact_mod_cast Nat.factorial_le hj | linarith
  calc a⁻¹ ^ 2 * scaledJetNormSq k (fun w => (h w)⁻¹) z ≤ a⁻¹ ^ 2 * ((k + 1) * (k ! * Cg * (1 + M) ^ k) ^ 2) :=
        mul_le_mul_of_nonneg_left key (sq_nonneg _)
    _ = _ := by ring

theorem exists_scaledJetNormSq_smul_le (k : ℕ) {m : ℂ → ℝ} (hm : ContDiffOn ℝ ∞ m originComplement) {Cm : ℝ}
    (hbd : ∀ z ∈ originComplement, scaledJetNormSq k m z ≤ Cm * m z ^ 2) :
    ∃ C, ∀ f : ℂ → A, ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement,
      scaledJetNormSq k (fun w => m w • f w) z ≤ C * m z ^ 2 * scaledJetNormSq k f z := by
  obtain ⟨CL, hCL⟩ := exists_scaledJetNormSq_bilinear_le (A := ℝ) (A' := A) (A'' := A) k (ContinuousLinearMap.lsmul ℝ ℝ)
  refine ⟨|CL| * ((k + 1) * |Cm|), fun f hf z hz => ?_⟩
  have h := hCL m f hm hf z hz
  simp only [ContinuousLinearMap.lsmul_apply] at h
  have hs := sum_mul_le_succ_mul k (u := fun i => scaledJetNormSq i m z) (v := fun i => scaledJetNormSq i f z) (X := |Cm| * m z ^ 2)
    (fun i hi => ⟨scaledJetNormSq_nonneg _ _ _, (scaledJetNormSq_mono hi m z).trans ((hbd z hz).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)))⟩)
    (fun i _ => ⟨scaledJetNormSq_nonneg _ _ _, scaledJetNormSq_mono (by omega) f z⟩)
  have hS : 0 ≤ ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i m z * scaledJetNormSq (k - i) f z :=
    Finset.sum_nonneg fun i _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)
  calc _ ≤ CL * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i m z * scaledJetNormSq (k - i) f z := h
    _ ≤ |CL| * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i m z * scaledJetNormSq (k - i) f z :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hS
    _ ≤ |CL| * ((k + 1) * (|Cm| * m z ^ 2 * scaledJetNormSq k f z)) := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ = _ := by ring

theorem exists_scaledJetNormSq_smul_comparable_of_isWeight (k : ℕ) {m : ℂ → ℝ} (hw : IsWeight m) : ∃ C, ∀ f : ℂ → A, ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement,
    scaledJetNormSq k (fun w => m w • f w) z ≤ C * m z ^ 2 * scaledJetNormSq k f z ∧
    m z ^ 2 * scaledJetNormSq k f z ≤ C * scaledJetNormSq k (fun w => m w • f w) z := by
  obtain ⟨Cm, hCm⟩ := hw.scaledJetNormSq_le_sq k
  obtain ⟨C1, hC1⟩ := exists_scaledJetNormSq_smul_le (A := A) k hw.contDiffOn hCm
  have hinvs : ContDiffOn ℝ ∞ (fun w => (m w)⁻¹) originComplement := hw.contDiffOn.inv fun w hw' => (hw.pos w hw').ne'
  obtain ⟨Ci, hCi⟩ := exists_scaledJetNormSq_inv_le k hw.contDiffOn hw.pos hCm
  obtain ⟨C2, hC2⟩ := exists_scaledJetNormSq_smul_le (A := A) k hinvs hCi
  refine ⟨max |C1| |C2|, fun f hf z hz => ⟨?_, ?_⟩⟩
  · calc _ ≤ C1 * m z ^ 2 * scaledJetNormSq k f z := hC1 f hf z hz
      _ ≤ max |C1| |C2| * m z ^ 2 * scaledJetNormSq k f z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (le_max_left _ _)) (sq_nonneg _)) (scaledJetNormSq_nonneg k f z)
  · have hmf : ContDiffOn ℝ ∞ (fun w => m w • f w) originComplement := hw.contDiffOn.smul hf
    have hpz := hw.pos z hz
    have hg : f =ᶠ[𝓝 z] fun w => (m w)⁻¹ • (m w • f w) := by
      filter_upwards [isOpen_puncturedPlane.mem_nhds hz] with w hw'
      rw [smul_smul, inv_mul_cancel₀ (hw.pos w hw').ne', one_smul]
    rw [scaledJetNormSq_congr_of_eventuallyEq k hg]
    have h2 := hC2 (fun w => m w • f w) hmf z hz
    have hJ := scaledJetNormSq_nonneg k (fun w => m w • f w) z
    calc m z ^ 2 * scaledJetNormSq k (fun w => (m w)⁻¹ • (m w • f w)) z
        ≤ m z ^ 2 * (C2 * (m z)⁻¹ ^ 2 * scaledJetNormSq k (fun w => m w • f w) z) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = C2 * scaledJetNormSq k (fun w => m w • f w) z := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) hJ

end ScaledJetNormCalculus
end MonopoleEquations
