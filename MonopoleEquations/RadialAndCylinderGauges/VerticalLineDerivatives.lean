import MonopoleEquations.RadialAndCylinderGauges.ExponentialGaugePullback
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderGaugePullback
open PlanarFieldEquations

theorem hasDerivAt_vertical_line (s θ : ℝ) : HasDerivAt (fun θ : ℝ => (s : ℂ) + θ * Complex.I) Complex.I θ := by
  have := ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).const_add (s : ℂ)
  simpa using this

theorem hasDerivAt_comp_vertical_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℂ → E}
    (hG : Differentiable ℝ G) (s θ : ℝ) :
    HasDerivAt (fun θ : ℝ => G ((s : ℂ) + θ * Complex.I)) (derivAlongImag G ((s : ℂ) + θ * Complex.I)) θ :=
  (hG _).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_vertical_line s θ)

theorem norm_torusExp_mul_sub_le (hA : FrameChangeActionProperties) (hT : TypeClassificationProperties) {G : ℂ → GaugeAmbientAlgebra 2 2} (hGd : ContDiff ℝ ∞ G)
    (hGu : ∀ w, G w ∈ unitary (GaugeAmbientAlgebra 2 2)) (y y' : Fin 4 → ℝ) (a a' : ℂ → GaugeAmbientAlgebra 2 2)
    (hrel : ∀ w, derivAlongImag G w = G w * (a w - InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) - (a' w - InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y')) * G w)
    (s B : ℝ) (hB : ∀ θ : ℝ, ‖a ((s : ℂ) + θ * Complex.I)‖ + ‖a' ((s : ℂ) + θ * Complex.I)‖ ≤ B) :
    ‖torusExp y' (-Real.pi) * G ((s : ℂ) + Real.pi * Complex.I) * torusExp y Real.pi - G s‖ ≤ B * Real.pi := by
  have hA' := hA
  obtain ⟨-, -, -, -, -, -, -, -, -, htU, -, -, hder, -⟩ := hA'
  have hT' := hT
  obtain ⟨-, -, -, -, -, hsm, -⟩ := hT'
  let w : ℝ → ℂ := fun θ => (s : ℂ) + θ * Complex.I
  let H : ℝ → GaugeAmbientAlgebra 2 2 := fun θ => torusExp y' (-θ) * G (w θ) * torusExp y θ
  let D : ℝ → GaugeAmbientAlgebra 2 2 := fun θ => torusExp y' (-θ) * (G (w θ) * a (w θ) - a' (w θ) * G (w θ)) * torusExp y θ
  have hD : ∀ θ, HasDerivAt H (D θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ => torusExp y' (-θ)) ((-1 : ℝ) • (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y') * torusExp y' (-θ))) θ :=
      (hder y' (-θ)).scomp θ (hasDerivAt_neg θ)
    have h2 := hasDerivAt_comp_vertical_line (hGd.differentiable (by simp)) s θ
    have h3 := (h1.mul h2).mul (hder y θ)
    have hc := torusVector_commute_torusExp hA hT y' (-θ)
    refine h3.congr_deriv ?_
    simp only [Pi.mul_apply, D, w, neg_one_smul]
    rw [hrel, neg_mul, hc]
    noncomm_ring
  have hbd : ∀ θ, ‖D θ‖ ≤ B := by
    intro θ
    have e1 := norm_le_one_of_mem_unitary (htU y' (-θ))
    have e2 := norm_le_one_of_mem_unitary (htU y θ)
    have e3 := norm_le_one_of_mem_unitary (hGu (w θ))
    calc ‖D θ‖ ≤ ‖torusExp y' (-θ)‖ * ‖G (w θ) * a (w θ) - a' (w θ) * G (w θ)‖ * ‖torusExp y θ‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * (1 * ‖a (w θ)‖ + ‖a' (w θ)‖ * 1) * 1 := by
          gcongr
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · exact (norm_mul_le _ _).trans (by gcongr)
          · exact (norm_mul_le _ _).trans (by gcongr)
      _ ≤ B := by simpa using hB θ
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := H) (f' := D) (a := 0) (b := Real.pi)
    (fun θ _ => (hD θ).hasDerivWithinAt) (fun θ _ => hbd θ) Real.pi ⟨Real.pi_pos.le, le_rfl⟩
  simpa [H, w, (hsm y).2, (hsm y').2] using this

theorem of_norm_torusExp_conj_imaginaryUnitGauge_sub_le (hA : FrameChangeActionProperties) (hT : TypeClassificationProperties) {Gs : GaugeAmbientAlgebra 2 2} (hGs : Gs ∈ unitary (GaugeAmbientAlgebra 2 2))
    (y y' : Fin 4 → ℝ) (ε : ℝ)
    (h : ‖torusExp y' (-Real.pi) * (star imaginaryUnitGauge * Gs * imaginaryUnitGauge) * torusExp y Real.pi - Gs‖ ≤ ε) :
    |Real.sin (Real.pi * y 0) - Real.sin (Real.pi * y' 0)| ≤ ε ∧
    |Real.sin (Real.pi * y 1) - Real.sin (Real.pi * y' 1)| ≤ ε := by
  obtain ⟨-, -, -, -, -, -, -, -, hnG, htU, -⟩ := hA
  obtain ⟨-, -, -, -, hmul, -⟩ := hT
  set M := imaginaryUnitGauge * torusExp y Real.pi with hM
  set M' := imaginaryUnitGauge * torusExp y' Real.pi with hM'
  have hstar : star M' = torusExp y' (-Real.pi) * star imaginaryUnitGauge := by
    rw [hM', star_mul, (hmul y' y' Real.pi).2.1]
  have hM'u : M' ∈ unitary (GaugeAmbientAlgebra 2 2) := mul_mem hnG (htU y' Real.pi)
  have e : torusExp y' (-Real.pi) * (star imaginaryUnitGauge * Gs * imaginaryUnitGauge) * torusExp y Real.pi = star M' * Gs * M := by
    rw [hstar, hM]; simp only [mul_assoc]
  rw [e] at h
  have h1 : M' * star M' = 1 := Unitary.mul_star_self_of_mem hM'u
  have h2 : Gs * star Gs = 1 := Unitary.mul_star_self_of_mem hGs
  have X_eq : Gs * M * star Gs - M' = M' * (star M' * Gs * M - Gs) * star Gs := by
    calc Gs * M * star Gs - M' = (M' * star M') * Gs * M * star Gs - M' * (Gs * star Gs) := by
          rw [h1, h2]; simp [mul_assoc]
      _ = _ := by noncomm_ring
  have hX : ‖Gs * M * star Gs - M'‖ ≤ ε := by
    rw [X_eq]
    calc ‖M' * (star M' * Gs * M - Gs) * star Gs‖ ≤ ‖M'‖ * ‖star M' * Gs * M - Gs‖ * ‖star Gs‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ε * 1 := by
          have hε : 0 ≤ ε := (norm_nonneg _).trans h
          exact mul_le_mul (mul_le_mul (norm_le_one_of_mem_unitary hM'u) h (norm_nonneg _) zero_le_one)
            (norm_le_one_of_mem_unitary (Unitary.star_mem hGs)) (norm_nonneg _) (by linarith)
      _ = ε := by ring
  have hGn := ((MonopoleEquations.mem_unitary_iff Gs).1 hGs).1
  have hc : ∀ i : Fin 2, |(M.1 i).re - (M'.1 i).re| ≤ ε := by
    intro i
    have := (abs_re_le_norm _).trans ((norm_le_pi_norm (Gs * M * star Gs - M').1 i).trans
      ((norm_fst_le _).trans hX))
    simpa [Quaternion.re_sub, re_mul_mul_star_of_norm_eq_one _ _ (hGn i)] using this
  have h0 := hc 0
  have h1' := hc 1
  simp only [hM, hM', Prod.fst_mul, Pi.mul_apply, imaginaryUnitGauge, torusExp] at h0 h1'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, re_imaginaryUnits_mul_quaternionExpJ] at h0 h1'
  constructor
  · rw [abs_sub_comm]; convert h0 using 2; ring
  · rw [abs_sub_comm]; convert h1' using 2; ring

end CylinderGaugePullback
end MonopoleEquations
