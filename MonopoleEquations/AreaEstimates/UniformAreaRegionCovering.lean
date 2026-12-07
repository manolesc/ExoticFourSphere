import MonopoleEquations.AreaEstimates.LatticeReductionMeasurability
open scoped Manifold ContDiff Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.EarlyTimeAreaBound
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem eq_of_localCoordAtOne_eq {u v : ℂ} (hu : u + 1 ≠ 0) (hv : v + 1 ≠ 0) (h : localCoordAtOne u = localCoordAtOne v) : u = v := by
  unfold localCoordAtOne at h; rw [div_eq_div_iff hu hv] at h; linear_combination h / 4

theorem norm_lt_one_of_norm_localCoordAtOne_exp_lt (hath : TwoArtanhHalfProperties) {W : ℂ} (him : |W.im| ≤ π) (hz : localCoordAtOne (exp W) ≠ 0)
    (hs : ‖localCoordAtOne (exp W)‖ < 1 / 10) : ‖W‖ < 1 := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = localCoordAtOne (exp W) := ⟨_, rfl⟩
  rw [← hζ] at hz hs
  obtain ⟨hr, -, -⟩ := hath.localCoord_exp_twoArtanhHalf ζ (by linarith)
  have hu : exp W + 1 ≠ 0 := fun h => hz (by rw [hζ]; unfold localCoordAtOne; rw [h, div_zero])
  have hv : exp (twoArtanhHalf ζ) + 1 ≠ 0 := fun h => hz (by rw [← hr]; unfold localCoordAtOne; rw [h, div_zero])
  have heq : exp (twoArtanhHalf ζ) = exp W := eq_of_localCoordAtOne_eq hv hu (hr.trans hζ)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq.symm
  have ha : ‖twoArtanhHalf ζ‖ ≤ 3 / 2 * ‖ζ‖ := (hath.norm_twoArtanhHalf_bounds ζ (by linarith)).2
  have hai : |(twoArtanhHalf ζ).im| ≤ ‖twoArtanhHalf ζ‖ := Complex.abs_im_le_norm _
  have him2 : W.im = (twoArtanhHalf ζ).im + n * (2 * π) := by
    rw [hn]; simp [Complex.mul_im]
  have hn0 : n = 0 := by
    have hpi := Real.pi_gt_three
    rw [abs_le] at him hai
    rcases lt_trichotomy n 0 with h | h | h
    · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith
    · exact h
    · have h' : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  rw [hn, hn0]; simp only [Int.cast_zero, zero_mul, add_zero]; linarith

theorem regions_cover_of_abs_im_le_pi (hath : TwoArtanhHalfProperties) {s3 l : ℝ} (hs3 : 20 ≤ s3) {W : ℂ} (him : |W.im| ≤ π) :
    s3 + 1 ≤ 2 * |W.re| ∨
    (‖W‖ < 1 ∧ W ≠ 0 ∧ s3 + 1 ≤ -logNorm (localCoordAtOne (exp W)) ∧ -logNorm (localCoordAtOne (exp W)) ≤ 2 * l - (s3 + 1)) ∨
    (2 * |W.re| ≤ s3 + 1 ∧ W ≠ 0 ∧ -logNorm (localCoordAtOne (exp W)) ≤ s3 + 1) ∨
    (‖W‖ < 1 ∧ (W = 0 ∨ 2 * l - (s3 + 1) ≤ -logNorm (localCoordAtOne (exp W)))) := by
  by_cases h1 : s3 + 1 ≤ 2 * |W.re|
  · exact Or.inl h1
  push_neg at h1
  by_cases h0 : W = 0
  · exact Or.inr (Or.inr (Or.inr ⟨by simp [h0], Or.inl h0⟩))
  by_cases h2 : -logNorm (localCoordAtOne (exp W)) ≤ s3 + 1
  · exact Or.inr (Or.inr (Or.inl ⟨h1.le, h0, h2⟩))
  push_neg at h2
  have hW : ‖W‖ < 1 := by
    have hlg : logNorm (localCoordAtOne (exp W)) < -21 := by linarith
    have hz : localCoordAtOne (exp W) ≠ 0 := by
      intro h; rw [h] at hlg; simp [logNorm] at hlg; linarith
    have hpos : 0 < ‖localCoordAtOne (exp W)‖ := norm_pos_iff.2 hz
    have hlt : ‖localCoordAtOne (exp W)‖ < Real.exp (-21) := (Real.log_lt_iff_lt_exp hpos).1 hlg
    have he : Real.exp (-21) < 1 / 10 := by
      have := Real.add_one_le_exp 21
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    exact norm_lt_one_of_norm_localCoordAtOne_exp_lt hath him hz (hlt.trans he)
  by_cases h3 : -logNorm (localCoordAtOne (exp W)) ≤ 2 * l - (s3 + 1)
  · exact Or.inr (Or.inl ⟨hW, h0, h2.le, h3⟩)
  · push_neg at h3; exact Or.inr (Or.inr (Or.inr ⟨hW, Or.inr h3.le⟩))

theorem ofReal_add_add_add_le (a b c d : ℝ) : ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c + ENNReal.ofReal d ≤
    ENNReal.ofReal (max a 0 + max b 0 + max c 0 + max d 0) := by
  have ha := le_max_right a 0; have hb := le_max_right b 0
  have hc := le_max_right c 0; have hd := le_max_right d 0
  calc _ ≤ ENNReal.ofReal (max a 0) + ENNReal.ofReal (max b 0) + ENNReal.ofReal (max c 0) +
        ENNReal.ofReal (max d 0) := by
        gcongr <;> exact le_max_left _ _
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) hd, ENNReal.ofReal_add (by positivity) hc,
          ENNReal.ofReal_add ha hb]

theorem setLIntegral_union_union_union_le {f : ℂ → ℝ≥0∞} (s1 s2 s3 s4 : Set ℂ) :
    ∫⁻ x in s1 ∪ s2 ∪ s3 ∪ s4, f x ≤ (∫⁻ x in s1, f x) + (∫⁻ x in s2, f x) + (∫⁻ x in s3, f x) +
      ∫⁻ x in s4, f x := by
  calc _ ≤ (∫⁻ x in s1 ∪ s2 ∪ s3, f x) + ∫⁻ x in s4, f x := lintegral_union_le f _ _
    _ ≤ (∫⁻ x in s1 ∪ s2, f x) + (∫⁻ x in s3, f x) + ∫⁻ x in s4, f x :=
        add_le_add (lintegral_union_le f _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (lintegral_union_le f _ _) le_rfl) le_rfl

theorem exists_lintegral_areaDensity_baseBound_le_of_neg (P : LengthIndependentData) (hP : P.StandardHypotheses) (hath : TwoArtanhHalfProperties) (hN : P.InitialAreaBoundFarRe ∧ P.InitialAreaBoundNeck) (h23 : P.InitialAreaBoundCentral)
    (h13 : P.InitialAreaBoundDeepCusp) (b2 : ℝ) : ∃ C : ℝ, ∀ t τ, P.InScaleRange t → τ < 0 →
      ∫⁻ x in P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b2}, P.areaDensity t τ P.baseBound x ≤ ENNReal.ofReal C := by
  obtain ⟨C1, h1⟩ := hN.1
  obtain ⟨C2, h2⟩ := hN.2
  obtain ⟨C3, h3⟩ := h23
  obtain ⟨C4, h4⟩ := h13 b2
  refine ⟨max C1 0 + max C2 0 + max C3 0 + max C4 0, fun t τ ht hτ => ?_⟩
  have ok := hP.isAdmissible
  have hll : P.baseModulus ≤ P.rampedModulus τ := (hP.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1
  have hl10 : 10 < P.rampedModulus τ := lt_of_lt_of_le (ten_lt_baseModulus P ok) hll
  have hs3 : 20 ≤ P.constants.terminalDepth := by have := ok.twenty_le_initialDepth; have := ok.initialDepth_add_two_le_terminalDepth; linarith
  obtain ⟨g, hg⟩ := hP.coordinateFamilySpec.isSmoothDiffeoFamily_twistedCoordinate
  have hW0 : ContDiff ℝ ∞ (P.twistedCoordinate (P.rampedModulus τ) 1) := by
    have hc : ContDiff ℝ ∞ fun x : ℂ => (((P.rampedModulus τ, (1 : ℝ)), x) : (ℝ × ℝ) × ℂ) := by fun_prop
    have := hg.contDiffOn_map.comp_contDiff hc fun x => ⟨show 10 < P.rampedModulus τ from hl10, mem_univ _⟩
    convert this using 1
    funext x; rfl
  have hinj : Function.Injective (P.twistedCoordinate (P.rampedModulus τ) 1) := fun x y hxy => by
    have ex : g (P.rampedModulus τ, 1) (P.twistedCoordinate (P.rampedModulus τ) 1 x) = x := hg.left_inv (P.rampedModulus τ, 1) hl10 x
    have ey : g (P.rampedModulus τ, 1) (P.twistedCoordinate (P.rampedModulus τ) 1 y) = y := hg.left_inv (P.rampedModulus τ, 1) hl10 y
    rw [← ex, ← ey, hxy]
  have hZ : P.complexCoordinate τ P.baseBound = P.twistedCoordinate (P.rampedModulus τ) 1 :=
    funext fun x => (hP.coordinateFamilySpec.complexCoordinate_eq_of_small_time τ P.baseBound (by linarith) x).1 (by linarith)
  have h0 : smoothStep (τ - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hden : ∀ x, P.areaDensity t τ P.baseBound x = ENNReal.ofReal |(fderiv ℝ (P.twistedCoordinate (P.rampedModulus τ) 1) x).det| *
      ENNReal.ofReal (Real.exp (initialDensity P.constants (P.rampedModulus τ) t (P.twistedCoordinate (P.rampedModulus τ) 1 x))) := by
    intro x
    have hU : P.density t τ P.baseBound x = initialDensity P.constants (P.rampedModulus τ) t (P.twistedCoordinate (P.rampedModulus τ) 1 x) := by
      unfold LengthIndependentData.density; rw [h0]; ring
    rw [LengthIndependentData.areaDensity, hU, hZ, mul_comm, ENNReal.ofReal_mul (abs_nonneg _)]
  have hmeasS := measurableSet_densityRegion_inter_cuspDepth_le P hP.cuspDepthProperties.contDiffOn_cuspDepth.continuousOn t b2
  have himg : P.twistedCoordinate (P.rampedModulus τ) 1 '' (P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b2}) ⊆
      fundamentalRectangle (P.rampedModulus τ) ∩ offPunctures (P.rampedModulus τ) ∩ {W | P.constants.terminalDepth + 1 ≤ 2 * |W.re|} ∪
      fundamentalRectangle (P.rampedModulus τ) ∩ offPunctures (P.rampedModulus τ) ∩ {W | ‖W‖ < 1 ∧ W ≠ 0 ∧ P.constants.terminalDepth + 1 ≤ -logNorm (localCoordAtOne (exp W)) ∧
        -logNorm (localCoordAtOne (exp W)) ≤ 2 * P.rampedModulus τ - (P.constants.terminalDepth + 1)} ∪
      fundamentalRectangle (P.rampedModulus τ) ∩ offPunctures (P.rampedModulus τ) ∩ {W | 2 * |W.re| ≤ P.constants.terminalDepth + 1 ∧ W ≠ 0 ∧ -logNorm (localCoordAtOne (exp W)) ≤ P.constants.terminalDepth + 1} ∪
      fundamentalRectangle (P.rampedModulus τ) ∩ offPunctures (P.rampedModulus τ) ∩ {W | ‖W‖ < 1 ∧ (W = 0 ∨ 2 * P.rampedModulus τ - (P.constants.terminalDepth + 1) ≤ -logNorm (localCoordAtOne (exp W))) ∧
        cuspDepth P.constants (P.rampedModulus τ) W ≤ b2 ∧ t * (P.constants.lengthOffset + cuspDepth P.constants (P.rampedModulus τ) W) ≤ 1 / 2} := by
    rintro _ ⟨x, ⟨⟨⟨hF, hSf⟩, htc⟩, hb⟩, rfl⟩
    have hdk := hP.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint (P.rampedModulus τ) 1 hl10 x 0 0
    have hF' : P.twistedCoordinate (P.rampedModulus τ) 1 x ∈ fundamentalRectangle (P.rampedModulus τ) := ⟨hdk.2.1.trans hF.1, hdk.2.2.1.trans hF.2⟩
    have hSf' : P.twistedCoordinate (P.rampedModulus τ) 1 x ∈ offPunctures (P.rampedModulus τ) := hdk.2.2.2.2.2.1.2 hSf
    have hbe : cuspDepth P.constants (P.rampedModulus τ) (P.twistedCoordinate (P.rampedModulus τ) 1 x) = P.cuspDepthOfData x := (hP.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate (P.rampedModulus τ) 1 hl10 x).2.2
    have him := (abs_re_le_and_abs_im_le_of_mem_fundamentalRectangle (by linarith) hF').2
    rcases regions_cover_of_abs_im_le_pi hath (l := P.rampedModulus τ) hs3 him with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨⟨hF', hSf'⟩, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨hF', hSf'⟩, h⟩))
    · exact Or.inl (Or.inr ⟨⟨hF', hSf'⟩, h⟩)
    · refine Or.inr ⟨⟨hF', hSf'⟩, h.1, h.2, ?_, ?_⟩
      · rw [hbe]; exact hb
      · rw [hbe]; exact htc
  calc ∫⁻ x in P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b2}, P.areaDensity t τ P.baseBound x
      = ∫⁻ x in P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b2}, ENNReal.ofReal |(fderiv ℝ (P.twistedCoordinate (P.rampedModulus τ) 1) x).det| *
          (fun W => ENNReal.ofReal (Real.exp (initialDensity P.constants (P.rampedModulus τ) t W))) (P.twistedCoordinate (P.rampedModulus τ) 1 x) :=
        lintegral_congr fun x => hden x
    _ = ∫⁻ W in P.twistedCoordinate (P.rampedModulus τ) 1 '' (P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b2}),
          ENNReal.ofReal (Real.exp (initialDensity P.constants (P.rampedModulus τ) t W)) :=
        (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hmeasS
          (fun x _ => ((hW0.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt) hinj.injOn (fun W => ENNReal.ofReal (Real.exp (initialDensity P.constants (P.rampedModulus τ) t W)))).symm
    _ ≤ _ := lintegral_mono_set himg
    _ ≤ _ := setLIntegral_union_union_union_le _ _ _ _
    _ ≤ ENNReal.ofReal C1 + ENNReal.ofReal C2 + ENNReal.ofReal C3 + ENNReal.ofReal C4 := by
        exact add_le_add (add_le_add (add_le_add (h1 t (P.rampedModulus τ) ht hll) (h2 t (P.rampedModulus τ) ht hll))
          (h3 t (P.rampedModulus τ) ht hll)) (h4 t (P.rampedModulus τ) ht hll)
    _ ≤ _ := ofReal_add_add_add_le _ _ _ _

end MonopoleEquations.EarlyTimeAreaBound
