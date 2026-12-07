import MonopoleEquations.ControlledCharts.ControlledChartEstimates
open scoped ContDiff Topology Real RealInnerProductSpace Nat
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable [Fact OrthogonalComplexStructureFacts]

lemma realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ComplexTwoSpace) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  obtain ⟨L, h1, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have := L.symm_apply_apply z
  rw [h1, h2] at this
  exact this

lemma complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  obtain ⟨L, h1, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have := L.apply_symm_apply x
  rw [h1, h2] at this
  exact this

lemma exists_continuousLinearEquiv_complexPairToRealFourSpace : ∃ L : ComplexTwoSpace ≃L[ℝ] RealFourSpace, (L : ComplexTwoSpace → RealFourSpace) = complexPairToRealFourSpace ∧ (L.symm : RealFourSpace → ComplexTwoSpace) = realFourSpaceToComplexPair := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair

lemma realFourSpaceToComplexPair_zero : realFourSpaceToComplexPair 0 = 0 := by
  obtain ⟨L, -, h2⟩ := exists_continuousLinearEquiv_complexPairToRealFourSpace; rw [← h2]; exact map_zero L.symm
lemma complexPairToRealFourSpace_zero : complexPairToRealFourSpace 0 = 0 := by
  obtain ⟨L, h1, -⟩ := exists_continuousLinearEquiv_complexPairToRealFourSpace; rw [← h1]; exact map_zero L

lemma complexPairToRealFourSpace_add (x y : ComplexTwoSpace) : complexPairToRealFourSpace (x + y) = complexPairToRealFourSpace x + complexPairToRealFourSpace y := by
  obtain ⟨L, h1, -⟩ := exists_continuousLinearEquiv_complexPairToRealFourSpace; rw [← h1]; exact map_add L x y
lemma complexPairToRealFourSpace_sub (x y : ComplexTwoSpace) : complexPairToRealFourSpace (x - y) = complexPairToRealFourSpace x - complexPairToRealFourSpace y := by
  obtain ⟨L, h1, -⟩ := exists_continuousLinearEquiv_complexPairToRealFourSpace; rw [← h1]; exact map_sub L x y

lemma complexPairToRealFourSpace_inj {z z' : ComplexTwoSpace} : complexPairToRealFourSpace z = complexPairToRealFourSpace z' ↔ z = z' :=
  ⟨fun h => by rw [← realFourSpaceToComplexPair_complexPairToRealFourSpace z, h, realFourSpaceToComplexPair_complexPairToRealFourSpace], fun h => h ▸ rfl⟩

lemma norm_realFourSpaceToComplexPair_le (x : RealFourSpace) : ‖realFourSpaceToComplexPair x‖ ≤ ‖x‖ := by
  have h0 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_four]
    simp [Real.norm_eq_abs, sq_abs]
  have hx : 0 ≤ ‖x‖ := norm_nonneg _
  have h1 : ‖(⟨x 0, x 1⟩ : ℂ)‖ ≤ ‖x‖ := by
    rw [Complex.norm_def, Complex.normSq_mk]
    apply Real.sqrt_le_iff.mpr
    refine ⟨hx, ?_⟩; nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  have h2 : ‖(⟨x 2, x 3⟩ : ℂ)‖ ≤ ‖x‖ := by
    rw [Complex.norm_def, Complex.normSq_mk]
    apply Real.sqrt_le_iff.mpr
    refine ⟨hx, ?_⟩; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact max_le h1 h2

lemma norm_complexPairToRealFourSpace_le (z : ComplexTwoSpace) : ‖complexPairToRealFourSpace z‖ ≤ 2 * ‖z‖ := by
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have e1 : ‖z.1‖ ^ 2 = z.1.re ^ 2 + z.1.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have e2 : ‖z.2‖ ^ 2 = z.2.re ^ 2 + z.2.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h0 : ‖complexPairToRealFourSpace z‖ ^ 2 = z.1.re ^ 2 + z.1.im ^ 2 + z.2.re ^ 2 + z.2.im ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_four]
    simp [complexPairToRealFourSpace, Real.norm_eq_abs, sq_abs]
  have hz : 0 ≤ ‖z‖ := norm_nonneg _
  nlinarith [norm_nonneg (complexPairToRealFourSpace z), norm_nonneg z.1, norm_nonneg z.2]

lemma realMapOfComplexPairMap_apply (Φ : ComplexTwoSpace → ComplexTwoSpace) (x : RealFourSpace) : realMapOfComplexPairMap Φ x = complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair x)) := rfl

end

lemma contDiff_smoothStep : ContDiff ℝ ∞ smoothStep := Real.smoothTransition.contDiff

lemma exists_norm_iteratedFDeriv_smoothStep_le (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i ≤ n, ∀ x : ℝ, ‖iteratedFDeriv ℝ i smoothStep x‖ ≤ K := by
  have hc : ∀ i : ℕ, Continuous (iteratedFDeriv ℝ i smoothStep) := fun i =>
    contDiff_smoothStep.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hb : ∀ i : ℕ, ∃ K, ∀ x ∈ Icc (-1 : ℝ) 2, ‖iteratedFDeriv ℝ i smoothStep x‖ ≤ K := fun i =>
    (isCompact_Icc.exists_bound_of_continuousOn (hc i).continuousOn)
  choose K hK using hb
  refine ⟨1 + ∑ i ∈ Finset.range (n + 1), |K i|, by positivity, fun i hi x => ?_⟩
  have hKi : |K i| ≤ ∑ i ∈ Finset.range (n + 1), |K i| :=
    Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  by_cases hx : x ∈ Icc (-1 : ℝ) 2
  · have := hK i x hx; linarith [le_abs_self (K i)]
  · rcases i with _ | i
    · rw [norm_iteratedFDeriv_zero]
      have h0 := Real.smoothTransition.nonneg x
      have h1 := Real.smoothTransition.le_one x
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      have : 0 ≤ ∑ i ∈ Finset.range (n + 1), |K i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith
    · have hloc : smoothStep =ᶠ[𝓝 x] fun _ => smoothStep x := by
        simp only [mem_Icc, not_and_or, not_le] at hx
        rcases hx with hx | hx
        · filter_upwards [Iio_mem_nhds (show x < 0 by linarith)] with y hy
          show Real.smoothTransition y = Real.smoothTransition x
          rw [Real.smoothTransition.zero_of_nonpos hy.le, Real.smoothTransition.zero_of_nonpos (by linarith)]
        · filter_upwards [Ioi_mem_nhds (show 1 < x by linarith)] with y hy
          show Real.smoothTransition y = Real.smoothTransition x
          rw [Real.smoothTransition.one_of_one_le hy.le, Real.smoothTransition.one_of_one_le (by linarith)]
      rw [(hloc.iteratedFDeriv ℝ (i + 1)).self_of_nhds, iteratedFDeriv_const_of_ne (by omega)]
      simp only [Pi.zero_apply, norm_zero]
      positivity

lemma norm_iteratedFDeriv_comp_le_factorial_mul {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} {f : E → F} {s : Set E} {t : Set F}
    (hs : IsOpen s) (ht : IsOpen t) (hg : ContDiffOn ℝ ∞ g t) (hf : ContDiffOn ℝ ∞ f s) (hst : MapsTo f s t)
    {x : E} (hx : x ∈ s) {n : ℕ} {C D : ℝ} (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n ! * C * D ^ n := by
  have hgf : ContDiffOn ℝ ∞ (g ∘ f) s := hg.comp hf hst
  rw [← iteratedFDerivWithin_of_isOpen n hs hx]
  refine norm_iteratedFDerivWithin_comp_le hg hf (by exact_mod_cast le_top) ht.uniqueDiffOn hs.uniqueDiffOn hst hx
    (fun i hi => ?_) (fun i h1 hi => ?_)
  · rw [iteratedFDerivWithin_of_isOpen i ht (hst hx)]; exact hC i hi
  · rw [iteratedFDerivWithin_of_isOpen i hs hx]; exact hD i h1 hi

lemma contDiffOn_of_isSmoothNear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {s : Set E} (h : ∀ x ∈ s, IsSmoothNear f x) : ContDiffOn ℝ ∞ f s :=
  fun x hx => (h x hx).self_of_nhds.contDiffWithinAt

section
variable [Fact OrthogonalComplexStructureFacts]

lemma complexStructureCLM_comp_self : complexStructureCLM ∘L complexStructureCLM = -1 := by
  ext1 v
  show complexStructure (complexStructure v) = -v
  exact (Fact.out : OrthogonalComplexStructureFacts).complexStructure_complexStructure v

lemma complexLinearPart_comp_of_comm {A T B : RealFourSpace →L[ℝ] RealFourSpace} (hA : complexStructureCLM ∘L A = A ∘L complexStructureCLM) (hB : complexStructureCLM ∘L B = B ∘L complexStructureCLM) :
    complexLinearPart (A ∘L T ∘L B) = A ∘L complexLinearPart T ∘L B := by
  unfold complexLinearPart
  have : complexStructureCLM ∘L (A ∘L T ∘L B) ∘L complexStructureCLM = A ∘L (complexStructureCLM ∘L T ∘L complexStructureCLM) ∘L B := by
    calc complexStructureCLM ∘L (A ∘L T ∘L B) ∘L complexStructureCLM = (complexStructureCLM ∘L A) ∘L T ∘L (B ∘L complexStructureCLM) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (A ∘L complexStructureCLM) ∘L T ∘L (complexStructureCLM ∘L B) := by rw [hA, hB]
      _ = A ∘L (complexStructureCLM ∘L T ∘L complexStructureCLM) ∘L B := by simp only [ContinuousLinearMap.comp_assoc]
  rw [this]
  ext1 v
  simp [ContinuousLinearMap.comp_apply]

lemma complexLinearPart_eq_self_iff (A : RealFourSpace →L[ℝ] RealFourSpace) : complexLinearPart A = A ↔ complexStructureCLM ∘L A = A ∘L complexStructureCLM := by
  unfold complexLinearPart
  have hJ := complexStructureCLM_comp_self
  constructor
  · intro h
    have h2 : complexStructureCLM ∘L A ∘L complexStructureCLM = -A := by
      have : (2 : ℝ) • ((1 / 2 : ℝ) • (A - complexStructureCLM ∘L A ∘L complexStructureCLM)) = (2 : ℝ) • A := by rw [h]
      rw [smul_smul] at this
      norm_num at this
      have := congrArg (fun X => X - A) this
      simp only at this
      rw [two_smul] at this
      have h3 : A - complexStructureCLM ∘L A ∘L complexStructureCLM - A = -(complexStructureCLM ∘L A ∘L complexStructureCLM) := by abel
      rw [h3] at this
      have h4 : A + A - A = A := by abel
      rw [h4] at this
      rw [← neg_neg (complexStructureCLM ∘L A ∘L complexStructureCLM), this]
    calc complexStructureCLM ∘L A = complexStructureCLM ∘L A ∘L (complexStructureCLM ∘L (-complexStructureCLM)) := by
          rw [ContinuousLinearMap.comp_neg, hJ, neg_neg]; ext1 v; rfl
      _ = -((complexStructureCLM ∘L A ∘L complexStructureCLM) ∘L complexStructureCLM) := by
          simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_assoc]
      _ = A ∘L complexStructureCLM := by rw [h2]; simp
  · intro h
    have : complexStructureCLM ∘L A ∘L complexStructureCLM = -A := by
      rw [← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_assoc, hJ]; ext1 v; simp
    rw [this, sub_neg_eq_add, ← two_smul ℝ A, smul_smul]; norm_num

end

lemma pow_mul_exp_neg_le_factorial_div (n : ℕ) {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    a ^ n * Real.exp (-(c * a)) ≤ n ! / c ^ n := by
  have h := Real.pow_div_factorial_le_exp (c * a) (by positivity) n
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have hcn : 0 < c ^ n := pow_pos hc n
  rw [le_div_iff₀ hcn]
  rw [div_le_iff₀ hf, mul_pow] at h
  have he : Real.exp (-(c * a)) * Real.exp (c * a) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-(c * a))
  calc a ^ n * Real.exp (-(c * a)) * c ^ n = (c ^ n * a ^ n) * Real.exp (-(c * a)) := by ring
    _ ≤ (Real.exp (c * a) * n !) * Real.exp (-(c * a)) := by gcongr
    _ = n ! := by rw [mul_comm (Real.exp (c * a)), mul_assoc, mul_comm (Real.exp (c * a)), he, mul_one]

end MonopoleEquations.TubeChartEstimates
