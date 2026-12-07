import MonopoleEquations.NeckSplicingLimits.WeightedIntegralInequalities
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleIntegralEstimates
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem flat_isSmoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem flat_volumeDensity (x : RealFourSpace) : Frame.flat.volumeDensity x = 1 := by
  simp [Frame.volumeDensity, Frame.flat, ContinuousLinearMap.det, LinearMap.det_id]

theorem eventually_continuousOn_norm_sub_le_of_tendstoSmoothLocally [h : Fact TendstoSmoothLocallyProperties] {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {l : Filter ι} {U Q : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W}
    (hf : TendstoSmoothLocally l U f g) (hQU : Q ⊆ U) (hQ : IsCompact Q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ContinuousOn (f n) Q ∧ ∀ y ∈ Q, ‖f n y - g y‖ ≤ ε := by
  obtain ⟨h1, h2⟩ := ((h.out ι RealFourSpace W U f g).1 l hf).2.2.2.1 Q hQU hQ
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 ε hε, h2] with n a ⟨O, _, hO, b⟩
  exact ⟨b.continuousOn.mono hO, fun y hy => by rw [← dist_eq_norm, dist_comm]; exact (a y hy).le⟩

theorem eventually_close_to_flat_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] [hA : Fact TendstoSmoothLocallyClosureProperties] [hC : Fact ConnectionContinuousDependence] [hL : Fact EquationsPassToSmoothLimit]
    (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {ι : Type} (l : Ultrafilter ι) {U Q : Set RealFourSpace} {e : ι → Frame}
    {A : ι → GaugePotential r s} {A₀ : GaugePotential r s} (he : TendstoSmoothLocally (l : Filter ι) U e Frame.flat)
    (hAc : TendstoSmoothLocally (l : Filter ι) U A A₀) (hQU : Q ⊆ U) (hQ : IsCompact Q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (l : Filter ι), ContinuousOn (e n).volumeDensity Q ∧ ∀ y ∈ Q, ‖e n y - Frame.flat y‖ ≤ ε ∧
      ‖P.targetFiberConnection (e n) (A n) y - P.targetFiberConnection Frame.flat A₀ y‖ ≤ ε ∧ |(e n).volumeDensity y - 1| ≤ ε := by
  have hU := he.isOpen
  have c1 := (hC.out r s V P (fun _ => 0) hP ι l U e Frame.flat A A₀ (flat_isSmoothOn hU) he hAc).2.2.1
  have z : TendstoSmoothLocally (l : Filter ι) U (fun _ : ι => fun _ : RealFourSpace => (0 : V)) (fun _ => 0) :=
    (hA.out ι RealFourSpace V V V l U).2.1 _ hU contDiffOn_const
  have c2 := (hL.out r s V P (fun _ => 0) hP ι l (fun n => ⟨U, e n, A n, fun _ => 0⟩)
    ⟨U, Frame.flat, A₀, fun _ => 0⟩ (flat_isSmoothOn hU) he hAc z).2.2.2.2.2.1
  filter_upwards [eventually_continuousOn_norm_sub_le_of_tendstoSmoothLocally he hQU hQ hε, eventually_continuousOn_norm_sub_le_of_tendstoSmoothLocally c1 hQU hQ hε, eventually_continuousOn_norm_sub_le_of_tendstoSmoothLocally c2 hQU hQ hε] with n a b c
  refine ⟨c.1, fun y hy => ⟨a.2 y hy, b.2 y hy, ?_⟩⟩
  have := c.2 y hy
  simpa only [flat_volumeDensity, Real.norm_eq_abs] using this

theorem norm_adjointChiralCodiffOperator_smul_le [Fact DeformationOperatorIsCovariantFirstOrder] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (e : Frame) (A A₀ : GaugePotential r s) {β : RealFourSpace → ℝ}
    {χ : RealFourSpace → DeformationTargetFiber r s V} {y : RealFourSpace} {M ε : ℝ} (hβ : DifferentiableAt ℝ β y) (hχ : DifferentiableAt ℝ χ y)
    (h01 : 0 ≤ β y ∧ β y ≤ 1) (h0 : P.adjointChiralCodiffOperator Frame.flat A₀ χ y = 0) (hM : ‖fderiv ℝ χ y‖ + ‖χ y‖ ≤ M)
    (hε : ε ≤ 1) (h1 : ‖e y - Frame.flat y‖ ≤ ε)
    (h2 : ‖P.targetFiberConnection e A y - P.targetFiberConnection Frame.flat A₀ y‖ ≤ ε) :
    ‖P.adjointChiralCodiffOperator e A (fun x => β x • χ x) y‖ ≤
      BubbleRescaling.symbolNormSum P * M * ε + 2 * BubbleRescaling.symbolNormSum P * (‖χ y‖ * ‖fderiv ℝ β y‖) := by
  have k1 := BubbleRescaling.norm_adjointChiralCodiffOperator_smul_le P hP e A hβ hχ
  have k2 := BubbleRescaling.norm_adjointChiralCodiffOperator_sub_le P hP e Frame.flat A A₀ hχ
  rw [h0, sub_zero] at k2
  have c0 := BubbleRescaling.symbolNormSum_nonneg P
  have he : ‖e y‖ ≤ 2 := by
    have : ‖e y‖ ≤ ‖e y - Frame.flat y‖ + ‖Frame.flat y‖ := by
      simpa using norm_add_le (e y - Frame.flat y) (Frame.flat y)
    have h3 : ‖Frame.flat y‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  have k3 : ‖fderiv ℝ χ y‖ * ‖e y - Frame.flat y‖ +
      ‖P.targetFiberConnection e A y - P.targetFiberConnection Frame.flat A₀ y‖ * ‖χ y‖ ≤ M * ε := by
    have a1 : ‖fderiv ℝ χ y‖ * ‖e y - Frame.flat y‖ ≤ ‖fderiv ℝ χ y‖ * ε := by gcongr
    have a2 : ‖P.targetFiberConnection e A y - P.targetFiberConnection Frame.flat A₀ y‖ * ‖χ y‖ ≤ ε * ‖χ y‖ := by gcongr
    have a3 : (‖fderiv ℝ χ y‖ + ‖χ y‖) * ε ≤ M * ε :=
      mul_le_mul_of_nonneg_right hM ((norm_nonneg _).trans h1)
    linarith
  have k4 : |β y| * ‖P.adjointChiralCodiffOperator e A χ y‖ ≤ BubbleRescaling.symbolNormSum P * M * ε := by
    rw [abs_of_nonneg h01.1]
    calc β y * ‖P.adjointChiralCodiffOperator e A χ y‖ ≤ 1 * ‖P.adjointChiralCodiffOperator e A χ y‖ := by gcongr; exact h01.2
      _ ≤ BubbleRescaling.symbolNormSum P * (M * ε) := by rw [one_mul]; exact k2.trans (by gcongr)
      _ = _ := by ring
  have k5 : BubbleRescaling.symbolNormSum P * (‖fderiv ℝ β y‖ * ‖e y‖) * ‖χ y‖ ≤
      BubbleRescaling.symbolNormSum P * (‖fderiv ℝ β y‖ * 2) * ‖χ y‖ := by gcongr
  linarith

end BubbleIntegralEstimates
open BubbleIntegralEstimates

theorem bubbleKernelCutoffEstimate_of_existsBubbleCutoff [Fact ExistsBubbleCutoff] [Fact DeformationOperatorIsCovariantFirstOrder] [Fact ConnectionContinuousDependence] [Fact TendstoSmoothLocallyProperties] [Fact TendstoSmoothLocallyClosureProperties]
    [Fact EquationsPassToSmoothLimit] : BubbleKernelCutoffEstimate := by
  intro r s V _ _ _ P τ hP ι l K e A A₀ J _ ψ hK hA₀ he hA hψ η hη
  set f : RealFourSpace → ℝ := fun y => ∑ j, ‖ψ j y‖ ^ 2 with hf
  have fint : Integrable f := integrable_finsetSum _ fun j _ => (hψ j).2.2
  have f0 : ∀ y, 0 ≤ f y := fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have fj : ∀ j y, ‖ψ j y‖ ^ 2 ≤ f y := fun j y =>
    Finset.single_le_sum (f := fun j => ‖ψ j y‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  obtain ⟨C, hC⟩ := (Fact.out : ExistsBubbleCutoff) K hK
  set c := BubbleRescaling.symbolNormSum P with hc
  have hη4 : 0 < η ^ 4 / 2 := by positivity
  obtain ⟨t1, t1p, t11, ht1⟩ := exists_pos_le_one_mul_le (64 * (2 * c) ^ 4 * C) hη4
  set t := min t1 (η / 2) with ht
  have tp : 0 < t := lt_min t1p (by positivity)
  obtain ⟨β, βs, βc, βK, β01, βC, βf⟩ := hC f fint f0 t tp
  set Q := tsupport β with hQd
  set S := tsupport (fderiv ℝ β) with hSd
  have hQ : IsCompact Q := βc
  have hSQ : S ⊆ Q := tsupport_fderiv_subset ℝ
  have hS : IsCompact S := hQ.of_isClosed_subset (isClosed_tsupport _) hSQ
  have ψc : ∀ j, Continuous (ψ j) := fun j => (hψ j).1.continuous
  have ψd : ∀ j, Continuous (fderiv ℝ (ψ j)) := fun j => (hψ j).1.continuous_fderiv (by simp)
  have βd : Continuous (fderiv ℝ β) := βs.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn
    (f := fun y => ∑ j, (‖fderiv ℝ (ψ j) y‖ + ‖ψ j y‖))
    (continuous_finsetSum _ fun j _ => (ψd j).norm.add (ψc j).norm).continuousOn
  have hMj : ∀ j, ∀ y ∈ Q, ‖fderiv ℝ (ψ j) y‖ + ‖ψ j y‖ ≤ M := fun j y hy =>
    (Finset.single_le_sum (f := fun j => ‖fderiv ℝ (ψ j) y‖ + ‖ψ j y‖) (fun _ _ => by positivity)
      (Finset.mem_univ j)).trans ((le_abs_self _).trans (hM y hy))
  set m := ∫ _ in Q, (1 : ℝ) with hm
  obtain ⟨ε1, ε1p, ε11, hε1⟩ := exists_pos_le_one_mul_le (64 * m ^ 3 * (c * M) ^ 4) hη4
  obtain ⟨ε2, ε2p, ε21, hε2⟩ := exists_pos_le_one_mul_le (∫ y, f y) (half_pos hη)
  set ε := min ε1 ε2 with hε
  have εp : 0 < ε := lt_min ε1p ε2p
  have ε1' : ε ≤ 1 := (min_le_left _ _).trans ε11
  set Z := {y | β y = 1}ᶜ ∪ S with hZd
  have hZ : MeasurableSet Z :=
    ((isClosed_eq βs.continuous continuous_const).measurableSet.compl).union
      (isClosed_tsupport _).measurableSet
  have gr : ∀ (w G : RealFourSpace → ℝ), ContinuousOn w Q → (∀ y ∈ Q, |w y - 1| ≤ ε) → Continuous G →
      (∀ y, |G y| ≤ f y) → |(∫ y in Q, β y * (β y * G y) * w y) - ∫ y, G y| ≤ η := by
    intro w G hw hw1 hG hGf
    have := abs_integral_mul_cutoff_weight_sub_le hZ εp.le βs.continuous βc β01 (fun y hy => Or.inl hy) hG fint hGf hw hw1
    have a1 := hε2 ε εp.le (min_le_right _ _)
    have a2 : t ≤ η / 2 := min_le_right _ _
    linarith
  have ip : ∀ i j y, ‖ψ i y‖ * ‖ψ j y‖ ≤ f y := by
    intro i j y
    nlinarith [fj i y, fj j y, sq_nonneg (‖ψ i y‖ - ‖ψ j y‖)]
  refine ⟨β, βs, βc, βK, ?_⟩
  filter_upwards [eventually_close_to_flat_of_tendstoSmoothLocally P hP l he hA βK hQ εp] with n hn
  obtain ⟨wc, hn⟩ := hn
  have w0 : ∀ y, 0 ≤ (e n).volumeDensity y := fun y => inv_nonneg.2 (abs_nonneg _)
  refine ⟨fun j u hu => ?_, fun i j => ⟨?_, ?_⟩⟩
  · have N0 : 0 ≤ ∫ y in Q, ‖u y‖ ^ 4 * (e n).volumeDensity y :=
      integral_nonneg fun x => mul_nonneg (by positivity) (w0 x)
    refine (pow_four_setIntegral_inner_weight_le (δ := c * M * ε) (c := 2 * c) (C := C) (t := t) (p := fun y => ‖ψ j y‖)
      (b := fun y => ‖fderiv ℝ β y‖) hQ hS hSQ (ψc j).norm.continuousOn βd.norm.continuousOn hu wc w0
      (fun x hx => by have := abs_le.1 (hn x hx).2.2; linarith)
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
      (fun x hx => norm_adjointChiralCodiffOperator_smul_le P hP (e n) (A n) A₀ (βs.differentiable (by simp) x)
        ((hψ j).1.differentiable (by simp) x) (β01 x) ((hψ j).2.1 x) (hMj j x hx) ε1' (hn x hx).1
        (hn x hx).2.1) ?_ ?_).trans (mul_le_mul_of_nonneg_right ?_ N0)
    · refine (setIntegral_le_integral ?_ (Eventually.of_forall fun y => by positivity)).trans βC
      exact (βd.norm.pow 4).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hS fun y hy => by
          by_contra h
          exact hy (by simp [image_eq_zero_of_notMem_tsupport h]))
    · refine le_trans ?_ βf
      refine (setIntegral_mono_on (hψ j).2.2.integrableOn fint.integrableOn hS.measurableSet
        fun y _ => fj j y).trans ?_
      exact setIntegral_mono_set fint.integrableOn (Eventually.of_forall f0)
        (subset_union_right : S ⊆ Z).eventuallyLE
    · have a1 := hε1 (ε ^ 4) (by positivity) ((pow_le_of_le_one εp.le ε1' (by norm_num)).trans (min_le_left _ _))
      have t1' : t ≤ 1 := (min_le_left _ _).trans t11
      have a2 := ht1 (t ^ 2) (by positivity) ((pow_le_of_le_one tp.le t1' (by norm_num)).trans (min_le_left _ _))
      have e1 : 64 * m ^ 3 * (c * M * ε) ^ 4 = 64 * m ^ 3 * (c * M) ^ 4 * ε ^ 4 := by ring
      rw [e1]; linarith
  · simp only [WithLp.smul_fst, real_inner_smul_left, real_inner_smul_right]
    exact gr _ _ wc (fun y hy => (hn y hy).2.2)
      (Continuous.inner (by have := ψc i; fun_prop) (by have := ψc j; fun_prop)) fun y =>
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul (WithLp.norm_fst_le _ _) (WithLp.norm_fst_le _ _)
        (norm_nonneg _) (norm_nonneg _))).trans (ip i j y)
  · simp only [WithLp.smul_snd, real_inner_smul_left, real_inner_smul_right]
    exact gr _ _ wc (fun y hy => (hn y hy).2.2)
      (Continuous.inner (by have := ψc i; fun_prop) (by have := ψc j; fun_prop)) fun y =>
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul (WithLp.norm_snd_le _ _) (WithLp.norm_snd_le _ _)
        (norm_nonneg _) (norm_nonneg _))).trans (ip i j y)

instance instFactBubbleEstimates
    [Fact ExistsBubbleCutoff] [Fact DeformationOperatorIsCovariantFirstOrder] [Fact ConnectionContinuousDependence] [Fact TendstoSmoothLocallyProperties] [Fact TendstoSmoothLocallyClosureProperties]
    [Fact EquationsPassToSmoothLimit] : Fact BubbleKernelCutoffEstimate := ⟨bubbleKernelCutoffEstimate_of_existsBubbleCutoff⟩

end MonopoleEquations
