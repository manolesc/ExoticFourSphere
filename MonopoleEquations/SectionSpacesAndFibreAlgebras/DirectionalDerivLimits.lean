import MonopoleEquations.SectionSpacesAndFibreAlgebras.DirectionalDerivIntegrationByParts
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace DirectionalDerivIntegration

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem tendsto_integral_inner_directionalDeriv_zero {ψ : RealFourSpace → ℝ} {U K' : Set RealFourSpace} (hU : IsOpen U) (hK' : IsCompact K')
    (hK'U : K' ⊆ U) (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ K')
    (g : ℕ → RealFourSpace → W) (hg : ∀ n, ContDiffOn ℝ ∞ (g n) U) (v : RealFourSpace)
    (hA : Tendsto (fun n => ∫ x in K', ‖g n x‖ ^ 2) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun n => ∫ x, ψ x * ⟪directionalDeriv (g n) v x, directionalDeriv (g m) v x⟫) atTop (𝓝 0) := by
  set Φ : RealFourSpace → W := directionalDeriv (fun y => ψ y • directionalDeriv (g m) v y) v with hΦ
  have hsU : tsupport ψ ⊆ U := hs.trans hK'U
  have hGm : ContDiff ℝ ∞ (fun y => ψ y • directionalDeriv (g m) v y) :=
    contDiff_smul_of_tsupport_subset hU hψ hsU (contDiffOn_directionalDeriv hU (hg m) v)
  have hΦc : Continuous Φ := (hGm.continuous_fderiv (by simp)).clm_apply continuous_const
  have hΦ0 : ∀ x, x ∉ K' → Φ x = 0 := fun x hx => by
    have : x ∉ tsupport (fun y => ψ y • directionalDeriv (g m) v y) :=
      fun h' => hx (hs (tsupport_smul_subset_left _ _ h'))
    have h0 := fderiv_of_notMem_tsupport ℝ this
    simp only [hΦ, directionalDeriv] at h0 ⊢
    simp [h0]
  obtain ⟨C, hC⟩ := hΦc.bounded_above_of_compact_support (HasCompactSupport.intro hK' hΦ0)
  have hL1 := tendsto_setIntegral_zero_of_sq hK' (fun n x => ‖g n x‖) (fun n x => norm_nonneg _)
    (fun n => ((hg n).continuousOn.mono hK'U).norm) hA
  have heq : ∀ n, ∫ x, ψ x * ⟪directionalDeriv (g n) v x, directionalDeriv (g m) v x⟫ = - ∫ x in K', ⟪g n x, Φ x⟫ :=
    fun n => by
      rw [integral_mul_inner_directionalDeriv_eq_neg hU hK' hK'U hψ hs (hg n) (contDiffOn_directionalDeriv hU (hg m) v) v,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hΦ0 x hx])]
  have hbd : ∀ n, |∫ x in K', ⟪g n x, Φ x⟫| ≤ C * ∫ x in K', ‖g n x‖ := fun n => by
    have hi : IntegrableOn (fun x => ‖g n x‖) K' :=
      ((hg n).continuousOn.mono hK'U).norm.integrableOn_compact hK'
    calc |∫ x in K', ⟪g n x, Φ x⟫| ≤ ∫ x in K', ‖⟪g n x, Φ x⟫‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ x in K', C * ‖g n x‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
            (hi.const_mul C) (Eventually.of_forall fun x => ?_)
          calc ‖⟪g n x, Φ x⟫‖ ≤ ‖g n x‖ * ‖Φ x‖ := norm_inner_le_norm _ _
            _ ≤ ‖g n x‖ * C := by gcongr; exact hC x
            _ = C * ‖g n x‖ := mul_comm _ _
      _ = C * ∫ x in K', ‖g n x‖ := integral_const_mul _ _
  simp_rw [heq]
  rw [show (0:ℝ) = -0 by simp]
  refine Tendsto.neg ?_
  refine squeeze_zero_norm (fun n => (Real.norm_eq_abs _).le.trans (hbd n)) ?_
  simpa using hL1.const_mul C

theorem tendsto_setIntegral_sq_norm_directionalDeriv_zero {K K' U : Set RealFourSpace} (hK : IsCompact K) (hK' : IsCompact K') (hU : IsOpen U)
    (hKK' : K ⊆ interior K') (hK'U : K' ⊆ U)
    (g : ℕ → RealFourSpace → W) (hg : ∀ n, ContDiffOn ℝ ∞ (g n) U) (v : RealFourSpace)
    (hA : Tendsto (fun n => ∫ x in K', ‖g n x‖ ^ 2) atTop (𝓝 0))
    (hB : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∫ x in K', ‖directionalDeriv (g m) v x - directionalDeriv (g n) v x‖ ^ 2 < ε) :
    Tendsto (fun n => ∫ x in K, ‖directionalDeriv (g n) v x‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ, hs, h1, h01⟩ := exists_smooth_cutoff hK hK' hKK'
  have hKsub : K ⊆ K' := hKK'.trans interior_subset
  have hdc : ∀ n, ContinuousOn (directionalDeriv (g n) v) U := fun n => (contDiffOn_directionalDeriv hU (hg n) v).continuousOn
  have main : ∀ m n, ∫ x in K, ‖directionalDeriv (g n) v x‖ ^ 2 ≤
      (∫ x in K', ‖directionalDeriv (g n) v x - directionalDeriv (g m) v x‖ ^ 2) +
        2 * ∫ x, ψ x * ⟪directionalDeriv (g n) v x, directionalDeriv (g m) v x⟫ := by
    intro m n
    set a := directionalDeriv (g n) v
    set b := directionalDeriv (g m) v
    have hac : ContinuousOn a K' := (hdc n).mono hK'U
    have hbc : ContinuousOn b K' := (hdc m).mono hK'U
    have hψc : ContinuousOn ψ K' := hψ.continuous.continuousOn
    have i1 : IntegrableOn (fun x => ψ x * ‖a x‖ ^ 2) K' :=
      (hψc.mul (hac.norm.pow 2)).integrableOn_compact hK'
    have i2 : IntegrableOn (fun x => ‖a x - b x‖ ^ 2) K' :=
      ((hac.sub hbc).norm.pow 2).integrableOn_compact hK'
    have i3 : IntegrableOn (fun x => ψ x * ⟪a x, b x⟫) K' :=
      (hψc.mul (hac.inner hbc)).integrableOn_compact hK'
    have i4 : Integrable (fun x => ‖a x - b x‖ ^ 2 + 2 * (ψ x * ⟪a x, b x⟫)) (volume.restrict K') :=
      i2.add (i3.const_mul 2)
    calc ∫ x in K, ‖a x‖ ^ 2 = ∫ x in K, ψ x * ‖a x‖ ^ 2 :=
          setIntegral_congr_fun hK.measurableSet (fun x hx => by simp [h1 x hx])
      _ ≤ ∫ x in K', ψ x * ‖a x‖ ^ 2 :=
          setIntegral_mono_set i1 (Eventually.of_forall fun x =>
            mul_nonneg (h01 x).1 (sq_nonneg _)) hKsub.eventuallyLE
      _ ≤ ∫ x in K', (‖a x - b x‖ ^ 2 + 2 * (ψ x * ⟪a x, b x⟫)) := by
          refine integral_mono i1 i4 fun x => ?_
          have e := norm_sub_sq_real (a x) (b x)
          have e' : ψ x * ‖a x - b x‖ ^ 2 =
              ψ x * ‖a x‖ ^ 2 - 2 * (ψ x * ⟪a x, b x⟫) + ψ x * ‖b x‖ ^ 2 := by rw [e]; ring
          nlinarith [mul_nonneg (h01 x).1 (sq_nonneg ‖b x‖),
            mul_nonneg (sub_nonneg.2 (h01 x).2) (sq_nonneg ‖a x - b x‖)]
      _ = (∫ x in K', ‖a x - b x‖ ^ 2) + 2 * ∫ x, ψ x * ⟪a x, b x⟫ := by
          rw [integral_add i2 (i3.const_mul 2), integral_const_mul,
            setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x => ψ x * ⟪a x, b x⟫)
              (fun x hx => by
              simp [image_eq_zero_of_notMem_tsupport (fun h' => hx (hs h'))])]
  refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun n =>
    lt_of_lt_of_le hc (integral_nonneg fun x => sq_nonneg _), fun c hc => ?_⟩
  obtain ⟨N, hN⟩ := hB (c / 2) (by positivity)
  have hp := tendsto_integral_inner_directionalDeriv_zero hU hK' hK'U hψ hs g hg v hA N
  filter_upwards [(tendsto_order.1 hp).2 (c / 4) (by positivity), eventually_ge_atTop N]
    with n hn hnN
  have h2 := hN n hnN N le_rfl
  have h3 := main N n
  calc _ ≤ _ := h3
    _ < c / 2 + 2 * (c / 4) := add_lt_add h2 (mul_lt_mul_of_pos_left hn two_pos)
    _ = c := by ring

end DirectionalDerivIntegration
end MonopoleEquations
