import MonopoleEquations.WeightedAnalysis.PlanarSymbolInteriorEstimate
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace PlanarSymbolProductCoordinates
open WeightedPuncturedPlane

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
theorem exists_contDiff_eventuallyEq_on_ball {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall z (2 * r) ⊆ originComplement) : ∃ g : ℂ → A, ContDiff ℝ ∞ g ∧ ∀ w ∈ ball z r, g =ᶠ[𝓝 w] f := by
  let φ : ContDiffBump z := ⟨r, 3 / 2 * r, hr, by linarith⟩
  refine ⟨fun w => φ w • f w, ?_, fun w hw => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ originComplement
    · exact φ.contDiff.contDiffAt.smul (hf.contDiffAt (isOpen_puncturedPlane.mem_nhds hx))
    · have hxt : x ∉ tsupport φ := by
        rw [φ.tsupport_eq]
        intro h
        exact hx (hsub (closedBall_subset_closedBall (show (3 / 2 * r : ℝ) ≤ 2 * r by linarith) h))
      rw [notMem_tsupport_iff_eventuallyEq] at hxt
      refine (contDiffAt_const (c := (0 : A))).congr_of_eventuallyEq ?_
      filter_upwards [hxt] with y hy
      simp [hy]
  · filter_upwards [isOpen_ball.mem_nhds hw] with y hy
    rw [φ.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]
end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem contDiffOn_planarSymbolOp (γ : Fin 2 → W →L[ℝ] W') {f : ℂ → W} (hf : ContDiffOn ℝ ∞ f originComplement) :
    ContDiffOn ℝ ∞ (planarSymbolOp γ f) originComplement := by
  unfold planarSymbolOp
  refine ContDiffOn.sum fun i _ => (γ i).contDiff.comp_contDiffOn ?_
  exact (hf.fderiv_of_isOpen isOpen_puncturedPlane top_add_one_le_top).clm_apply contDiffOn_const

theorem firstOrderOperator_zero_eq_lengthScale_smul (γ : Fin 2 → W →L[ℝ] W') (f : ℂ → W) : firstOrderOperator γ 0 f = fun w => lengthScale w • planarSymbolOp γ f w := by
  funext w; simp [firstOrderOperator, planarSymbolOp]

theorem planarSymbolOp_eventuallyEq (γ : Fin 2 → W →L[ℝ] W') {f g : ℂ → W} {w : ℂ} (h : g =ᶠ[𝓝 w] f) :
    planarSymbolOp γ g =ᶠ[𝓝 w] planarSymbolOp γ f := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  simp only [planarSymbolOp, hy.fderiv_eq]

theorem integrableOn_ball_of_continuousOn_closedBall {F : ℂ → ℝ} {z : ℂ} {r : ℝ} (hF : ContinuousOn F (closedBall z r)) :
    IntegrableOn F (ball z r) :=
  (hF.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall

end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem integral_scaledJetNormSq_succ_ball_le [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] (γ : Fin 2 → W →L[ℝ] W') (k : ℕ) (hγ : IsOrthonormalAnticommuting γ) : ∃ C,
    ∀ f : ℂ → W, ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement, ∫ w in ball z (lengthScale z / 16), scaledJetNormSq (k + 1) f w ≤
      C * ∫ w in ball z (lengthScale z / 8), (scaledJetNormSq k (firstOrderOperator γ 0 f) w + scaledJetNormSq k f w) := by
  have G := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨C0, hC0⟩ := G.2.2.2.2.1
  have hwt : IsWeight lengthScale := G.2.2.2.2.2.1
  have JV := (Fact.out : ScaledJetCalculus) W W W k
  have JV' := (Fact.out : ScaledJetCalculus) W' W' W' k
  obtain ⟨Cm, hCm⟩ := JV'.2.2.2.2.2.2 lengthScale hwt
  obtain ⟨Cf, hCf0, hCf⟩ := exists_integral_scaledJetSqNorm_succ_le γ hγ k
  set T := max C0 1 with hT
  have hT1 : 1 ≤ T := le_max_right _ _
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  set K := T ^ (2 * k + 2) * (max Cm 0 + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨T ^ (2 * (k + 1)) * (Cf * K), fun f hf z hz => ?_⟩
  have hc : 0 < lengthScale z := (G.2.2.1 z).1
  set c := lengthScale z with hc_def
  have hb : ∀ w, ‖w - z‖ ≤ c / 4 → w ∈ originComplement ∧ lengthScale w ≤ T * c ∧ c ≤ T * lengthScale w := fun w hw => by
    obtain ⟨h1, h2, h3, -⟩ := hC0 z hz w hw
    have hw0 : 0 < lengthScale w := (G.2.2.1 w).1
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hc.le),
      h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0.le)⟩
  have hsub : ∀ r, r ≤ c / 4 → closedBall z r ⊆ originComplement := fun r hr w hw =>
    (hb w (by rw [mem_closedBall, dist_eq_norm] at hw; linarith)).1
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_eventuallyEq_on_ball hf (r := c / 8) (by positivity) (hsub _ (by linarith))
  have hH : ContDiff ℝ ∞ (fun w => (c • (inclFirstSlot : W' →L[ℝ] CotangentTensor W')) (planarSymbolOp γ g w)) :=
    (c • (inclFirstSlot : W' →L[ℝ] CotangentTensor W')).contDiff.comp (contDiff_planarSymbolOp γ hg)
  have hnorm : ‖c • (inclFirstSlot : W' →L[ℝ] CotangentTensor W')‖ ^ 2 ≤ c ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
    have h1 := norm_inclFirstSlot_le_one (W' := W')
    have h0 := norm_nonneg (inclFirstSlot : W' →L[ℝ] CotangentTensor W')
    have : ‖(inclFirstSlot : W' →L[ℝ] CotangentTensor W')‖ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg c]
  have hL1s : ContDiffOn ℝ ∞ (firstOrderOperator γ 0 f) originComplement := by rw [firstOrderOperator_zero_eq_lengthScale_smul]; exact hwt.contDiffOn.smul (contDiffOn_planarSymbolOp γ hf)
  have P1 : ∀ w ∈ ball z (c / 8), scaledJetSqNorm c k (fun w => (c • (inclFirstSlot : W' →L[ℝ] CotangentTensor W')) (planarSymbolOp γ g w)) w +
      scaledJetSqNorm c k g w ≤ K * (scaledJetNormSq k (firstOrderOperator γ 0 f) w + scaledJetNormSq k f w) := by
    intro w hw
    have hw' : ‖w - z‖ ≤ c / 4 := by rw [mem_ball, dist_eq_norm] at hw; linarith
    obtain ⟨hwO, -, hcw⟩ := hb w hw'
    have hw0 : 0 < lengthScale w := (G.2.2.1 w).1
    have a1 : scaledJetSqNorm c k (fun w => (c • (inclFirstSlot : W' →L[ℝ] CotangentTensor W')) (planarSymbolOp γ g w)) w ≤ c ^ 2 * scaledJetSqNorm c k (planarSymbolOp γ g) w :=
      (scaledJetSqNorm_comp_le_opNorm_sq_mul _ hc.le k (contDiff_planarSymbolOp γ hg) w).trans (mul_le_mul_of_nonneg_right hnorm (scaledJetSqNorm_nonneg _ _ _ _))
    have a2 : scaledJetSqNorm c k (planarSymbolOp γ g) w = scaledJetSqNorm c k (planarSymbolOp γ f) w := scaledJetSqNorm_congr (planarSymbolOp_eventuallyEq γ (hgf w hw))
    have a3 : scaledJetSqNorm c k (planarSymbolOp γ f) w ≤ T ^ (2 * k) * scaledJetNormSq k (planarSymbolOp γ f) w := scaledJetSqNorm_le_pow_mul_of_le_mul hc.le hw0.le hT1 hcw k _ w
    have a4 : c ^ 2 ≤ T ^ 2 * lengthScale w ^ 2 := by
      have := pow_le_pow_left₀ hc.le hcw 2; rwa [mul_pow] at this
    have a5 : lengthScale w ^ 2 * scaledJetNormSq k (planarSymbolOp γ f) w ≤ Cm * scaledJetNormSq k (firstOrderOperator γ 0 f) w := by
      rw [firstOrderOperator_zero_eq_lengthScale_smul]; exact (hCm (planarSymbolOp γ f) (contDiffOn_planarSymbolOp γ hf) w hwO).2
    have n1 : 0 ≤ scaledJetNormSq k (firstOrderOperator γ 0 f) w := scaledJetSqNorm_nonneg _ _ _ _
    have n2 : 0 ≤ scaledJetNormSq k f w := scaledJetSqNorm_nonneg _ _ _ _
    have n3 : 0 ≤ scaledJetNormSq k (planarSymbolOp γ f) w := scaledJetSqNorm_nonneg _ _ _ _
    have a6 : Cm * scaledJetNormSq k (firstOrderOperator γ 0 f) w ≤ max Cm 0 * scaledJetNormSq k (firstOrderOperator γ 0 f) w :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) n1
    have b1 : scaledJetSqNorm c k g w ≤ T ^ (2 * k) * scaledJetNormSq k f w := by
      rw [scaledJetSqNorm_congr (hgf w hw)]; exact scaledJetSqNorm_le_pow_mul_of_le_mul hc.le hw0.le hT1 hcw k f w
    have hTk : T ^ (2 * k) ≤ T ^ (2 * k + 2) := pow_le_pow_right₀ hT1 (by omega)
    have hTp : 0 ≤ T ^ (2 * k) := by positivity
    calc _ ≤ c ^ 2 * scaledJetSqNorm c k (planarSymbolOp γ f) w + T ^ (2 * k) * scaledJetNormSq k f w := by rw [← a2]; linarith
      _ ≤ (T ^ 2 * lengthScale w ^ 2) * (T ^ (2 * k) * scaledJetNormSq k (planarSymbolOp γ f) w) + T ^ (2 * k) * scaledJetNormSq k f w :=
          add_le_add_left (mul_le_mul a4 a3 (scaledJetSqNorm_nonneg _ _ _ _) (by positivity)) _
      _ = T ^ (2 * k + 2) * (lengthScale w ^ 2 * scaledJetNormSq k (planarSymbolOp γ f) w) + T ^ (2 * k) * scaledJetNormSq k f w := by ring
      _ ≤ T ^ (2 * k + 2) * (max Cm 0 * scaledJetNormSq k (firstOrderOperator γ 0 f) w) + T ^ (2 * k + 2) * scaledJetNormSq k f w :=
          add_le_add (mul_le_mul_of_nonneg_left (a5.trans a6) (by positivity))
            (mul_le_mul_of_nonneg_right hTk n2)
      _ ≤ K * (scaledJetNormSq k (firstOrderOperator γ 0 f) w + scaledJetNormSq k f w) := by
          have h := mul_nonneg (pow_nonneg hT0 (2 * k + 2))
            (add_nonneg (mul_nonneg (le_max_right Cm 0) n2) n1)
          rw [hK]; nlinarith [h]
  have P0 : ∀ w ∈ ball z (c / 16), scaledJetNormSq (k + 1) f w ≤ T ^ (2 * (k + 1)) * scaledJetSqNorm c (k + 1) g w := by
    intro w hw
    have hw8 : w ∈ ball z (c / 8) := ball_subset_ball (by linarith) hw
    have hw' : ‖w - z‖ ≤ c / 4 := by rw [mem_ball, dist_eq_norm] at hw; linarith
    obtain ⟨-, hwc, -⟩ := hb w hw'
    have hw0 : 0 < lengthScale w := (G.2.2.1 w).1
    rw [scaledJetSqNorm_congr (hgf w hw8)]
    exact scaledJetSqNorm_le_pow_mul_of_le_mul hw0.le hc.le hT1 hwc (k + 1) f w
  have cg1 : Continuous (scaledJetSqNorm c (k + 1) g) := continuous_scaledJetSqNorm hg
  have cg2 : Continuous (fun w => scaledJetSqNorm c k (fun w => (c • (inclFirstSlot : W' →L[ℝ] CotangentTensor W')) (planarSymbolOp γ g w)) w +
      scaledJetSqNorm c k g w) := (continuous_scaledJetSqNorm hH).add (continuous_scaledJetSqNorm hg)
  have I0 : ∫ w in ball z (c / 16), scaledJetNormSq (k + 1) f w ≤
      ∫ w in ball z (c / 16), T ^ (2 * (k + 1)) * scaledJetSqNorm c (k + 1) g w :=
    integral_mono_of_nonneg (Eventually.of_forall fun w => (scaledJetSqNorm_nonneg _ _ _ w : (0 : ℝ) ≤ _))
      (integrableOn_ball_of_continuousOn_closedBall (continuous_const.mul cg1).continuousOn)
      (ae_restrict_of_forall_mem measurableSet_ball P0)
  rw [integral_const_mul] at I0
  have I2 : ∫ w in ball z (c / 16), scaledJetSqNorm c (k + 1) g w ≤ ∫ w in closedBall z (c * (1 / 16)), scaledJetSqNorm c (k + 1) g w := by
    rw [show c * (1 / 16) = c / 16 by ring]
    exact setIntegral_mono_set (cg1.continuousOn.integrableOn_compact (isCompact_closedBall z _))
      (Eventually.of_forall fun w => (scaledJetSqNorm_nonneg _ _ _ w : (0 : ℝ) ≤ _)) ball_subset_closedBall.eventuallyLE
  have I3 := hCf g hg z c hc
  have I4 : (∫ w in closedBall z (c * (1 / 10)), scaledJetSqNorm c k (fun w => (c • (inclFirstSlot : W' →L[ℝ] CotangentTensor W')) (planarSymbolOp γ g w)) w) +
      ∫ w in closedBall z (c * (1 / 10)), scaledJetSqNorm c k g w =
      ∫ w in closedBall z (c * (1 / 10)), (scaledJetSqNorm c k (fun w => (c • (inclFirstSlot : W' →L[ℝ] CotangentTensor W')) (planarSymbolOp γ g w)) w +
        scaledJetSqNorm c k g w) :=
    (integral_add ((continuous_scaledJetSqNorm hH).continuousOn.integrableOn_compact (isCompact_closedBall z _))
      ((continuous_scaledJetSqNorm hg).continuousOn.integrableOn_compact (isCompact_closedBall z _))).symm
  have I5 : ∫ w in closedBall z (c * (1 / 10)), (scaledJetSqNorm c k (fun w => (c • (inclFirstSlot : W' →L[ℝ] CotangentTensor W')) (planarSymbolOp γ g w)) w +
        scaledJetSqNorm c k g w) ≤ ∫ w in ball z (c / 8), (scaledJetSqNorm c k (fun w => (c • (inclFirstSlot : W' →L[ℝ] CotangentTensor W')) (planarSymbolOp γ g w)) w +
        scaledJetSqNorm c k g w) :=
    setIntegral_mono_set (integrableOn_ball_of_continuousOn_closedBall cg2.continuousOn)
      (Eventually.of_forall fun w => add_nonneg (scaledJetSqNorm_nonneg _ _ _ w) (scaledJetSqNorm_nonneg _ _ _ w))
      (closedBall_subset_ball (by linarith)).eventuallyLE
  have hs8 := hsub (c / 8) (by linarith)
  have cJ : ContinuousOn (fun w => K * (scaledJetNormSq k (firstOrderOperator γ 0 f) w + scaledJetNormSq k f w)) (closedBall z (c / 8)) :=
    continuousOn_const.mul (((JV'.1 _ hL1s).1.mono hs8).add ((JV.1 _ hf).1.mono hs8))
  have I6 : ∫ w in ball z (c / 8), (scaledJetSqNorm c k (fun w => (c • (inclFirstSlot : W' →L[ℝ] CotangentTensor W')) (planarSymbolOp γ g w)) w +
        scaledJetSqNorm c k g w) ≤ ∫ w in ball z (c / 8), K * (scaledJetNormSq k (firstOrderOperator γ 0 f) w + scaledJetNormSq k f w) :=
    integral_mono_of_nonneg (Eventually.of_forall fun w => add_nonneg (scaledJetSqNorm_nonneg _ _ _ w) (scaledJetSqNorm_nonneg _ _ _ w))
      (integrableOn_ball_of_continuousOn_closedBall cJ) (ae_restrict_of_forall_mem measurableSet_ball P1)
  rw [integral_const_mul] at I6
  have hT2 : 0 ≤ T ^ (2 * (k + 1)) := by positivity
  calc ∫ w in ball z (c / 16), scaledJetNormSq (k + 1) f w ≤ T ^ (2 * (k + 1)) * ∫ w in ball z (c / 16), scaledJetSqNorm c (k + 1) g w := I0
    _ ≤ T ^ (2 * (k + 1)) * (Cf * (K * ∫ w in ball z (c / 8), (scaledJetNormSq k (firstOrderOperator γ 0 f) w + scaledJetNormSq k f w))) := by
        refine mul_le_mul_of_nonneg_left ?_ hT2
        refine (I2.trans I3).trans (mul_le_mul_of_nonneg_left ?_ hCf0)
        rw [I4]; exact I5.trans I6
    _ = _ := by ring
end

end PlanarSymbolProductCoordinates

theorem scaledInteriorEstimate_holds [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] : ScaledInteriorEstimate := by
  intro W _ _ _ W' _ _ _ γ k hγ
  exact PlanarSymbolProductCoordinates.integral_scaledJetNormSq_succ_ball_le γ k hγ

instance instFactScaledInteriorEstimate [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] : Fact ScaledInteriorEstimate := ⟨scaledInteriorEstimate_holds⟩

end MonopoleEquations
