import MonopoleEquations.APrioriEstimates.SmallEnergyPointwiseBound
import MonopoleEquations.APrioriEstimates.RescaledPerturbedSolution
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledRegularity

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
  {τ : GaugeFactor r s → ℝ}

theorem exists_abs_det_le_of_norm_le_two : ∃ Cd : ℝ, 0 < Cd ∧ ∀ M : RealFourSpace →L[ℝ] RealFourSpace, ‖M‖ ≤ 2 → |M.det| ≤ Cd := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : RealFourSpace →L[ℝ] RealFourSpace) 2).exists_bound_of_continuousOn
    (ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := RealFourSpace)).continuousOn
  refine ⟨|C| + 1, by positivity, fun M hM => ?_⟩
  have h := hC M (mem_closedBall_zero_iff.2 hM)
  have h' : C ≤ |C| := le_abs_self C
  exact h.trans (by linarith)

theorem setIntegral_image_affineRescale (x₀ : RealFourSpace) {ρ : ℝ} (hρ : 0 < ρ) (g : RealFourSpace ≃L[ℝ] RealFourSpace) {S : Set RealFourSpace} (hS : MeasurableSet S)
    (u : RealFourSpace → ℝ) : (∫ y in affineRescale x₀ ρ g '' S, u y) =
      ∫ z in S, ρ ^ 4 * |(g : RealFourSpace →L[ℝ] RealFourSpace).det| * u (affineRescale x₀ ρ g z) := by
  have hd : ∀ z ∈ S, HasFDerivWithinAt (affineRescale x₀ ρ g) (ρ • (g : RealFourSpace →L[ℝ] RealFourSpace)) S z := fun z _ =>
    (((g : RealFourSpace →L[ℝ] RealFourSpace).hasFDerivAt.const_smul ρ).const_add x₀).hasFDerivWithinAt
  have hi : InjOn (affineRescale x₀ ρ g) S := fun a _ b _ h =>
    g.injective (smul_right_injective RealFourSpace hρ.ne' (add_left_cancel h))
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS hd hi]
  have hdet : (ρ • (g : RealFourSpace →L[ℝ] RealFourSpace)).det = ρ ^ 4 * (g : RealFourSpace →L[ℝ] RealFourSpace).det := by
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      finrank_euclideanSpace_fin]
  simp only [hdet, abs_mul, abs_of_pos (pow_pos hρ 4), smul_eq_mul]

theorem integral_sq_antiSelfDualFieldStrength_rescaled_le {D : LocalConfiguration r s V} (hok : D.IsSmooth) {x x₀ : RealFourSpace} {ρ κ R ε₀ Cd : ℝ} {g : RealFourSpace ≃L[ℝ] RealFourSpace}
    (hρ : 0 < ρ) (hCd : 0 < Cd) (hdet : ∀ M : RealFourSpace →L[ℝ] RealFourSpace, ‖M‖ ≤ 2 → |M.det| ≤ Cd)
    (hok' : (rescaledLocalConfiguration D x₀ ρ g κ).IsSmooth) (hfr : FrameBoundedOn (pullbackFrame D.frame x₀ ρ g) (ball 0 1) 3 2)
    (hR : closedBall x R ⊆ D.domain) (hm : MapsTo (affineRescale x₀ ρ g) (ball 0 1) (ball x R))
    (hE : (∫ y in ball x R, ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 * D.frame.volumeDensity y) ≤ ε₀) :
    (∫ y in closedBall (0 : RealFourSpace) (3 / 4), ‖antiSelfDualFieldStrength (rescaledLocalConfiguration D x₀ ρ g κ).frame (rescaledLocalConfiguration D x₀ ρ g κ).potential y‖ ^ 2) ≤
      Cd * ε₀ := by
  have hQ : closedBall (0 : RealFourSpace) (3 / 4) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hc : ContinuousOn (fun y => ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 * D.frame.volumeDensity y) D.domain :=
    (continuousOn_antiSelfDualFieldStrength_sq hok).mul hok.frame_isSmoothOn.contDiffOn_volumeDensity.continuousOn
  have hi : IntegrableOn (fun y => ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 * D.frame.volumeDensity y) (ball x R) :=
    ((hc.mono hR).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have h1 : (∫ y in affineRescale x₀ ρ g '' closedBall (0 : RealFourSpace) (3 / 4), ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 * D.frame.volumeDensity y) ≤ ε₀ :=
    (setIntegral_mono_set hi (ae_of_all _ fun y => mul_nonneg (sq_nonneg _)
      (inv_nonneg.2 (abs_nonneg _))) ((hm.mono_left hQ).image_subset).eventuallyLE).trans hE
  rw [setIntegral_image_affineRescale x₀ hρ g measurableSet_closedBall] at h1
  have e1 : ∀ z, ρ ^ 4 * |(g : RealFourSpace →L[ℝ] RealFourSpace).det| *
      (‖antiSelfDualFieldStrength D.frame D.potential (affineRescale x₀ ρ g z)‖ ^ 2 * D.frame.volumeDensity (affineRescale x₀ ρ g z)) =
      ‖antiSelfDualFieldStrength (rescaledLocalConfiguration D x₀ ρ g κ).frame (rescaledLocalConfiguration D x₀ ρ g κ).potential z‖ ^ 2 * (rescaledLocalConfiguration D x₀ ρ g κ).frame.volumeDensity z := fun z => by
    have e2 := fieldStrength_pullbackFrame (e := D.frame) (x₀ := x₀) (ρ := ρ) (g := g) (B' := (rescaledLocalConfiguration D x₀ ρ g κ).potential) (B := D.potential)
      (fun _ => rfl) z
    show _ = ‖antiSelfDualComponents _ (fieldStrength (pullbackFrame D.frame x₀ ρ g) _ z)‖ ^ 2 * (pullbackFrame D.frame x₀ ρ g).volumeDensity z
    rw [e2, map_smul, pullbackFrame_volumeDensity, norm_smul, Real.norm_of_nonneg (by positivity)]
    simp only [antiSelfDualFieldStrength]; ring
  simp only [e1] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hCd.le)
  rw [← integral_const_mul]
  have hcm := (continuousOn_antiSelfDualFieldStrength_sq hok').mono hQ
  have hcv := hok'.frame_isSmoothOn.contDiffOn_volumeDensity.continuousOn.mono hQ
  refine setIntegral_mono_on (hcm.integrableOn_compact (isCompact_closedBall _ _))
    ((continuousOn_const.mul (hcm.mul hcv)).integrableOn_compact (isCompact_closedBall _ _))
    measurableSet_closedBall fun z hz => ?_
  have h2 : |(pullbackFrame D.frame x₀ ρ g z).det| ≤ Cd := hdet _ (by simpa using (hfr z (hQ hz)).2 0 (Nat.zero_le _))
  have h3 : 0 < |(pullbackFrame D.frame x₀ ρ g z).det| := abs_pos.2 (hok'.frame_isSmoothOn.det_ne_zero (hQ hz))
  have h4 : 1 ≤ Cd * (rescaledLocalConfiguration D x₀ ρ g κ).frame.volumeDensity z := by
    show 1 ≤ Cd * |(pullbackFrame D.frame x₀ ρ g z).det|⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ h3]; linarith
  nlinarith [sq_nonneg ‖antiSelfDualFieldStrength (rescaledLocalConfiguration D x₀ ρ g κ).frame (rescaledLocalConfiguration D x₀ ρ g κ).potential z‖]

theorem mul_jetNormSq_le_rescaled_jetNormSq (D : LocalConfiguration r s V) (x₀ : RealFourSpace) {ρ κ : ℝ} (g : RealFourSpace ≃L[ℝ] RealFourSpace) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (κ * ρ ^ 2) ^ 2 * D.jetNormSq P 0 x₀ ≤ (rescaledLocalConfiguration D x₀ ρ g κ).jetNormSq P 0 0 := by
  have e2 := fieldStrength_pullbackFrame (e := D.frame) (x₀ := x₀) (ρ := ρ) (g := g) (B' := (rescaledLocalConfiguration D x₀ ρ g κ).potential) (B := D.potential)
    (fun _ => rfl) 0
  have e3 := fun i => covariantDerivAlong_pullbackFrame (e := D.frame) (x₀ := x₀) (ρ := ρ) (g := g) (Γ := P.gaugeConnection D.potential)
    (Γ' := P.gaugeConnection (rescaledLocalConfiguration D x₀ ρ g κ).potential) (u' := (rescaledLocalConfiguration D x₀ ρ g κ).spinor) (u := D.spinor)
    (gaugeConnection_rescale (B' := (rescaledLocalConfiguration D x₀ ρ g κ).potential) (B := D.potential) P (fun _ => rfl)) κ i (fun _ => rfl) 0
  rw [affineRescale_zero] at e2 e3
  rw [jetNormSq_zero, jetNormSq_zero]
  show _ ≤ ‖fieldStrength (pullbackFrame D.frame x₀ ρ g) _ 0‖ ^ 2 + ∑ i, ‖covariantDerivAlong (pullbackFrame D.frame x₀ ρ g) _ i _ 0‖ ^ 2
  simp only [e2, e3, norm_smul, mul_pow, ← Finset.mul_sum, Real.norm_eq_abs, sq_abs]
  rw [mul_add]
  have k2 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ hκ1
  have r2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ hρ1
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · exact mul_le_of_le_one_left (by positivity) k2
  · exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ρ]) (by positivity)

theorem exists_jetNormSq_le_of_small_energy [FiniteDimensional ℝ V] (hN : EquivariantCovariantJetChainRule) (hUB : UniformContDiffBoundClosure) (hW : BasicFieldWeights) (hFA : TwoFormDecomposition)
    (hcomm : CovariantDerivCommutatorIdentities) (hIL : IntegralCutoffFrameSecondDerivBound) (hPR : PerturbedEpsilonRegularity) (hP : P.IsQuaternionicUnitary) (τ : GaugeFactor r s → ℝ) :
    ∃ ε₀ > 0, ∀ K ρ₀ : ℝ, 0 < ρ₀ → ∃ M : ℝ, ∀ (D : LocalConfiguration r s V) NF ND (x : RealFourSpace), D.domain = ball x ρ₀ →
    D.IsPerturbedSolution P τ NF ND 3 K → (∀ y ∈ D.domain, 2 * ‖D.spinor y‖ ≤ K) →
    (∀ ρ < ρ₀, (∫ y in ball x ρ, ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 * D.frame.volumeDensity y) ≤ ε₀) →
    ∀ y ∈ ball x (ρ₀ / 2), D.jetNormSq P 0 y ≤ M := by
  obtain ⟨ε, C₀, hε, hR⟩ := hPR r s V P 0 hP 2
  obtain ⟨t₀, hR⟩ := hR (1 / 2) 0 (by norm_num) (by norm_num)
  obtain ⟨δ, hδ0, hδ1, hEn⟩ := exists_energy_le_of_small P hN hUB hW hFA hcomm hIL hP 0 2 hε
  obtain ⟨Cd, hCd, hdet⟩ := exists_abs_det_le_of_norm_le_two
  refine ⟨δ / Cd, by positivity, fun K ρ₀ hρ₀ => ?_⟩
  by_cases hK : ¬ 1 ≤ K
  · exact ⟨0, fun D NF ND x hU hs _ _ => absurd
      (one_le_of_frameBoundedOn hs.isSmooth.frame_isSmoothOn (hU ▸ mem_ball_self hρ₀) hs.frameBoundedOn) hK⟩
  rw [not_not] at hK
  have hK0 : 0 < K := by linarith
  choose CF hCF0 hCF using fun a => exists_bound_iteratedFDeriv_cutoffShiftedNonlinearity hUB hK0 (contDiff_quadraticMomentTerm P τ a) 3
  obtain ⟨CD, hCD0, hCD⟩ := exists_bound_iteratedFDeriv_cutoffShiftedNonlinearity (V := V) (W := V) hUB hK0 (G := fun _ => 0) contDiff_const 3
  obtain ⟨C, hC⟩ : ∃ C, C = CD + ∑ a, CF a := ⟨_, rfl⟩
  have hS0 : 0 ≤ ∑ a, CF a := Finset.sum_nonneg fun a _ => hCF0 a
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨κ, hκ, hκK⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * K ≤ δ :=
    ⟨δ / K, by positivity, by rw [div_mul_cancel₀ _ hK0.ne']⟩
  have hκ1 : κ ≤ 1 := by nlinarith
  obtain ⟨ρ, hρ, h1, h2, h3⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ * K ≤ ρ₀ / 4 ∧ ρ * K ^ 3 ≤ 1 / 2 ∧
      ρ * (C * κ⁻¹ ^ 3) ≤ δ / 2 := by
    have hX : 0 ≤ C * κ⁻¹ ^ 3 := by positivity
    generalize C * κ⁻¹ ^ 3 = X at hX
    refine ⟨min (min (ρ₀ / 4 / K) (1 / 2 / K ^ 3)) (δ / 2 / (X + 1)), by positivity,
      (le_div_iff₀ hK0).1 ((min_le_left _ _).trans (min_le_left _ _)),
      (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_right _ _)), ?_⟩
    refine le_trans ?_ ((le_div_iff₀ (show 0 < X + 1 by positivity)).1
      (min_le_right (min (ρ₀ / 4 / K) (1 / 2 / K ^ 3)) _))
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hρ1 : ρ ≤ 1 := by nlinarith [one_le_pow₀ (n := 3) hK]
  refine ⟨|C₀| * ((1 / 2) ^ 2 + ε / (1 / 2) ^ 4) / (κ * ρ ^ 2) ^ 2,
    fun D NF ND x hU hs hΦ hE y hy => ?_⟩
  have hyU : y ∈ D.domain := hU ▸ ball_subset_ball (by linarith) hy
  obtain ⟨g, hg⟩ := hs.isSmooth.frame_isSmoothOn.isInvertible y hyU
  have g1 : ‖(g : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ K := by rw [hg]; simpa using (hs.frameBoundedOn _ hyU).2 0 (Nat.zero_le _)
  have hm : MapsTo (affineRescale y ρ g) (ball 0 1) (ball x (3 * ρ₀ / 4)) := by
    intro z hz
    have a1 : dist (affineRescale y ρ g z) y ≤ ρ₀ / 4 := by
      rw [affineRescale, dist_self_add_left, norm_smul, Real.norm_of_nonneg hρ.le]
      have a2 : ‖g z‖ ≤ K * 1 := ((g : RealFourSpace →L[ℝ] RealFourSpace).le_opNorm z).trans
        (mul_le_mul g1 (mem_ball_zero_iff.1 hz).le (norm_nonneg _) hK0.le)
      nlinarith
    have := dist_triangle (affineRescale y ρ g z) y x
    have := mem_ball.1 hy
    exact mem_ball.2 (by linarith)
  have hRU : closedBall x (3 * ρ₀ / 4) ⊆ D.domain := hU ▸ closedBall_subset_ball (by linarith)
  have hm' : MapsTo (affineRescale y ρ g) (ball 0 1) D.domain := hm.mono_right (ball_subset_closedBall.trans hRU)
  have ho := hs.isSmooth.frame_isSmoothOn.isOpen
  obtain ⟨⟨NF', ND', hs'⟩, hb⟩ := rescaled_isPerturbedSolution_and_norm_le hP hs hΦ hg hρ.le hm' h2 hκ hκK hδ1 hC0
    (fun a j hj z hz v => (hCF a _ _ ho (hs.curvatureNonlinearity_bounded a) j hj z hz v).trans (by
      have := Finset.single_le_sum (f := CF) (fun a _ => hCF0 a) (Finset.mem_univ a)
      linarith))
    (fun j hj z hz v => (hCD _ _ ho hs.spinorNonlinearity_bounded j hj z hz v).trans (by linarith)) h3
  have hM := integral_sq_antiSelfDualFieldStrength_rescaled_le hs.isSmooth hρ hCd hdet hs'.isSmooth hs'.frameBoundedOn hRU hm (hE _ (by linarith))
  rw [mul_div_cancel₀ _ hCd.ne'] at hM
  obtain ⟨hI, hE'⟩ := hEn _ NF' ND' rfl hs' hb hM
  have hfin := (hR ((rescaledLocalConfiguration D y ρ g κ).restrict (ball 0 (1 / 2))) NF' ND' 0 rfl
    (isPerturbedSolution_restrict hs' isOpen_ball (ball_subset_ball (by norm_num)) le_rfl) hI hE').1
  change (rescaledLocalConfiguration D y ρ g κ).jetNormSq P 0 0 ≤
    C₀ * ((1 / 2) ^ 2 + (rescaledLocalConfiguration D y ρ g κ).energy P (ball 0 (1 / 2)) / (1 / 2) ^ 4) at hfin
  have hE0 : 0 ≤ (rescaledLocalConfiguration D y ρ g κ).energy P (ball 0 (1 / 2)) := integral_nonneg fun z => jetNormSq_zero_nonneg P _ z
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_jetNormSq_le_rescaled_jetNormSq D y g hρ.le hρ1 hκ.le hκ1).trans (hfin.trans ?_)
  exact mul_le_mul (le_abs_self _) (by gcongr) (by positivity) (abs_nonneg _)

end RescaledRegularity
end MonopoleEquations
