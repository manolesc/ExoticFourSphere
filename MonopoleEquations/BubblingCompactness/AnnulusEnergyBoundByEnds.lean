import MonopoleEquations.BubblingCompactness.TopologicalChargeDensityBound
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace TopologicalChargeDensity

variable {r s : ℕ}

theorem norm_le_of_eq_sum_matrixEntry_smul (F G : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (O : RealFourSpace →L[ℝ] RealFourSpace) (i j : Fin 4) {t : ℝ}
    (h : G i j = ∑ m, ∑ n, (matrixEntry O m i * matrixEntry O n j) • F m n) (hF : ∀ m n, ‖F m n‖ ≤ t) :
    ‖G i j‖ ≤ 16 * ‖O‖ ^ 2 * t := by
  rw [h]
  calc _ ≤ ∑ _m : Fin 4, ∑ _n : Fin 4, ‖O‖ ^ 2 * t := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_mul, sq]
        have h1 := abs_matrixEntry_le_norm O m i
        have h2 := abs_matrixEntry_le_norm O n j
        have h3 := hF m n
        gcongr
    _ = _ := by simp; ring

theorem isSmoothOn_mono {e : Frame} {U V : Set RealFourSpace} (he : e.IsSmoothOn U) (hV : IsOpen V) (h : V ⊆ U) :
    e.IsSmoothOn V :=
  ⟨hV, he.contDiffOn.mono h, fun x hx => he.isInvertible x (h hx)⟩

theorem annulus_subset_ball (z : RealFourSpace) (c d : ℝ) : annulus z c d ⊆ ball z d := fun _ hy => hy.1

theorem det_bounds_of_frameBoundedOn {e : Frame} {S : Set RealFourSpace} {K : ℝ} (he : ∀ x ∈ S, (e x).IsInvertible)
    (hK : FrameBoundedOn e S 0 K) (x : RealFourSpace) (hx : x ∈ S) :
    |(e.coframe x).det| ≤ 24 * K ^ 4 + 1 ∧ 1 ≤ (24 * K ^ 4 + 1) * |(e.coframe x).det| := by
  obtain ⟨h1, h2⟩ := hK x hx
  have he0 : ‖e x‖ ≤ K := by simpa using h2 0 le_rfl
  have hco : 0 ≤ ‖e.coframe x‖ := norm_nonneg _
  have d1 := abs_det_le_norm_pow (e.coframe x)
  have d2 := abs_det_le_norm_pow (e x)
  have hm := det_coframe_mul_det e x (he x hx)
  have p1 : ‖e.coframe x‖ ^ 4 ≤ K ^ 4 := pow_le_pow_left₀ hco h1 4
  have p2 : ‖e x‖ ^ 4 ≤ K ^ 4 := pow_le_pow_left₀ (norm_nonneg _) he0 4
  have hK4 : 0 ≤ K ^ 4 := by positivity
  constructor
  · linarith
  · have h3 : |(e.coframe x).det| * |(e x).det| = 1 := by rw [← abs_mul, hm, abs_one]
    have h4 : |(e x).det| ≤ 24 * K ^ 4 + 1 := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg (e.coframe x).det)
    linarith

theorem volume_real_ball_eq_pow_mul (x : RealFourSpace) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (ball x R) = R ^ 4 * volume.real (ball (0 : RealFourSpace) 1) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball volume x hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]

theorem max_zero_sq_le_sq (d : ℝ) : max d 0 ^ 2 ≤ d ^ 2 := by
  rcases le_total d 0 with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg d]
  · rw [max_eq_left h]

theorem mul_sq_le_quarter_of_mul_le_half {CE d : ℝ} (hCE : 0 < CE) (h0 : 0 ≤ d) (h : (CE + 1) * d ≤ 1 / 2) :
    CE * d ^ 2 ≤ 1 / 4 := by
  have hd : d ≤ 1 / 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h h0]

theorem norm_fieldStrength_coordinatePotential_le {e : Frame} {A : GaugePotential r s} {W : Set RealFourSpace} {K L t : ℝ} (hL : K ^ 2 ≤ L)
    (hK : FrameBoundedOn e W 0 K) (hcurv : ∀ x ∈ W, ∀ i j, fieldStrength Frame.flat (coordinatePotential e A) x i j =
      ∑ m, ∑ n, (matrixEntry (e.coframe x) m i * matrixEntry (e.coframe x) n j) • fieldStrength e A x m n)
    (x : RealFourSpace) (hx : x ∈ W) (hF : ∀ m n, ‖fieldStrength e A x m n‖ ≤ t) (i j : Fin 4) :
    ‖fieldStrength Frame.flat (coordinatePotential e A) x i j‖ ≤ 16 * L * t := by
  have h := norm_le_of_eq_sum_matrixEntry_smul _ _ _ i j (hcurv x hx i j) hF
  have ht : 0 ≤ t := (norm_nonneg _).trans (hF 0 0)
  have h1 := (hK x hx).1
  have h2 : ‖e.coframe x‖ ^ 2 ≤ L := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  calc _ ≤ 16 * ‖e.coframe x‖ ^ 2 * t := h
    _ ≤ 16 * L * t := by gcongr

end TopologicalChargeDensity

set_option maxHeartbeats 1600000 in
open TopologicalChargeDensity in
theorem annulusEnergyBoundByEnds_of_nearInteger_of_pullback (hE : PuncturedBallCharacteristicIntegralNearInteger) (hPC : FieldStrengthPullbackNaturality) : AnnulusCurvatureEnergyBoundByEndCurvature := by
  intro r s K
  obtain ⟨CE, εE, hCE, hεE, hEnds⟩ := hE r s
  set M : ℝ := 24 * K ^ 4 + 1 with hM
  set L : ℝ := K ^ 2 + 1 with hL
  have hM0 : 0 < M := by positivity
  have hM1 : 1 ≤ M := by
    have : 0 ≤ K ^ 4 := by positivity
    linarith
  have hL0 : 0 < L := by positivity
  have hL1 : 1 ≤ L := by
    have : 0 ≤ K ^ 2 := by positivity
    linarith
  have hKL : K ^ 2 ≤ L := by linarith
  set vol : ℝ := volume.real (ball (0 : RealFourSpace) 1) with hV1d
  have hballVol_nonneg : 0 ≤ vol := measureReal_nonneg
  set NF : ℝ := (Fintype.card (GaugeFactor r s) : ℝ) with hNF
  have hNF0 : 0 ≤ NF := by positivity
  set ε : ℝ := min (εE / (256 * L)) (1 / (512 * L * (CE + 1) * M)) with hεd
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : 256 * L * ε ≤ εE := by
    have := min_le_left (εE / (256 * L)) (1 / (512 * L * (CE + 1) * M))
    rw [← hεd, le_div_iff₀ (by positivity)] at this; linarith
  have hε2 : 512 * L * (CE + 1) * M * ε ≤ 1 := by
    have := min_le_right (εE / (256 * L)) (1 / (512 * L * (CE + 1) * M))
    rw [← hεd, le_div_iff₀ (by positivity)] at this; linarith
  set C₀ : ℝ := 2 * M ^ 2 * (256 * vol) + M * NF * CE * (65536 * L ^ 2) + 1 with hC₀
  refine ⟨ε, C₀, hε0, by positivity, ?_⟩
  intro e A z a b κ δ₁ δ₂ ha hab hδ₁ hδ₂ he hK hA hκ hin hout hsm
  clear_value M L vol NF ε C₀
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set W : Set RealFourSpace := annulus z (a / 8) (8 * b) with hWd
  set Z : Set RealFourSpace := annulus z (a / 4) (4 * b) with hZd
  set A' : GaugePotential r s := coordinatePotential e A with hA'd
  have hW : e.IsSmoothOn W := isSmoothOn_mono he (isOpen_annulus _ _ _) (annulus_subset_ball _ _ _)
  obtain ⟨hA', hcurv, hcw⟩ := contDiffOn_coordinatePotential_and_fieldStrength_eq hPC hW hA
  have hZW : Z ⊆ W := annulus_subset_annulus (by linarith) (by linarith)
  have hWB : W ⊆ ball z (8 * b) := annulus_subset_ball _ _ _
  have hdet : ∀ x ∈ W, |(e.coframe x).det| ≤ M ∧ 1 ≤ M * |(e.coframe x).det| := fun x hx =>
    by rw [hM]; exact det_bounds_of_frameBoundedOn (fun y hy => he.isInvertible y hy) hK x (hWB hx)
  have hKW : FrameBoundedOn e W 0 K := fun x hx => hK x (hWB hx)
  set d₂ : ℝ := 256 * L * max δ₂ 0 with hd₂
  set d₁ : ℝ := L * max δ₁ 0 with hd₁
  have hd₂0 : 0 ≤ d₂ := by positivity
  have hd₁0 : 0 ≤ d₁ := by positivity
  clear_value d₁ d₂
  have hout' : ∀ x ∈ annulus z (2 * b) (8 * b), ∀ i j, ‖fieldStrength Frame.flat A' x i j‖ ≤ d₂ / (4 * b) ^ 2 := by
    intro x hx i j
    have hxW : x ∈ W := annulus_subset_annulus (by linarith) le_rfl hx
    have h := norm_fieldStrength_coordinatePotential_le (t := max δ₂ 0 / b ^ 2) hKL hKW hcurv x hxW (fun m n =>
      (hout x hx m n).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))) i j
    have : 16 * L * (max δ₂ 0 / b ^ 2) = d₂ / (4 * b) ^ 2 := by rw [hd₂]; field_simp; ring
    rw [← this]; exact h
  have hin' : ∀ x ∈ annulus z (a / 8) (a / 2), ∀ i j, ‖fieldStrength Frame.flat A' x i j‖ ≤ d₁ / (a / 4) ^ 2 := by
    intro x hx i j
    have hxW : x ∈ W := annulus_subset_annulus le_rfl (by linarith) hx
    have h := norm_fieldStrength_coordinatePotential_le (t := max δ₁ 0 / a ^ 2) hKL hKW hcurv x hxW (fun m n =>
      (hin x hx m n).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))) i j
    have : 16 * L * (max δ₁ 0 / a ^ 2) = d₁ / (a / 4) ^ 2 := by rw [hd₁]; field_simp; ring
    rw [← this]; exact h
  have hgI : IntegrableOn (fieldStrengthNormSq e A) Z := integrableOn_annulus_of_continuousOn (continuousOn_fieldStrengthNormSq hW hA) (by linarith) (by linarith)
  have hcwI : ∀ f, IntegrableOn (flatTopologicalChargeDensity f A') Z := fun f =>
    integrableOn_annulus_of_continuousOn (continuousOn_flatTopologicalChargeDensity (isOpen_annulus _ _ _) hA' f) (by linarith) (by linarith)
  have hsm' : (∫ x in Z, fieldStrengthNormSq e A x) ≤ ε := hsm
  have hMε : M * ε * 256 ≤ 1 := by
    have h0 : 0 ≤ M * ε * 256 := by positivity
    have h1 : 1 ≤ 2 * L * (CE + 1) := by nlinarith
    have := mul_le_mul_of_nonneg_left h1 h0
    linarith
  have hsmall : ∀ f, |∫ x in Z, flatTopologicalChargeDensity f A' x| < 1 := by
    intro f
    have h : ‖∫ x in Z, flatTopologicalChargeDensity f A' x‖ ≤ ∫ x in Z, M * fieldStrengthNormSq e A x :=
      norm_integral_le_of_norm_le (hgI.const_mul M)
      (ae_restrict_of_forall_mem (measurableSet_annulus _ _ _) fun x hx => by
        rw [hcw x (hZW hx) f, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hdet x (hZW hx)).1 (abs_topologicalChargeDensity_le_fieldStrengthNormSq e A x f) (abs_nonneg _) hM0.le)
    rw [integral_const_mul, Real.norm_eq_abs] at h
    have := mul_le_mul_of_nonneg_left hsm' hM0.le
    linarith
  have hδ₂' : max δ₂ 0 ≤ ε := max_le hδ₂ hε0.le
  have hδ₁' : max δ₁ 0 ≤ ε := max_le hδ₁ hε0.le
  have hdE : d₂ ≤ εE := by
    have := mul_le_mul_of_nonneg_left hδ₂' (by positivity : (0 : ℝ) ≤ 256 * L); linarith
  have hdE' : d₁ ≤ εE := by
    have := mul_le_mul_of_nonneg_left hδ₁' hL0.le; nlinarith
  have hq : 512 * L * (CE + 1) * ε ≤ 1 := by
    have hq0 : 0 ≤ 512 * L * (CE + 1) * ε := by positivity
    have := mul_le_mul_of_nonneg_left hM1 hq0
    linarith
  have hsm2 : CE * (d₂ ^ 2 + d₁ ^ 2) < 2 := by
    have k₂ : (CE + 1) * d₂ ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hδ₂' (by positivity : (0 : ℝ) ≤ 256 * L * (CE + 1))
      rw [hd₂]; linarith
    have k₁ : (CE + 1) * d₁ ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hδ₁' (by positivity : (0 : ℝ) ≤ L * (CE + 1))
      have h2 : 0 ≤ L * (CE + 1) * ε := by positivity
      rw [hd₁]; linarith
    have := mul_sq_le_quarter_of_mul_le_half hCE hd₂0 k₂
    have := mul_sq_le_quarter_of_mul_le_half hCE hd₁0 k₁
    have e : CE * (d₂ ^ 2 + d₁ ^ 2) = CE * d₂ ^ 2 + CE * d₁ ^ 2 := by ring
    linarith
  have hcwB : ∀ f, |∫ x in Z, flatTopologicalChargeDensity f A' x| ≤ CE * (65536 * L ^ 2) * (δ₁ ^ 2 + δ₂ ^ 2) := by
    intro f
    have h := abs_integral_annulus_le_of_puncturedBall_near_integer hEnds A' z a b d₂ d₁ f ha hab hdE hdE' hA' hout' hin' (hsmall f) hsm2
    have e2 : d₂ ^ 2 ≤ 65536 * L ^ 2 * δ₂ ^ 2 := by
      have q : d₂ ^ 2 = 65536 * L ^ 2 * max δ₂ 0 ^ 2 := by rw [hd₂]; ring
      rw [q]; exact mul_le_mul_of_nonneg_left (max_zero_sq_le_sq δ₂) (by positivity)
    have e1 : d₁ ^ 2 ≤ 65536 * L ^ 2 * δ₁ ^ 2 := by
      have q : d₁ ^ 2 = L ^ 2 * max δ₁ 0 ^ 2 := by rw [hd₁]; ring
      have q2 := mul_le_mul_of_nonneg_left (max_zero_sq_le_sq δ₁) (sq_nonneg L)
      have q3 : 0 ≤ L ^ 2 * δ₁ ^ 2 := by positivity
      rw [q]; linarith
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_left (add_le_add e2 e1) hCE.le
    linarith
  obtain ⟨σ, hσ, hsg⟩ := exists_sign_abs_det_coframe_eq he
  have hpt : ∀ x ∈ Z, fieldStrengthNormSq e A x ≤ 2 * M ^ 2 * κ ^ 2 - M * σ * ∑ f, flatTopologicalChargeDensity f A' x := by
    intro x hx
    have hxW := hZW hx
    obtain ⟨hD, h1⟩ := hdet x hxW
    have hS : σ * ∑ f, flatTopologicalChargeDensity f A' x = |(e.coframe x).det| * ∑ f, topologicalChargeDensity f (fieldStrength e A x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hcw x hxW f, hsg x (hWB hxW)]; ring
    have hg0 := fieldStrengthNormSq_nonneg e A x
    have hp : ‖selfDualFieldStrength e A x‖ ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hκ x hx) 2
    have e1 : fieldStrengthNormSq e A x ≤ M * |(e.coframe x).det| * fieldStrengthNormSq e A x := by
      have := mul_le_mul_of_nonneg_right h1 hg0; linarith
    have e2 : |(e.coframe x).det| * ‖selfDualFieldStrength e A x‖ ^ 2 ≤ M * κ ^ 2 :=
      mul_le_mul hD hp (sq_nonneg _) hM0.le
    have e3 := mul_le_mul_of_nonneg_left e2 hM0.le
    have e4 : M * σ * ∑ f, flatTopologicalChargeDensity f A' x = M * (|(e.coframe x).det| * ∑ f, topologicalChargeDensity f (fieldStrength e A x)) := by
      rw [mul_assoc, hS]
    have e5 : M * |(e.coframe x).det| * fieldStrengthNormSq e A x = 2 * (M * (|(e.coframe x).det| * ‖selfDualFieldStrength e A x‖ ^ 2)) -
        M * (|(e.coframe x).det| * ∑ f, topologicalChargeDensity f (fieldStrength e A x)) := by
      rw [fieldStrengthNormSq_eq_two_mul_selfDual_sub_charge]; ring
    rw [e4]
    have e6 : M * (M * κ ^ 2) = M ^ 2 * κ ^ 2 := by ring
    linarith
  have hvol : volume Z < ⊤ := (measure_mono (annulus_subset_ball z _ _)).trans_lt measure_ball_lt_top
  have hI := setIntegral_le_of_le_sub_signed_sum (measurableSet_annulus z _ _) hvol (fun f => flatTopologicalChargeDensity f A') hM0.le hσ hgI hcwI hpt
  have hvZ : volume.real Z ≤ 256 * b ^ 4 * vol := by
    have h := measureReal_mono (μ := volume) (annulus_subset_ball z (a / 4) (4 * b))
      measure_ball_lt_top.ne
    rw [volume_real_ball_eq_pow_mul z (by positivity : (0 : ℝ) ≤ 4 * b), ← hV1d] at h
    have e : (4 * b) ^ 4 * vol = 256 * b ^ 4 * vol := by ring
    linarith
  have hsum : ∑ f, |∫ x in Z, flatTopologicalChargeDensity f A' x| ≤ NF * (CE * (65536 * L ^ 2) * (δ₁ ^ 2 + δ₂ ^ 2)) := by
    calc _ ≤ ∑ _f : GaugeFactor r s, CE * (65536 * L ^ 2) * (δ₁ ^ 2 + δ₂ ^ 2) :=
          Finset.sum_le_sum fun f _ => hcwB f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hNF]
  have t1 := mul_le_mul_of_nonneg_left hvZ (by positivity : (0 : ℝ) ≤ 2 * M ^ 2 * κ ^ 2)
  have t2 := mul_le_mul_of_nonneg_left hsum hM0.le
  have n1 : 0 ≤ (2 * M ^ 2 * (256 * vol)) * (δ₁ ^ 2 + δ₂ ^ 2) := by positivity
  have n2 : 0 ≤ (M * NF * CE * (65536 * L ^ 2)) * (κ ^ 2 * b ^ 4) := by positivity
  have n3 : 0 ≤ δ₁ ^ 2 + δ₂ ^ 2 + κ ^ 2 * b ^ 4 := by positivity
  show (∫ y in Z, fieldStrengthNormSq e A y) ≤ C₀ * (δ₁ ^ 2 + δ₂ ^ 2 + κ ^ 2 * b ^ 4)
  rw [hC₀]
  have hI' : (∫ y in Z, fieldStrengthNormSq e A y) ≤ 2 * M ^ 2 * κ ^ 2 * volume.real Z +
      M * ∑ f, |∫ x in Z, flatTopologicalChargeDensity f A' x| := hI
  nlinarith

theorem endsCurvatureBound_of_pullback [Fact PuncturedBallCharacteristicIntegralNearInteger] [Fact FieldStrengthPullbackNaturality] : AnnulusCurvatureEnergyBoundByEndCurvature :=
  annulusEnergyBoundByEnds_of_nearInteger_of_pullback (Fact.out : PuncturedBallCharacteristicIntegralNearInteger) (Fact.out : FieldStrengthPullbackNaturality)

instance instFactCurvatureBoundByEnds [Fact PuncturedBallCharacteristicIntegralNearInteger] [Fact FieldStrengthPullbackNaturality] : Fact AnnulusCurvatureEnergyBoundByEndCurvature :=
  ⟨endsCurvatureBound_of_pullback⟩

end MonopoleEquations
