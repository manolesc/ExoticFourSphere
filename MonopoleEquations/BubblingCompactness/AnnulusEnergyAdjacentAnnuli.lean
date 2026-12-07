import MonopoleEquations.BubblingCompactness.AnnulusChargeEnergy
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusChargeEstimates

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem ball_subset_annulus {x z : RealFourSpace} {ρ c d c' d' : ℝ} (h : x ∈ annulus z c' d') (hc : c ≤ c' - ρ)
    (hd : d' + ρ ≤ d) : ball x ρ ⊆ annulus z c d := by
  intro y hy
  obtain ⟨h1, h2⟩ := h
  rw [mem_ball] at h1 hy; rw [mem_closedBall, not_le] at h2
  have t1 := dist_triangle y x z
  have t2 := dist_triangle x y z
  rw [dist_comm x y] at t2
  exact ⟨mem_ball.2 (by linarith), fun h => by rw [mem_closedBall] at h; linarith⟩

theorem volume_real_ball_eq_pow_four_mul (x : RealFourSpace) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (ball x R) = R ^ 4 * volume.real (ball (0 : RealFourSpace) 1) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball volume x hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]

theorem energy_annulus_le_energy_adjacent_annuli (hPC : FieldStrengthPullbackNaturality) (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ)
    {K κ εR CR CΦ CE εE ε : ℝ}
    (hEps : ∀ (D : LocalConfiguration r s V) (x : RealFourSpace) (ρ κ : ℝ), D.IsSmooth → 0 < ρ → ρ ≤ 1 → ball x ρ ⊆ D.domain →
      FrameBoundedOn D.frame (ball x ρ) 2 K → D.BackgroundJetBoundOn P τ 3 (ball x ρ) κ →
      IntegrableOn (D.jetNormSq P 0) (ball x ρ) → D.energy P (ball x ρ) ≤ εR →
      D.jetNormSq P 0 x ≤ CR * (κ ^ 6 * ρ ^ 2 + D.energy P (ball x ρ) / ρ ^ 4)) (hCR : 0 < CR)
    (hPhi : ∀ (D : LocalConfiguration r s V) (z : RealFourSpace) (a b : ℝ), D.IsSmooth → 0 < a → 4 * a ≤ b → 2 * b ≤ 1 →
      annulus z (a / 2) (2 * b) ⊆ D.domain → FrameBoundedOn D.frame (annulus z (a / 2) (2 * b)) 2 K →
      D.BackgroundJetBoundOn P τ 3 (annulus z (a / 2) (2 * b)) κ →
      IntegrableOn (D.jetNormSq P 0) (annulus z (a / 2) (2 * b)) →
      D.energy P (annulus z (a / 2) (2 * b)) ≤ 1 →
      (∫ y in annulus z a b, iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) 1 D.spinor y) ≤ CΦ * b)
    (hE : ∀ (J : Type) [Fintype J] (A : GaugePotential r s)
      (x₀ : RealFourSpace) (ρ δ : ℝ) (p : J → RealFourSpace) (σ δ' : J → ℝ), 0 < ρ → δ ≤ εE →
      (∀ j, 0 < σ j ∧ δ' j ≤ εE) →
      (∀ j, ball (p j) (2 * σ j) ⊆ ball x₀ (ρ / 2)) →
      (Pairwise fun i j => Disjoint (ball (p i) (2 * σ i)) (ball (p j) (2 * σ j))) →
      ContDiffOn ℝ ∞ A (ball x₀ (2 * ρ) \ ⋃ j, closedBall (p j) (σ j / 2)) →
      (∀ x ∈ annulus x₀ (ρ / 2) (2 * ρ), ∀ a b, ‖fieldStrength Frame.flat A x a b‖ ≤ δ / ρ ^ 2) →
      (∀ j, ∀ x ∈ annulus (p j) (σ j / 2) (2 * σ j), ∀ a b,
        ‖fieldStrength Frame.flat A x a b‖ ≤ δ' j / σ j ^ 2) →
      ∀ f : GaugeFactor r s, ∃ n : ℤ, (f.isRight → n = 0) ∧
        |(∫ x in ball x₀ ρ \ ⋃ j, closedBall (p j) (σ j), flatTopologicalChargeDensity f A x) - 8 * Real.pi ^ 2 * n| ≤
          CE * (δ ^ 2 + ∑ j, δ' j ^ 2))
    (hCE : 0 < CE) (hεE : 0 < εE)
    {M0 Kc Cp vol : ℝ} (hM0 : M0 = 4096 * K ^ 4 * CR) (hKc : Kc = 24 * K ^ 4)
    (hCp : Cp = 3 * (1 + momentMapBound P τ) ^ 2) (hballVol : vol = volume.real (ball (0 : RealFourSpace) 1))
    (D : LocalConfiguration r s V) (z : RealFourSpace) (a b : ℝ) (hok : D.IsSmooth) (ha : 0 < a) (hab : a ≤ b) (hb : 16 * b ≤ 1)
    (hU : annulus z (a / 16) (16 * b) ⊆ D.domain) (he : D.frame.IsSmoothOn (ball z (16 * b)))
    (hK : FrameBoundedOn D.frame (ball z (16 * b)) 2 K) (hbg : D.BackgroundJetBoundOn P τ 3 (annulus z (a / 16) (16 * b)) κ)
    (hint : IntegrableOn (D.jetNormSq P 0) (annulus z (a / 16) (16 * b)))
    (hEW : D.energy P (annulus z (a / 16) (16 * b)) ≤ ε) (hεR : ε ≤ εR) (hε1 : ε ≤ 1)
    (hs1 : M0 * (κ ^ 6 * b ^ 6 + ε) ≤ εE ^ 2) (hs2 : CE * (M0 * (κ ^ 6 * b ^ 6 + ε)) < 1)
    (hs3 : Kc * ε < 1) :
    D.energy P (annulus z a b) ≤ Kc * Fintype.card (GaugeFactor r s) * CE * M0 *
        (D.energy P (annulus z (a / 16) a) + D.energy P (annulus z b (16 * b))) +
      (Kc * (2 * Kc * Cp * κ ^ 4) * 256 * vol + Kc * Fintype.card (GaugeFactor r s) * CE * M0 * 2 * κ ^ 6 +
        4 * CΦ) * b := by
  have hb0 : 0 < b := ha.trans_le hab
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb0.ne'
  set W := annulus z (a / 16) (16 * b) with hW
  set Ein := D.energy P (annulus z (a / 16) a) with hEin_def
  set Eout := D.energy P (annulus z b (16 * b)) with hEout_def
  set Z := annulus z (a / 4) (4 * b) with hZ
  have hWball : W ⊆ ball z (16 * b) := sdiff_subset
  have heW : D.frame.IsSmoothOn W :=
    ⟨isOpen_annulus _ _ _, he.contDiffOn.mono hWball, fun x hx => he.isInvertible x (hWball hx)⟩
  have hAW : ContDiffOn ℝ ∞ D.potential W := hok.potential_contDiffOn.mono hU
  have hKW : FrameBoundedOn D.frame W 2 K := fun x hx => hK x (hWball hx)
  obtain ⟨hA', hent, hcw⟩ := contDiffOn_coordinatePotential_and_fieldStrength_eq hPC heW hAW
  set A' := coordinatePotential D.frame D.potential with hA'_def
  obtain ⟨σ, hσ, hsig⟩ := exists_sign_abs_det_coframe_eq he
  have coK : ∀ x ∈ W, ‖D.frame.coframe x‖ ^ 4 ≤ K ^ 4 := fun x hx =>
    pow_le_pow_left₀ (norm_nonneg _) (hKW x hx).1 4
  have eK : ∀ x ∈ W, ‖D.frame x‖ ^ 4 ≤ K ^ 4 := fun x hx => by
    have := (hKW x hx).2 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 4
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hM00 : 0 ≤ M0 := by rw [hM0]; positivity
  have hCp0 : 0 ≤ Cp := by rw [hCp]; positivity
  have hvol₀ : 0 ≤ vol := by rw [hballVol]; exact measureReal_nonneg
  have detco : ∀ x ∈ W, |(D.frame.coframe x).det| ≤ Kc := fun x hx => by
    rw [hKc]; exact (abs_det_le _).trans (by linarith [coK x hx])
  have detlow : ∀ x ∈ W, 1 ≤ Kc * |(D.frame.coframe x).det| := fun x hx => by
    have h1 := det_coframe_mul_det D.frame x (he.isInvertible x (hWball hx))
    have h2 : |(D.frame x).det| ≤ Kc := by rw [hKc]; exact (abs_det_le _).trans (by linarith [eK x hx])
    have h3 : |(D.frame.coframe x).det| * |(D.frame x).det| = 1 := by rw [← abs_mul, h1, abs_one]
    calc (1 : ℝ) = |(D.frame.coframe x).det| * |(D.frame x).det| := h3.symm
      _ ≤ |(D.frame.coframe x).det| * Kc := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = _ := mul_comm _ _
  have Fb : ∀ x ∈ W, ∀ i k, ‖fieldStrength Frame.flat A' x i k‖ ^ 2 ≤ 16 * K ^ 4 * D.jetNormSq P 0 x :=
    fun x hx i k => by
    have h1 := norm_sq_le_of_eq_sum_matrixEntry_smul (fieldStrength D.frame D.potential x) (fieldStrength Frame.flat A' x) (D.frame.coframe x) i k (hent x hx i k)
    have h2 : ∑ m, ∑ n, ‖fieldStrength D.frame D.potential x m n‖ ^ 2 ≤ D.jetNormSq P 0 x := fieldStrengthNormSq_le_jetNormSq P D x
    have h3 : 0 ≤ ∑ m, ∑ n, ‖fieldStrength D.frame D.potential x m n‖ ^ 2 := fieldStrengthNormSq_nonneg _ _ _
    exact h1.trans (mul_le_mul (by linarith [coK x hx]) h2 h3 (by positivity))
  have hEWR : D.energy P W ≤ εR := hEW.trans hεR
  have hpt : ∀ (S : Set RealFourSpace) (x : RealFourSpace) (ρ : ℝ), 0 < ρ → ρ ≤ 1 → ball x ρ ⊆ S → S ⊆ W →
      D.jetNormSq P 0 x ≤ CR * (κ ^ 6 * ρ ^ 2 + D.energy P S / ρ ^ 4) := fun S x ρ h1 h2 h3 h4 =>
    jetNormSq_le_of_ball_subset P τ hEps hCR D hok h1 h2 h3 h4 hU hKW hbg hint hEWR
  have hEin0 : 0 ≤ Ein := energy_nonneg P D _
  have hEout0 : 0 ≤ Eout := energy_nonneg P D _
  have hEin : Ein ≤ ε := (energy_le_energy_of_subset P D hint (annulus_subset_annulus (le_refl _) (by linarith))).trans hEW
  have hEout : Eout ≤ ε := (energy_le_energy_of_subset P D hint (annulus_subset_annulus (by linarith) (le_refl _))).trans hEW
  set δ := Real.sqrt (M0 * (κ ^ 6 * b ^ 6 + Eout)) with hδ_def
  set δ' := Real.sqrt (M0 * (κ ^ 6 * b ^ 6 + Ein)) with hδ'_def
  have hδsq : δ ^ 2 = M0 * (κ ^ 6 * b ^ 6 + Eout) := Real.sq_sqrt (by positivity)
  have hδ'sq : δ' ^ 2 = M0 * (κ ^ 6 * b ^ 6 + Ein) := Real.sq_sqrt (by positivity)
  have hX : M0 * (κ ^ 6 * b ^ 6 + Eout) ≤ M0 * (κ ^ 6 * b ^ 6 + ε) := by gcongr
  have hX' : M0 * (κ ^ 6 * b ^ 6 + Ein) ≤ M0 * (κ ^ 6 * b ^ 6 + ε) := by gcongr
  have hδE : δ ≤ εE := by
    rw [← Real.sqrt_sq hεE.le]; exact Real.sqrt_le_sqrt (hX.trans hs1)
  have hδ'E : δ' ≤ εE := by
    rw [← Real.sqrt_sq hεE.le]; exact Real.sqrt_le_sqrt (hX'.trans hs1)
  have hout : ∀ x ∈ annulus z (2 * b) (8 * b), ∀ i k, ‖fieldStrength Frame.flat A' x i k‖ ≤ δ / (4 * b) ^ 2 := by
    intro x hx i k
    have hxW : x ∈ W := annulus_subset_annulus (by linarith) (by linarith) hx
    have h1 := hpt (annulus z b (16 * b)) x b hb0 (by linarith)
      (ball_subset_annulus hx (by linarith) (by linarith)) (annulus_subset_annulus (by linarith) le_rfl)
    have h3 : ‖fieldStrength Frame.flat A' x i k‖ ^ 2 ≤ (δ / (4 * b) ^ 2) ^ 2 := by
      rw [div_pow, hδsq, hM0]
      calc _ ≤ 16 * K ^ 4 * D.jetNormSq P 0 x := Fb x hxW i k
        _ ≤ 16 * K ^ 4 * (CR * (κ ^ 6 * b ^ 2 + Eout / b ^ 4)) := by gcongr
        _ = _ := by field_simp; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (by positivity))
      two_ne_zero).1 h3
  have hin : ∀ x ∈ annulus z (a / 8) (a / 2), ∀ i k, ‖fieldStrength Frame.flat A' x i k‖ ≤ δ' / (a / 4) ^ 2 := by
    intro x hx i k
    have hxW : x ∈ W := annulus_subset_annulus (by linarith) (by linarith) hx
    have h1 := hpt (annulus z (a / 16) a) x (a / 16) (by positivity) (by linarith)
      (ball_subset_annulus hx (by linarith) (by linarith)) (annulus_subset_annulus le_rfl (by linarith))
    have hab6 : κ ^ 6 * (a / 16) ^ 6 ≤ κ ^ 6 * b ^ 6 := by
      have : (a / 16) ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h3 : ‖fieldStrength Frame.flat A' x i k‖ ^ 2 ≤ (δ' / (a / 4) ^ 2) ^ 2 := by
      rw [div_pow, hδ'sq, hM0]
      calc _ ≤ 16 * K ^ 4 * D.jetNormSq P 0 x := Fb x hxW i k
        _ ≤ 16 * K ^ 4 * (CR * (κ ^ 6 * (a / 16) ^ 2 + Ein / (a / 16) ^ 4)) := by gcongr
        _ = 4096 * K ^ 4 * CR * (κ ^ 6 * (a / 16) ^ 6 + Ein) / (a / 4) ^ 4 := by
            field_simp; ring
        _ ≤ 4096 * K ^ 4 * CR * (κ ^ 6 * b ^ 6 + Ein) / (a / 4) ^ 4 := by gcongr
        _ = _ := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (by positivity))
      two_ne_zero).1 h3
  have hZW : Z ⊆ W := annulus_subset_annulus (by linarith) (by linarith)
  have hZm : MeasurableSet Z := measurableSet_annulus _ _ _
  have hjZ : IntegrableOn (D.jetNormSq P 0) Z := hint.mono_set hZW
  have cwpt : ∀ x ∈ W, ∀ f, |flatTopologicalChargeDensity f A' x| ≤ Kc * D.jetNormSq P 0 x := fun x hx f => by
    rw [hcw x hx f, abs_mul]
    exact mul_le_mul (detco x hx) ((topologicalChargeDensity_le_fieldStrengthNormSq _ _ _ f).trans (fieldStrengthNormSq_le_jetNormSq P D x)) (abs_nonneg _) hKc0
  have hsmall : ∀ f, |∫ x in Z, flatTopologicalChargeDensity f A' x| < 1 := fun f => by
    have h1 : ‖∫ x in Z, flatTopologicalChargeDensity f A' x‖ ≤ ∫ x in Z, Kc * D.jetNormSq P 0 x :=
      norm_integral_le_of_norm_le (hjZ.const_mul Kc) ((ae_restrict_iff' hZm).2
        (Eventually.of_forall fun x hx => by rw [Real.norm_eq_abs]; exact cwpt x (hZW hx) f))
    rw [integral_const_mul, Real.norm_eq_abs] at h1
    have h2 : ∫ x in Z, D.jetNormSq P 0 x ≤ ε := (energy_le_energy_of_subset P D hint hZW).trans hEW
    calc _ ≤ _ := h1
      _ ≤ Kc * ε := mul_le_mul_of_nonneg_left h2 hKc0
      _ < 1 := hs3
  have hsm2 : CE * (δ ^ 2 + δ' ^ 2) < 2 := by
    rw [hδsq, hδ'sq]; nlinarith
  have hends : ∀ f, |∫ x in Z, flatTopologicalChargeDensity f A' x| ≤ CE * (δ ^ 2 + δ' ^ 2) := fun f =>
    abs_integral_charge_annulus_le hE A' z a b δ δ' f ha hab hδE hδ'E (hA'.mono (annulus_subset_annulus (by linarith) (by linarith)))
      hout hin (hsmall f) hsm2
  have hmain : ∀ x ∈ Z, fieldStrengthNormSq D.frame D.potential x ≤
      Kc * (2 * Kc * Cp * κ ^ 4) - Kc * σ * ∑ f, flatTopologicalChargeDensity f A' x := by
    intro x hx
    have hxW := hZW hx
    have hxB := hWball hxW
    obtain ⟨hbgx, hΦx⟩ := hbg x hxW
    have hfp : ‖selfDualFieldStrength D.frame D.potential x‖ ^ 2 ≤ Cp * κ ^ 4 := by rw [hCp]; exact norm_selfDualFieldStrength_sq_le P τ D x κ hbgx hΦx
    have hsum : ∑ f, flatTopologicalChargeDensity f A' x = (D.frame.coframe x).det * ∑ f, topologicalChargeDensity f (fieldStrength D.frame D.potential x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => hcw x hxW f
    have e1 : |(D.frame.coframe x).det| * fieldStrengthNormSq D.frame D.potential x =
        2 * (|(D.frame.coframe x).det| * ‖selfDualFieldStrength D.frame D.potential x‖ ^ 2) - σ * ∑ f, flatTopologicalChargeDensity f A' x := by
      rw [fieldStrengthNormSq_eq_selfDual_sub_topologicalCharge, hsum, hsig x hxB]; ring
    have h0 := fieldStrengthNormSq_nonneg D.frame D.potential x
    have hl := detlow x hxW
    have h4 : |(D.frame.coframe x).det| * ‖selfDualFieldStrength D.frame D.potential x‖ ^ 2 ≤ Kc * (Cp * κ ^ 4) :=
      mul_le_mul (detco x hxW) hfp (sq_nonneg _) hKc0
    calc fieldStrengthNormSq D.frame D.potential x ≤ Kc * (|(D.frame.coframe x).det| * fieldStrengthNormSq D.frame D.potential x) :=
          (le_mul_of_one_le_left h0 hl).trans_eq (mul_assoc _ _ _)
      _ = Kc * (2 * (|(D.frame.coframe x).det| * ‖selfDualFieldStrength D.frame D.potential x‖ ^ 2) - σ * ∑ f, flatTopologicalChargeDensity f A' x) := by rw [e1]
      _ ≤ Kc * (2 * (Kc * (Cp * κ ^ 4)) - σ * ∑ f, flatTopologicalChargeDensity f A' x) :=
          mul_le_mul_of_nonneg_left (by linarith) hKc0
      _ = _ := by ring
  have hgZ : IntegrableOn (fieldStrengthNormSq D.frame D.potential) Z :=
    integrableOn_annulus_of_continuousOn (continuousOn_fieldStrengthNormSq heW hAW) (by linarith) (by linarith)
  have hcwZ : ∀ f, IntegrableOn (flatTopologicalChargeDensity f A') Z := fun f =>
    integrableOn_annulus_of_continuousOn (continuousOn_flatTopologicalChargeDensity (isOpen_annulus _ _ _) hA' f) (by linarith) (by linarith)
  have hvolZ : volume Z < ⊤ := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
  have hIB := setIntegral_le_of_le_sub_signed_sum hZm hvolZ (g := fieldStrengthNormSq D.frame D.potential) (fun f => flatTopologicalChargeDensity f A') hKc0 hσ hgZ hcwZ hmain
  have hvol : volume.real Z ≤ 256 * b ^ 4 * vol := by
    calc volume.real Z ≤ volume.real (ball z (4 * b)) :=
          measureReal_mono sdiff_subset measure_ball_lt_top.ne
      _ = (4 * b) ^ 4 * vol := by rw [hballVol]; exact volume_real_ball_eq_pow_four_mul z (by positivity)
      _ = _ := by ring
  have hcard0 : (0 : ℝ) ≤ Fintype.card (GaugeFactor r s) := by positivity
  have hsumb : ∑ f, |∫ x in Z, flatTopologicalChargeDensity f A' x| ≤
      Fintype.card (GaugeFactor r s) * (CE * (δ ^ 2 + δ' ^ 2)) := by
    calc _ ≤ ∑ _f : GaugeFactor r s, CE * (δ ^ 2 + δ' ^ 2) := Finset.sum_le_sum fun f _ => hends f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set φ := iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) 1 D.spinor with hφ_def
  have hjeq : ∀ x, D.jetNormSq P 0 x = fieldStrengthNormSq D.frame D.potential x + φ x := fun x => jetNormSq_zero_eq P D x
  have hφint : ∀ T : Set RealFourSpace, T ⊆ W → MeasurableSet T → IntegrableOn (fieldStrengthNormSq D.frame D.potential) T →
      IntegrableOn φ T := fun T hT hTm hg =>
    ((hint.mono_set hT).sub hg).congr_fun (fun x _ => by
      show D.jetNormSq P 0 x - fieldStrengthNormSq D.frame D.potential x = φ x; rw [hjeq]; ring) hTm
  have hS0W : annulus z a b ⊆ W := annulus_subset_annulus (by linarith) (by linarith)
  have hS0Z : annulus z a b ⊆ Z := annulus_subset_annulus (by linarith) (by linarith)
  have hgS0 : IntegrableOn (fieldStrengthNormSq D.frame D.potential) (annulus z a b) :=
    integrableOn_annulus_of_continuousOn (continuousOn_fieldStrengthNormSq heW hAW) (by linarith) (by linarith)
  have hφS0 := hφint _ hS0W (measurableSet_annulus _ _ _) hgS0
  have hφZ := hφint _ hZW hZm hgZ
  have hsplit : D.energy P (annulus z a b) = (∫ x in annulus z a b, fieldStrengthNormSq D.frame D.potential x) + ∫ x in annulus z a b, φ x := by
    show ∫ y in annulus z a b, D.jetNormSq P 0 y = _
    rw [← integral_add hgS0 hφS0]
    exact integral_congr_ae (Eventually.of_forall fun x => hjeq x)
  have hg1 : ∫ x in annulus z a b, fieldStrengthNormSq D.frame D.potential x ≤ ∫ x in Z, fieldStrengthNormSq D.frame D.potential x :=
    setIntegral_mono_set hgZ (Eventually.of_forall fun x => fieldStrengthNormSq_nonneg _ _ x) hS0Z.eventuallyLE
  have hφ1 : ∫ x in annulus z a b, φ x ≤ ∫ x in Z, φ x :=
    setIntegral_mono_set hφZ (Eventually.of_forall fun x => iteratedCovariantDerivNormSq_nonneg _ _ _ _ x)
      hS0Z.eventuallyLE
  have hφ2 : ∫ x in Z, φ x ≤ CΦ * (4 * b) := by
    have hsub : annulus z (a / 4 / 2) (2 * (4 * b)) ⊆ W := annulus_subset_annulus (by linarith) (by linarith)
    exact hPhi D z (a / 4) (4 * b) hok (by positivity) (by linarith) (by linarith) (hsub.trans hU)
      (fun x hx => hKW x (hsub hx)) (fun x hx => hbg x (hsub hx)) (hint.mono_set hsub)
      ((energy_le_energy_of_subset P D hint hsub).trans (hEW.trans hε1))
  have hb1 : b ≤ 1 := by linarith
  have hb4 : b ^ 4 ≤ b := pow_le_of_le_one hb0.le hb1 (by norm_num)
  have hb6 : b ^ 6 ≤ b := pow_le_of_le_one hb0.le hb1 (by norm_num)
  have hQ0 : 0 ≤ Kc * (2 * Kc * Cp * κ ^ 4) :=
    mul_nonneg hKc0 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKc0) hCp0) (by positivity))
  have t1 : Kc * (2 * Kc * Cp * κ ^ 4) * volume.real Z ≤ Kc * (2 * Kc * Cp * κ ^ 4) * 256 * vol * b := by
    calc _ ≤ Kc * (2 * Kc * Cp * κ ^ 4) * (256 * b ^ 4 * vol) := mul_le_mul_of_nonneg_left hvol hQ0
      _ ≤ Kc * (2 * Kc * Cp * κ ^ 4) * (256 * b * vol) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hvol₀) hQ0
      _ = _ := by ring
  have hc : 0 ≤ Kc * Fintype.card (GaugeFactor r s) * CE * M0 * 2 * κ ^ 6 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKc0 hcard0) hCE.le) hM00)
      (by norm_num)) (by positivity)
  have t2 : Kc * (Fintype.card (GaugeFactor r s) * (CE * (δ ^ 2 + δ' ^ 2))) ≤
      Kc * Fintype.card (GaugeFactor r s) * CE * M0 * (Ein + Eout) +
        Kc * Fintype.card (GaugeFactor r s) * CE * M0 * 2 * κ ^ 6 * b := by
    rw [hδsq, hδ'sq]
    have := mul_le_mul_of_nonneg_left hb6 hc
    calc _ = Kc * Fintype.card (GaugeFactor r s) * CE * M0 * (Ein + Eout) +
          Kc * Fintype.card (GaugeFactor r s) * CE * M0 * 2 * κ ^ 6 * b ^ 6 := by ring
      _ ≤ _ := by linarith
  have t3 := mul_le_mul_of_nonneg_left hsumb hKc0
  rw [hsplit]
  linarith

end AnnulusChargeEstimates
end MonopoleEquations
