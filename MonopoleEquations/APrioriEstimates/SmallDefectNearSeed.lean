import MonopoleEquations.APrioriEstimates.SeedOrbitPolynomialSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace OrbitPenaltySmoothness

theorem iteratedFDerivBoundedOn_mono {u : RealFourSpace → ℝ} {S : Set RealFourSpace} {k k' : ℕ} {K K' : ℝ} (h : IteratedFDerivBoundedOn u S k K) (hk : k' ≤ k)
    (hK : K ≤ K') : IteratedFDerivBoundedOn u S k' K' := fun x hx j hj => (h x hx j (hj.trans hk)).trans hK

theorem frameBoundedOn_mono {e : Frame} {S : Set RealFourSpace} {k k' : ℕ} {K K' : ℝ} (h : FrameBoundedOn e S k K) (hk : k' ≤ k)
    (hK : K ≤ K') : FrameBoundedOn e S k' K' := fun x hx =>
  ⟨(h x hx).1.trans hK, fun j hj => ((h x hx).2 j (hj.trans hk)).trans hK⟩

theorem iteratedFDerivBoundedOn_const {S : Set RealFourSpace} {k : ℕ} {K c : ℝ} (hc : |c| ≤ K) : IteratedFDerivBoundedOn (fun _ => c) S k K := by
  intro x _ j _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa [norm_iteratedFDeriv_zero] using hc
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simpa using (abs_nonneg c).trans hc

end OrbitPenaltySmoothness
open OrbitPenaltySmoothness

theorem smallDefectNearSeed [Fact SmallAntiSelfDualEnergyRegularity] [Fact CutoffPerturbedSolutionBounds] [Fact SeedOrbitPolynomialBound] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact DoubletFirstMomentNormSqDecomp]
    [Fact SelfDualCurrentIdentities] [Fact SeedAndUnitaryGaugeReduction] : SmallDefectNearSeed := by
  intro δ₀ n hT K δ hδ
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  obtain ⟨⟨Kp, hKp, hpol⟩, hcont, hnn, -, -⟩ := (Fact.out : SeedOrbitPolynomialBound)
  have hP0 : SeedOrbitPolynomialBound := Fact.out
  obtain ⟨ε₀, hε₀, hS⟩ := (Fact.out : SmallAntiSelfDualEnergyRegularity) 2 2 RepresentationSpace bifundamentalDoubletFirstRep firstRepCouplings hV
  set K1 := max K 1 with hK1
  have hK1p : 0 < K1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨K', hK'1, hK'2, hPB⟩ := (Fact.out : CutoffPerturbedSolutionBounds) δ₀ n hT K 8 K1
  obtain ⟨r₀, hr₀, hr₀1, hS2⟩ := hS K' 1 one_pos
  obtain ⟨t, ht⟩ := hS2 5 K'
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ v : RepresentationSpace, ‖v‖ ≤ K → ‖fderiv ℝ seedOrbitPolynomial v‖ ≤ M := by
    have hcd := (contDiff_seedOrbitPolynomial (Fact.out : DoubletFirstMomentNormSqDecomp)).continuous_fderiv (by simp)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : RepresentationSpace) K).exists_bound_of_continuousOn hcd.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun v hv =>
      (hC v (mem_closedBall_zero_iff.mpr hv)).trans (le_max_left _ _)⟩
  set L := 4 * K1 * M * t ^ 2 with hL
  have hL0 : 0 ≤ L := by positivity
  set c := δ ^ 2 / (2 * Kp) with hc
  have hc0 : 0 < c := by positivity
  set s := min (r₀ / 2) (c / (2 * (L + 1))) with hs
  have hs0 : 0 < s := lt_min (by linarith) (by positivity)
  set v₀ := 1 / (24 * K1 ^ 4) with hv₀
  set I₀ := c / 2 * v₀ * volume.real (ball (0 : RealFourSpace) s) with hI₀d
  have hI₀ : 0 < I₀ := by
    have : 0 < volume.real (ball (0 : RealFourSpace) s) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos _ _ hs0).ne' measure_ball_lt_top.ne
    positivity
  refine ⟨min ε₀ (I₀ / 2), lt_min hε₀ (by linarith), ?_⟩
  intro D f σ hσ0 hσ1 hU hPin hFr hFf hpt hint
  have hok := hPin.isSmooth
  have hUo : IsOpen D.domain := hok.frame_isSmoothOn.isOpen
  have hf : ContDiffOn ℝ ∞ f D.domain := hPin.contDiffOn_f
  have hDc := continuousOn_defectDensity_mul_volumeDensity (Fact.out) (Fact.out) hV hcont hok hf
  have hInt : ∀ ρ < 1, IntegrableOn (fun y => defectDensity D.frame f D.potential D.spinor y * D.frame.volumeDensity y) (ball 0 ρ) := by
    intro ρ hρ
    have hsub : closedBall (0 : RealFourSpace) ρ ⊆ D.domain := by
      rw [hU]; exact closedBall_subset_ball hρ
    exact ((hDc.mono hsub).integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set
      ball_subset_closedBall
  have hvol0 : ∀ y, 0 ≤ D.frame.volumeDensity y := fun y => inv_nonneg.mpr (abs_nonneg _)
  have hdef : ∀ y, seedOrbitPolynomial (D.spinor y) ≤ defectDensity D.frame f D.potential D.spinor y ∧
      ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 ≤ defectDensity D.frame f D.potential D.spinor y := by
    intro y; unfold defectDensity
    constructor <;> nlinarith [sq_nonneg ‖twistedCovariantDeriv D.frame f D.potential D.spinor y‖, sq_nonneg ‖antiSelfDualFieldStrength D.frame D.potential y‖, hnn (D.spinor y)]
  have hPS := hPB K' le_rfl D f (fun _ => σ) (fun _ => 1) hPin
    (frameBoundedOn_mono hFr (by norm_num) (le_max_left _ _))
    (iteratedFDerivBoundedOn_mono hFf (by norm_num) (le_max_left _ _))
    (iteratedFDerivBoundedOn_const (by rw [abs_of_nonneg hσ0]; exact hσ1.trans (le_max_right _ _)))
    (iteratedFDerivBoundedOn_const (by rw [abs_one]; exact le_max_right _ _)) (fun x hx => (hpt x hx).1)
  have hJ : ∀ y ∈ ball (0 : RealFourSpace) r₀, D.FieldJetBound bifundamentalDoubletFirstRep 5 y t := by
    refine ht D _ _ 0 hU hPS hPS le_rfl (fun y hy => ?_) (fun ρ hρ => ?_)
    · linarith [(hpt y hy).1]
    · calc (∫ y in ball 0 ρ, ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 * D.frame.volumeDensity y)
          ≤ ∫ y in ball 0 ρ, defectDensity D.frame f D.potential D.spinor y * D.frame.volumeDensity y :=
            integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (hvol0 y))
              (hInt ρ hρ) (ae_of_all _ fun y => mul_le_mul_of_nonneg_right (hdef y).2 (hvol0 y))
        _ ≤ min ε₀ (I₀ / 2) := hint ρ hρ
        _ ≤ ε₀ := min_le_left _ _
  have hr₀U : ball (0 : RealFourSpace) r₀ ⊆ D.domain := by rw [hU]; exact ball_subset_ball hr₀1
  have hdiff : ∀ y ∈ ball (0 : RealFourSpace) r₀, DifferentiableAt ℝ (fun x => seedOrbitPolynomial (D.spinor x)) y := by
    intro y hy
    have hΦy : DifferentiableAt ℝ D.spinor y :=
      (hok.spinor_contDiffOn.contDiffAt (hUo.mem_nhds (hr₀U hy))).differentiableAt (by simp)
    exact ((contDiff_seedOrbitPolynomial (Fact.out)).differentiable (by simp) _).comp y hΦy
  have hbd : ∀ y ∈ ball (0 : RealFourSpace) r₀, ‖fderiv ℝ (fun x => seedOrbitPolynomial (D.spinor x)) y‖ ≤ L := by
    intro y hy
    have hJy := hJ y hy
    refine norm_fderiv_seedOrbitPolynomial_comp_le (A := D.potential) hP0 (Fact.out) hV hok.frame_isSmoothOn hok.spinor_contDiffOn (hr₀U hy)
      ((hFr y (hr₀U hy)).1.trans (le_max_left _ _)) (hM _ (hpt y (hr₀U hy)).1) hM0 (fun i => ?_)
    have := hJy.spinor_jetLe [i] (by simp)
    simpa [iteratedCovariantDerivAlong] using this
  have hlip : ∀ x ∈ ball (0 : RealFourSpace) r₀, seedOrbitPolynomial (D.spinor 0) - L * ‖x‖ ≤ seedOrbitPolynomial (D.spinor x) := by
    intro x hx
    have h := (convex_ball (0 : RealFourSpace) r₀).norm_image_sub_le_of_norm_fderiv_le hdiff hbd
      (mem_ball_self hr₀) hx
    rw [sub_zero, Real.norm_eq_abs] at h
    linarith [(abs_le.mp h).1]
  by_contra hcon
  have hcon' := not_lt.mp hcon
  have h0 : 2 * c ≤ seedOrbitPolynomial (D.spinor 0) := by
    have h1 := hpol (D.spinor 0)
    have h2 : δ ^ 2 ≤ distSeedOrbit (D.spinor 0) ^ 2 := pow_le_pow_left₀ hδ.le hcon' 2
    have h3 : 2 * c = δ ^ 2 / Kp := by rw [hc]; field_simp
    rw [h3, div_le_iff₀ hKp]; linarith
  have hsball : ∀ x ∈ ball (0 : RealFourSpace) s, c / 2 * v₀ ≤ defectDensity D.frame f D.potential D.spinor x * D.frame.volumeDensity x := by
    intro x hx
    have hxr : x ∈ ball (0 : RealFourSpace) r₀ := ball_subset_ball ((min_le_left _ _).trans (by linarith)) hx
    have hxU := hr₀U hxr
    have hnx : ‖x‖ < s := by simpa using hx
    have hLs : L * ‖x‖ ≤ c / 2 := by
      have h1 : L * ‖x‖ ≤ L * s := mul_le_mul_of_nonneg_left hnx.le hL0
      have h2 : L * s ≤ L * (c / (2 * (L + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL0
      have h3 : L * (c / (2 * (L + 1))) ≤ c / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hp : c / 2 ≤ seedOrbitPolynomial (D.spinor x) := by linarith [hlip x hxr]
    have hv : v₀ ≤ D.frame.volumeDensity x := one_div_le_volumeDensity_of_frameBoundedOn hK1p hok.frame_isSmoothOn (frameBoundedOn_mono hFr (Nat.zero_le _) (le_max_left _ _)) hxU
    calc c / 2 * v₀ ≤ seedOrbitPolynomial (D.spinor x) * D.frame.volumeDensity x := mul_le_mul hp hv (by positivity) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hdef x).1 (hvol0 x)
  have hs1 : s < 1 := (min_le_left _ _).trans_lt (by linarith)
  have h4 := mul_volumeReal_ball_le_setIntegral_of_le (hInt s hs1) hsball
  have h5 := hint s hs1
  have h6 : min ε₀ (I₀ / 2) ≤ I₀ / 2 := min_le_right _ _
  linarith [hI₀d]

instance instFactSmallDefectNearSeed
    [Fact SmallAntiSelfDualEnergyRegularity] [Fact CutoffPerturbedSolutionBounds] [Fact SeedOrbitPolynomialBound] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact DoubletFirstMomentNormSqDecomp]
    [Fact SelfDualCurrentIdentities] [Fact SeedAndUnitaryGaugeReduction] : Fact SmallDefectNearSeed := ⟨smallDefectNearSeed⟩

end MonopoleEquations
