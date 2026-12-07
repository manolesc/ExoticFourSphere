import MonopoleEquations.ThinTubeGluing.LocallyUniformSubsequenceLimit
open scoped Topology ContDiff
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeSequenceLimit
variable {r s : ℕ}

theorem exists_closedBall_subset_of_isOpen (U : Set RealFourSpace) (hU : IsOpen U) (x : RealFourSpace) (hx : x ∈ U) :
    ∃ ρ > 0, closedBall x ρ ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  exact ⟨ε / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hsub⟩

theorem exists_norm_le_on_closedBall {X : Type} [NormedAddCommGroup X] (U : Set RealFourSpace) (F : RealFourSpace → X) (hF : ContinuousOn F U)
    (x : RealFourSpace) (ρ : ℝ) (hρ : closedBall x ρ ⊆ U) : ∃ C, 0 ≤ C ∧ ∀ y ∈ closedBall x ρ, ‖F y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall x ρ).exists_bound_of_continuousOn (hF.mono hρ)
  exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩

theorem exists_closedBall_norm_le_frameInverse_potentials (U : Set RealFourSpace) (hU : IsOpen U) (e : Frame) (he : e.IsSmoothOn U) (A A' : GaugePotential r s)
    (hA : ContDiffOn ℝ ∞ A U) (hA' : ContDiffOn ℝ ∞ A' U) (x : RealFourSpace) (hx : x ∈ U) :
    ∃ ρ > 0, closedBall x ρ ⊆ U ∧ ∃ C, 0 ≤ C ∧ ∀ y ∈ closedBall x ρ,
      ‖(e y).inverse‖ ≤ C ∧ ‖A y‖ ≤ C ∧ ‖A' y‖ ≤ C := by
  obtain ⟨ρ, hρ, hsub⟩ := exists_closedBall_subset_of_isOpen U hU x hx
  obtain ⟨C1, h1, hC1⟩ := exists_norm_le_on_closedBall U _ (contDiffOn_frame_inverse e U he).continuousOn x ρ hsub
  obtain ⟨C2, h2, hC2⟩ := exists_norm_le_on_closedBall U _ hA.continuousOn x ρ hsub
  obtain ⟨C3, h3, hC3⟩ := exists_norm_le_on_closedBall U _ hA'.continuousOn x ρ hsub
  refine ⟨ρ, hρ, hsub, max C1 (max C2 C3), le_max_of_le_left h1, fun y hy => ⟨?_, ?_, ?_⟩⟩
  · exact (hC1 y hy).trans (le_max_left _ _)
  · exact (hC2 y hy).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC3 y hy).trans ((le_max_right _ _).trans (le_max_right _ _))

end GaugeSequenceLimit

open GaugeSequenceLimit in
theorem gaugeTransformLimitRegularity_of_gaugeCovariance [Fact CurvatureGaugeCovariant] [Fact FactorwiseNormalizeIsSmoothRetraction] : GaugeTransformLimitRegularity := by
  intro r s U e A A' g he hA hA' hg hconv
  have hU : IsOpen U := he.isOpen
  have GC := (Fact.out : CurvatureGaugeCovariant)
  have NF := (Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s
  set T := ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s)‖ with hT
  have hT0 : 0 ≤ T := norm_nonneg _
  have hder : ∀ n, ∀ y ∈ U, fderiv ℝ (g n) y =
      intertwiningDefect ((e y).inverse, g n y, A y, gaugeTransform e (g n) A y) := fun n y hy =>
    fderiv_eq_intertwiningDefect e y (he.isInvertible y hy) (g n) (A y) (gaugeTransform e (g n) A y)
      ((GC r s e U A (g n) he hA (hg n)).2.2.1 y hy)
  have hn1 : ∀ n, ∀ y ∈ U, ‖g n y‖ ≤ 1 := fun n y hy => (NF.2.1 _ ((hg n).mem_unitary y hy)).1
  have hdiff : ∀ n, ∀ y ∈ U, DifferentiableAt ℝ (g n) y := fun n y hy =>
    ((hg n).contDiffOn.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  have hconv' := Metric.tendstoUniformlyOn_iff.mp hconv
  have hlip : ∀ x ∈ U, ∃ ρ > 0, ∃ L, 0 ≤ L ∧ ball x ρ ⊆ U ∧ ∀ᶠ n in atTop,
      ∀ y ∈ ball x ρ, ∀ z ∈ ball x ρ, dist (g n y) (g n z) ≤ L * dist y z := by
    intro x hx
    obtain ⟨ρ, hρ, hsub, C, hC0, hC⟩ := exists_closedBall_norm_le_frameInverse_potentials U hU e he A A' hA hA' x hx
    refine ⟨ρ, hρ, 4 * C * (T * ((C + (C + 1)) * 1)), by positivity,
      ball_subset_closedBall.trans hsub, ?_⟩
    filter_upwards [hconv' 1 one_pos] with n hn y hy z hz
    have hbd : ∀ w ∈ ball x ρ, ‖fderiv ℝ (g n) w‖ ≤ 4 * C * (T * ((C + (C + 1)) * 1)) := by
      intro w hw
      have hwU : w ∈ U := hsub (ball_subset_closedBall hw)
      obtain ⟨c1, c2, c3⟩ := hC w (ball_subset_closedBall hw)
      have c4 : ‖gaugeTransform e (g n) A w‖ ≤ C + 1 := by
        have := hn w hwU
        rw [dist_eq_norm] at this
        have := norm_le_norm_add_norm_sub' (gaugeTransform e (g n) A w) (A' w)
        rw [norm_sub_rev] at this
        linarith
      rw [hder n w hwU]
      refine (norm_intertwiningDefect_le _ _ _ _).trans ?_
      gcongr
      exact hn1 n w hwU
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_ball x ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => hdiff n w (hsub (ball_subset_closedBall hw))) hbd hz hy
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense RealFourSpace
  obtain ⟨ψ, hψ, hψc⟩ := exists_strictMono_tendsto_of_countable (S ∩ U) (hSc.mono inter_subset_left) _ NF.1 g
    (fun n d hd => (hg n).mem_unitary d hd.2)
  have hlipψ : ∀ x ∈ U, ∃ ρ > 0, ∃ L, 0 ≤ L ∧ ball x ρ ⊆ U ∧ ∀ᶠ n in atTop,
      ∀ y ∈ ball x ρ, ∀ z ∈ ball x ρ, dist (g (ψ n) y) (g (ψ n) z) ≤ L * dist y z := by
    intro x hx
    obtain ⟨ρ, hρ, L, hL, hsub, hev⟩ := hlip x hx
    exact ⟨ρ, hρ, L, hL, hsub, hψ.tendsto_atTop.eventually hev⟩
  obtain ⟨h, hpt, hloc⟩ := exists_tendstoLocallyUniformlyOn_of_dense U (fun n => g (ψ n)) S hSd hlipψ
    (fun d hd => by obtain ⟨a, ha⟩ := hψc d hd; exact ha.cauchySeq)
  have hunit : ∀ y ∈ U, h y ∈ unitary (GaugeAmbientAlgebra r s) := fun y hy =>
    NF.1.isClosed.mem_of_tendsto (hpt y hy) (Eventually.of_forall fun n => (hg _).mem_unitary y hy)
  set G : RealFourSpace → RealFourSpace →L[ℝ] GaugeAmbientAlgebra r s := fun y => intertwiningDefect ((e y).inverse, h y, A y, A' y) with hGdef
  have hdc : TendstoLocallyUniformlyOn (fun n y => fderiv ℝ (g (ψ n)) y) G atTop U := by
    refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ?_
    obtain ⟨ρ, hρ, hsub, C, hC0, hC⟩ := exists_closedBall_norm_le_frameInverse_potentials U hU e he A A' hA hA' x hx
    set K := 4 * C * T * (2 * C + 1) with hK
    have hK0 : 0 ≤ K := by positivity
    set η := ε / (K + 1) with hη
    have hη0 : 0 < η := by positivity
    have hKη : K * η < ε := by
      rw [hη, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    obtain ⟨t, ht, htev⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hloc η hη0 x hx
    refine ⟨t ∩ ball x ρ, inter_mem ht (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hρ)), ?_⟩
    filter_upwards [htev, hψ.tendsto_atTop.eventually (hconv' η hη0)] with n hn hn' y hy
    have hyU : y ∈ U := hsub (ball_subset_closedBall hy.2)
    obtain ⟨c1, c2, c3⟩ := hC y (ball_subset_closedBall hy.2)
    have d1 : ‖h y - g (ψ n) y‖ ≤ η := by rw [← dist_eq_norm]; exact (hn y hy.1).le
    have d2 : ‖A' y - gaugeTransform e (g (ψ n)) A y‖ ≤ η := by rw [← dist_eq_norm]; exact (hn' y hyU).le
    rw [dist_eq_norm, hder (ψ n) y hyU, hGdef]
    refine lt_of_le_of_lt (norm_intertwiningDefect_sub_le _ _ _ _ _ _) (lt_of_le_of_lt ?_ hKη)
    calc _ ≤ 4 * C * (T * ((C + C) * η + η * 1)) := by
          gcongr
          exact hn1 _ y hyU
      _ = K * η := by rw [hK]; ring
  have hfd : ∀ y ∈ U, HasFDerivAt h (G y) y := fun y hy =>
    hasFDerivAt_of_tendstoLocallyUniformlyOn hU hdc
      (fun n z hz => (hdiff (ψ n) z hz).hasFDerivAt) hpt hy
  have hdh : DifferentiableOn ℝ h U := fun y hy => (hfd y hy).differentiableAt.differentiableWithinAt
  have hco := contDiffOn_frame_inverse e U he
  have hk : ∀ k : ℕ, ContDiffOn ℝ k h U := by
    intro k
    induction k with
    | zero => exact contDiffOn_zero.mpr hdh.continuousOn
    | succ k ih =>
      have hle : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
      have hG : ContDiffOn ℝ k G U :=
        (contDiff_intertwiningDefect.of_le hle).comp_contDiffOn
          ((hco.of_le hle).prodMk (ih.prodMk ((hA.of_le hle).prodMk (hA'.of_le hle))))
      have := (contDiffOn_succ_iff_fderiv_of_isOpen (n := (k : WithTop ℕ∞)) hU).mpr
        ⟨hdh, by simp, hG.congr fun y hy => (hfd y hy).fderiv⟩
      exact_mod_cast this
  have hsm : ContDiffOn ℝ ∞ h U := contDiffOn_infty.mpr hk
  have heq : EqOn (gaugeTransform e h A) A' U := by
    intro y hy
    have hd : ∀ i, e.directionalDeriv i h y = h y * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A y i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (A' y i) * h y := by
      intro i
      rw [Frame.directionalDeriv, (hfd y hy).fderiv, hGdef]
      exact intertwiningDefect_basisVector e y (he.isInvertible y hy) _ _ _ i
    have hu := hunit y hy
    ext i
    simp only [gaugeTransform]
    rw [hd i, sub_mul, mul_assoc (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A' y i)), Unitary.mul_star_self_of_mem hu, mul_one,
      map_sub, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra, GaugeAlgebraBracketFormulas.adjointAction_def, sub_sub_cancel]
  exact ⟨ψ, h, hψ, ⟨hsm, hunit⟩, heq, hloc⟩

instance instFactGaugeTransformLimitRegularity [Fact CurvatureGaugeCovariant] [Fact FactorwiseNormalizeIsSmoothRetraction] : Fact GaugeTransformLimitRegularity :=
  ⟨gaugeTransformLimitRegularity_of_gaugeCovariance⟩

end MonopoleEquations
