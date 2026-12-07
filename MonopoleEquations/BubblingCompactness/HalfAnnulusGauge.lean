import MonopoleEquations.BubblingCompactness.HalfAnnulusContraction
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace HalfAnnulusContraction

def halfAnnulus (σ : ℝ) : Set RealFourSpace := annulus 0 (1 / 2) 2 ∩ {x | -‖x‖ / 2 < σ * x 0}

theorem mem_annulus_zero (x : RealFourSpace) (a b : ℝ) : x ∈ annulus 0 a b ↔ a < ‖x‖ ∧ ‖x‖ < b := by
  simp [annulus, and_comm]

theorem isOpen_annulus_zero (a b : ℝ) : IsOpen (annulus (0 : RealFourSpace) a b) := isOpen_ball.sdiff isClosed_closedBall

theorem isOpen_halfAnnulus (σ : ℝ) : IsOpen (halfAnnulus σ) :=
  (isOpen_annulus_zero _ _).inter (isOpen_lt (by fun_prop) (by fun_prop))

theorem norm_bounds_of_mem_halfAnnulus {σ : ℝ} {x : RealFourSpace} (hx : x ∈ halfAnnulus σ) :
    1 / 2 < ‖x‖ ∧ ‖x‖ < 2 ∧ -‖x‖ / 2 < σ * x 0 :=
  ⟨((mem_annulus_zero x _ _).1 hx.1).1, ((mem_annulus_zero x _ _).1 hx.1).2, hx.2⟩

theorem ne_zero_of_mem_halfAnnulus {σ : ℝ} {x : RealFourSpace} (hx : x ∈ halfAnnulus σ) : x ≠ 0 := by
  have := (norm_bounds_of_mem_halfAnnulus hx).1
  intro h; rw [h, norm_zero] at this; norm_num at this

theorem mem_closedHalfAnnulus_of_mem_halfAnnulus {σ : ℝ} {x : RealFourSpace} (hx : x ∈ halfAnnulus σ) : x ∈ closedHalfAnnulus σ := by
  obtain ⟨h1, h2, h3⟩ := norm_bounds_of_mem_halfAnnulus hx
  exact ⟨h1.le, h2.le, h3.le⟩

theorem isCompact_closedHalfAnnulus (σ : ℝ) : IsCompact (closedHalfAnnulus σ) := by
  refine (isCompact_closedBall (0 : RealFourSpace) 2).of_isClosed_subset ?_ ?_
  · have hc : Continuous fun x : RealFourSpace => x 0 := (EuclideanSpace.proj (0 : Fin 4)).continuous
    show IsClosed ({x : RealFourSpace | 1 / 2 ≤ ‖x‖} ∩ ({x | ‖x‖ ≤ 2} ∩ {x | -‖x‖ / 2 ≤ σ * x 0}))
    exact (isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le (continuous_norm.neg.div_const _) (continuous_const.mul hc)))
  · intro x hx
    simpa [mem_closedBall_zero_iff] using hx.2.1

theorem prod_halfAnnulus_subset_smoothLocus (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : univ ×ˢ halfAnnulus σ ⊆ smoothLocus σ := fun p hp => by
  have hx := ne_zero_of_mem_halfAnnulus hp.2
  exact ⟨hx, unnormalizedDirection_ne_zero σ hσ p hx (norm_bounds_of_mem_halfAnnulus hp.2).2.2.le⟩

theorem mapsTo_contraction_annulus (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : MapsTo (contraction σ) (univ ×ˢ halfAnnulus σ) (annulus 0 (1 / 2) 2) := by
  intro p hp
  obtain ⟨h1, h2, -⟩ := norm_bounds_of_mem_halfAnnulus hp.2
  rw [mem_annulus_zero, norm_contraction σ p (prod_halfAnnulus_subset_smoothLocus σ hσ hp).2]
  have h0 := timeReparam_nonneg p.1
  have h1' := timeReparam_le_one p.1
  rcases le_total ‖p.2‖ 1 with h | h
  · constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 h)]
  · constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 h)]

theorem exists_norm_fderiv_contraction_le (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ C0 : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedHalfAnnulus σ, ‖fderiv ℝ (contraction σ) (t, x)‖ ≤ C0 := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedHalfAnnulus σ) := isCompact_Icc.prod (isCompact_closedHalfAnnulus σ)
  have hsub : Icc (0 : ℝ) 1 ×ˢ closedHalfAnnulus σ ⊆ smoothLocus σ := fun p hp => by
    have hx : p.2 ≠ 0 := by
      have := hp.2.1
      intro h; rw [h, norm_zero] at this; norm_num at this
    exact ⟨hx, unnormalizedDirection_ne_zero σ hσ p hx hp.2.2.2⟩
  have hc : ContinuousOn (fderiv ℝ (contraction σ)) (smoothLocus σ) :=
    (contDiffOn_contraction σ).continuousOn_fderiv_of_isOpen (isOpen_smoothLocus σ) (by simp)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hsub)
  exact ⟨C, fun t ht x hx => hC (t, x) ⟨ht, hx⟩⟩

theorem norm_adjointAction_of_mem_unitary [Fact CurvatureGaugeCovariant] {r s : ℕ} (u : GaugeAmbientAlgebra r s) (hu : u ∈ unitary (GaugeAmbientAlgebra r s))
    (ξ : InfinitesimalGaugeAlgebra r s) : ‖InfinitesimalGaugeAlgebra.adjointAction u ξ‖ = ‖ξ‖ := by
  have hfl : Frame.flat.IsSmoothOn univ :=
    ⟨isOpen_univ, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩
  have h := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat univ 0 (fun _ => u) hfl contDiffOn_const
    ⟨contDiffOn_const, fun _ _ => hu⟩
  exact h.2.2.2.2.2.1 0 trivial ξ

theorem norm_adjointAction_sum_le [Fact CurvatureGaugeCovariant] {r s : ℕ} (u : GaugeAmbientAlgebra r s) (hu : u ∈ unitary (GaugeAmbientAlgebra r s))
    (L : ℝ × RealFourSpace →L[ℝ] RealFourSpace) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (C0 δ : ℝ) (hL : ‖L‖ ≤ C0)
    (hF : ∀ m n, ‖F m n‖ ≤ δ) (i : Fin 4) :
    ‖InfinitesimalGaugeAlgebra.adjointAction u (∑ m, ∑ n, (L (1, 0) m * L (0, EuclideanSpace.single i 1) n) • F m n)‖ ≤
      16 * (C0 ^ 2 * δ) := by
  rw [norm_adjointAction_of_mem_unitary u hu]
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hF 0 0)
  have hC0 : 0 ≤ C0 := (norm_nonneg _).trans hL
  have hv : ∀ v : ℝ × RealFourSpace, ‖v‖ ≤ 1 → ∀ m, |L v m| ≤ C0 := fun v hv m => by
    calc |L v m| = ‖(L v) m‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖L v‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
      _ ≤ C0 * 1 := mul_le_mul hL hv (norm_nonneg _) hC0
      _ = C0 := mul_one _
  have h1 : ‖((1 : ℝ), (0 : RealFourSpace))‖ ≤ 1 := by simp
  have h2 : ‖((0 : ℝ), (EuclideanSpace.single i (1 : ℝ) : RealFourSpace))‖ ≤ 1 := by simp
  calc _ ≤ ∑ m, ‖∑ n, (L (1, 0) m * L (0, EuclideanSpace.single i 1) n) • F m n‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _m : Fin 4, ∑ _n : Fin 4, C0 ^ 2 * δ := by
        gcongr with m
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have ha := hv _ h1 m
        have hb := hv _ h2 n
        have hc := hF m n
        calc _ ≤ (C0 * C0) * δ := by gcongr
          _ = _ := by ring
    _ = 16 * (C0 ^ 2 * δ) := by simp; ring

theorem norm_cotangentTensor_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (v : CotangentTensor W) (M : ℝ)
    (hM : ∀ i, ‖v i‖ ≤ M) : ‖v‖ ≤ 2 * M := by
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  calc ‖v‖ = √(∑ i, ‖v i‖ ^ 2) := PiLp.norm_eq_of_L2 v
    _ ≤ √(∑ _i : Fin 4, M ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hM i) 2)
    _ = 2 * M := by
        rw [show (∑ _i : Fin 4, M ^ 2) = (2 * M) ^ 2 by simp; ring]
        exact Real.sqrt_sq (by positivity)

end HalfAnnulusContraction

open HalfAnnulusContraction in
theorem halfAnnulusGaugeExists [Fact ContractionGaugeExists] [Fact CurvatureGaugeCovariant] : HalfAnnulusGaugeExists := by
  intro r s
  obtain ⟨C1, hC1⟩ := exists_norm_fderiv_contraction_le 1 (Or.inl rfl)
  obtain ⟨C2, hC2⟩ := exists_norm_fderiv_contraction_le (-1) (Or.inr rfl)
  set C0 := max (max C1 C2) 1 with hC0def
  have hC0 : 1 ≤ C0 := le_max_right _ _
  refine ⟨32 * C0 ^ 2, by positivity, ?_⟩
  intro A δ σ hσ hA hF
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedHalfAnnulus σ, ‖fderiv ℝ (contraction σ) (t, x)‖ ≤ C0 := by
    rcases hσ with rfl | rfl
    · exact fun t ht x hx => (hC1 t ht x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact fun t ht x hx => (hC2 t ht x hx).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨g, hg, heq⟩ := (Fact.out : ContractionGaugeExists) r s (halfAnnulus σ) (annulus 0 (1 / 2) 2) (basePoint σ) (contraction σ) A
    (isOpen_halfAnnulus σ) (isOpen_annulus_zero _ _) hA ((contDiffOn_contraction σ).mono (prod_halfAnnulus_subset_smoothLocus σ hσ)) (mapsTo_contraction_annulus σ hσ)
    (fun x hx => ⟨contraction_zero σ hσ x, contraction_one σ x (ne_zero_of_mem_halfAnnulus hx)⟩)
  have hin : ∀ y ∈ halfAnnulus σ, ((1 : ℝ), y) ∈ Ioo (-1 : ℝ) 2 ×ˢ halfAnnulus σ := fun y hy =>
    ⟨⟨by norm_num, by norm_num⟩, hy⟩
  refine ⟨fun y => g (1, y), ⟨?_, fun y hy => hg.mem_unitary _ (hin y hy)⟩, ?_⟩
  · exact hg.contDiffOn.comp (contDiffOn_const.prodMk contDiffOn_id) hin
  · intro x hx
    refine (norm_cotangentTensor_le _ (16 * (C0 ^ 2 * δ)) fun i => ?_).trans (le_of_eq (by ring))
    rw [heq x hx i]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 16 * (C0 ^ 2 * δ)) fun t ht => ?_).trans (le_of_eq (by simp))
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hu : g (t, x) ∈ unitary (GaugeAmbientAlgebra r s) :=
      hg.mem_unitary (t, x) ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hx⟩
    have hL : ‖fderiv ℝ (contraction σ) (t, x)‖ ≤ C0 := hb t ⟨ht.1.le, ht.2⟩ x (mem_closedHalfAnnulus_of_mem_halfAnnulus hx)
    have hmem : contraction σ (t, x) ∈ annulus 0 (1 / 2) 2 := mapsTo_contraction_annulus σ hσ ⟨mem_univ t, hx⟩
    have hFF : ∀ m n, ‖fieldStrength Frame.flat A (contraction σ (t, x)) m n‖ ≤ δ := fun m n => hF _ hmem m n
    exact norm_adjointAction_sum_le (g (t, x)) hu (fderiv ℝ (contraction σ) (t, x)) (fieldStrength Frame.flat A (contraction σ (t, x)))
      C0 δ hL hFF i

instance instFactHalfAnnulusGaugeExists [Fact ContractionGaugeExists] [Fact CurvatureGaugeCovariant] :
    Fact HalfAnnulusGaugeExists := ⟨halfAnnulusGaugeExists⟩

end MonopoleEquations
