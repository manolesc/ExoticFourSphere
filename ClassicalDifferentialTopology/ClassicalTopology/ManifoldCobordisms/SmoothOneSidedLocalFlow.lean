import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.OneSidedLocalFlow
import ClassicalDifferentialTopology.ClassicalTopology.Analysis.LocalSmoothExtension
import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.SmoothDependenceOnInitialData

open Set Function Metric Filter
open scoped Topology ContDiff NNReal

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

variable {m : ℕ} {F : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
  {x₀ : EuclideanSpace ℝ (Fin (m + 1))}

lemma _root_.ContDiff.exists_dist_le_mul_dist_closedBall
    {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))} (hG : ContDiff ℝ 1 G)
    (c : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K G (closedBall c r) := by
  have hcont : Continuous fun x => fderiv ℝ G x := hG.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨Real.toNNReal C, (convex_closedBall c r).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => hG.differentiable one_ne_zero x) fun x hx => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact (hC x hx).trans (Real.le_coe_toNNReal C)

theorem exists_oneSidedLocalFlow_contDiffOn {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU : IsOpen U)
    (hx₀U : x₀ ∈ U) (hx₀ : x₀ ∈ halfSpace (m + 1)) (hF : ContDiffOn ℝ ∞ F (U ∩ halfSpace (m + 1)))
    (hin : ∀ y ∈ U, y 0 = 0 → 0 ≤ F y 0) :
    ∃ a b ε δ : ℝ, 0 < a ∧ 0 < ε ∧ a < δ ∧ ε < δ ∧ a ≤ b ∧ closedBall x₀ b ⊆ U ∧
      ∃ Φ : EuclideanSpace ℝ (Fin (m + 1)) × ℝ → EuclideanSpace ℝ (Fin (m + 1)),
        ContDiffOn ℝ ∞ Φ (ball x₀ δ ×ˢ Ioo (-δ) δ) ∧
        (∀ x ∈ ball x₀ δ, Φ (x, 0) = x) ∧
        (∀ x ∈ ball x₀ δ, ∀ t ∈ Ioo (-δ) δ, Φ (x, t) ∈ U ∧
          (Φ (x, t) ∈ halfSpace (m + 1) → HasDerivAt (fun s => Φ (x, s)) (F (Φ (x, t))) t)) ∧
        ∀ x ∈ closedBall x₀ a ∩ halfSpace (m + 1),
          (∀ t ∈ Icc 0 ε, Φ (x, t) ∈ closedBall x₀ b ∩ halfSpace (m + 1)) ∧
          (∀ t ∈ Icc 0 ε, HasDerivWithinAt (fun s => Φ (x, s)) (F (Φ (x, t))) (Icc 0 ε) t) ∧
          ∀ c : ℝ, (∀ y ∈ closedBall x₀ b ∩ halfSpace (m + 1), c ≤ F y 0) →
            ∀ t ∈ Icc 0 ε, x 0 + c * t ≤ Φ (x, t) 0 := by
  obtain ⟨r, hr, hrU, G, hG, hGF⟩ :=
    ClassicalDifferentialTopology.ClassicalTopology.HalfSpaceExtension.exists_contDiff_extension_closedBall (⊤ : ℕ∞) hU hx₀U
      (f := F) (by simpa only [halfSpace] using hF)
  obtain ⟨K, hK⟩ := (hG.of_le (by exact_mod_cast le_top)).exists_dist_le_mul_dist_closedBall x₀ r
  obtain ⟨ε₂, hε₂, U₂, hU₂, hx₀U₂, φ, hφ, hφ0, hφd⟩ :=
    ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.exists_local_flow_contDiff hG le_top x₀
  obtain ⟨δ₀, hδ₀, hδ₀U⟩ := Metric.isOpen_iff.1 hU₂ x₀ hx₀U₂
  have h0mem : ((0 : ℝ), x₀) ∈ Ioo (-ε₂) ε₂ ×ˢ U₂ := ⟨⟨by linarith, hε₂⟩, hx₀U₂⟩
  have hcont0 : ContinuousAt φ (0, x₀) :=
    (hφ.continuousOn.continuousWithinAt h0mem).continuousAt ((isOpen_Ioo.prod hU₂).mem_nhds h0mem)
  have hpre : φ ⁻¹' ball x₀ r ∈ 𝓝 ((0 : ℝ), x₀) :=
    hcont0.preimage_mem_nhds (isOpen_ball.mem_nhds (by
      show φ (0, x₀) ∈ ball x₀ r
      rw [hφ0 x₀ hx₀U₂]; exact mem_ball_self hr))
  obtain ⟨δ₁, hδ₁, hδ₁ball⟩ := Metric.mem_nhds_iff.1 hpre
  set δ : ℝ := min (min δ₀ δ₁) ε₂ with hδdef
  have hδ : 0 < δ := by positivity
  have hδε₂ : δ ≤ ε₂ := min_le_right _ _
  have hδδ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδδ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hprod : ∀ t ∈ Ioo (-δ) δ, ∀ x ∈ ball x₀ δ,
      (t, x) ∈ Ioo (-ε₂) ε₂ ×ˢ U₂ ∧ φ (t, x) ∈ ball x₀ r := by
    intro t ht x hx
    refine ⟨⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hδ₀U (ball_subset_ball hδδ₀ hx)⟩,
      hδ₁ball ?_⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      lt_of_lt_of_le (mem_ball.1 hx) hδδ₁⟩
  let Φ : EuclideanSpace ℝ (Fin (m + 1)) × ℝ → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun p => φ (p.2, p.1)
  have hΦs : ContDiffOn ℝ ∞ Φ (ball x₀ δ ×ˢ Ioo (-δ) δ) := by
    have hsw : ContDiff ℝ ∞
        (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ =>
          ((p.2, p.1) : ℝ × EuclideanSpace ℝ (Fin (m + 1)))) :=
      contDiff_snd.prodMk contDiff_fst
    exact hφ.comp hsw.contDiffOn fun p hp => (hprod p.2 hp.2 p.1 hp.1).1
  obtain ⟨a₀, ha₀, ha₀U, -, ε₁, hε₁, Φ₀, hΦ₀c, hΦ₀⟩ := exists_oneSidedLocalFlow_of_contDiffOn
    (hU.inter isOpen_ball) ⟨hx₀U, mem_ball_self hr⟩ hx₀
    ((hF.of_le (by exact_mod_cast le_top)).mono (inter_subset_inter_left _ inter_subset_left))
    (fun y hy hy0 => hin y hy.1 hy0)
  have har : closedBall x₀ (a₀ : ℝ) ⊆ closedBall x₀ r :=
    (ha₀U.trans inter_subset_right).trans ball_subset_closedBall
  set a : ℝ := min ((a₀ : ℝ) / 2) (δ / 2) with hadef
  have ha : 0 < a := by positivity
  have haδ : a < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have haa₀ : a ≤ (a₀ : ℝ) / 2 := min_le_left _ _
  set ε : ℝ := min ε₁ (δ / 2) with hεdef
  have hε : 0 < ε := by positivity
  have hεδ : ε < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hεε₁ : ε ≤ ε₁ := min_le_left _ _
  have hIcc : ∀ t ∈ Icc 0 ε, t ∈ Ioo (-δ) δ :=
    fun t ht => ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hεδ⟩
  have huniq : ∀ x ∈ closedBall x₀ a ∩ halfSpace (m + 1),
      EqOn (fun t => Φ₀ (x, t)) (fun t => Φ (x, t)) (Icc 0 ε) := by
    intro x hx
    have hxa : x ∈ closedBall x₀ (a₀ / 2 : ℝ) ∩ halfSpace (m + 1) :=
      ⟨closedBall_subset_closedBall haa₀ hx.1, hx.2⟩
    have hxδ : x ∈ ball x₀ δ := lt_of_le_of_lt (mem_closedBall.1 hx.1) haδ
    obtain ⟨h0, hmem, hder, -⟩ := hΦ₀ x hxa
    have hsub : Ico 0 ε ⊆ Icc 0 ε₁ := fun t ht => ⟨ht.1, ht.2.le.trans hεε₁⟩
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => G) (s := fun _ => closedBall x₀ r)
      (K := K) (fun _ _ => hK) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hΦ₀c.comp (Continuous.prodMk_right x).continuousOn
        fun t ht => ⟨hxa, Icc_subset_Icc_right hεε₁ ht⟩
    · intro t ht
      have hd := hder t (hsub ht)
      rw [← hGF ⟨har (hmem t (hsub ht)).1, (hmem t (hsub ht)).2⟩] at hd
      exact hasDerivWithinAt_Ici_of_Icc hd ⟨ht.1, lt_of_lt_of_le ht.2 hεε₁⟩
    · exact fun t ht => har (hmem t (hsub ht)).1
    · exact hΦs.continuousOn.comp (Continuous.prodMk_right x).continuousOn
        fun t ht => ⟨hxδ, hIcc t ht⟩
    · intro t ht
      have hp := hprod t (hIcc t (Ico_subset_Icc_self ht)) x hxδ
      exact (hφd x hp.1.2 t hp.1.1).hasDerivWithinAt
    · intro t ht
      exact ball_subset_closedBall (hprod t (hIcc t (Ico_subset_Icc_self ht)) x hxδ).2
    · show Φ₀ (x, 0) = φ (0, x)
      rw [h0, hφ0 x (hprod 0 (hIcc 0 ⟨le_rfl, hε.le⟩) x hxδ).1.2]
  refine ⟨a, a₀, ε, δ, ha, hε, haδ, hεδ, haa₀.trans (by linarith [ha₀.le]),
    ha₀U.trans inter_subset_left, Φ, hΦs,
    fun x hx => hφ0 x (hδ₀U (ball_subset_ball hδδ₀ hx)), fun x hx t ht => ?_, fun x hx => ?_⟩
  · obtain ⟨hp, hball⟩ := hprod t ht x hx
    refine ⟨hrU (ball_subset_closedBall hball), fun hH => ?_⟩
    have hd := hφd x hp.2 t hp.1
    rw [hGF ⟨ball_subset_closedBall hball, hH⟩] at hd
    exact hd
  have hxa : x ∈ closedBall x₀ (a₀ / 2 : ℝ) ∩ halfSpace (m + 1) :=
    ⟨closedBall_subset_closedBall haa₀ hx.1, hx.2⟩
  obtain ⟨-, hmem, hder, hlow⟩ := hΦ₀ x hxa
  have hE := huniq x hx
  have hEt : ∀ t ∈ Icc 0 ε, Φ₀ (x, t) = Φ (x, t) := fun t ht => hE ht
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun c hc t ht => ?_⟩
  · rw [← hEt t ht]; exact hmem t (Icc_subset_Icc_right hεε₁ ht)
  · have hd := (hder t (Icc_subset_Icc_right hεε₁ ht)).mono (Icc_subset_Icc_right hεε₁)
    rw [hEt t ht] at hd
    exact hd.congr (fun s hs => (hEt s hs).symm) (hEt t ht).symm
  · rw [← hEt t ht]; exact hlow c hc t (Icc_subset_Icc_right hεε₁ ht)

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
