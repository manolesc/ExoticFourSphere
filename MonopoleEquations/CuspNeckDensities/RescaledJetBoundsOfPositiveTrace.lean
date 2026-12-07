import MonopoleEquations.CuspNeckDensities.SmoothNearJetBounds
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.UniformChartOperations
open MonopoleEquations.SurfaceDegenerationHypotheses

theorem exists_rescaled_jetBoundedOn_of_traceSecondDeriv_pos (hL : TraceSecondDerivRules) {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (O K : Set (E × ℂ)) (f : E × ℂ → F) (u b : E × ℂ → ℝ)
    (r₀ ε : ℝ) (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) (hf : ContDiffOn ℝ ∞ f O)
    (hu : ContDiffOn ℝ ∞ u O) (hb : ContDiffOn ℝ ∞ b O)
    (hlap : ∀ q ∈ K, 0 < traceSecondDeriv (fun y => u (q.1, y)) q.2) (hr₀ : 0 < r₀) (hε : 0 < ε) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ r₀ ∧ 1 ≤ C ∧ ∀ q ∈ K, (∀ ξ ∈ closedBall (0 : ℂ) 1, (q.1, q.2 + r * ξ) ∈ O ∧
      C⁻¹ ≤ traceSecondDeriv (fun ξ => u (q.1, q.2 + r * ξ)) ξ ∧ ‖fderiv ℝ (fun ξ : ℂ => b (q.1, q.2 + r * ξ)) ξ‖ ≤ ε) ∧
    JetBoundedOn 15 C ({q.1} ×ˢ ball 0 1) (fun p : E × ℂ => f (p.1, q.2 + r * p.2)) := by
  set g : E × ℂ → ℝ := fun q => traceSecondDeriv (fun y => u (q.1, y)) q.2 with hg
  have hsmu : ∀ p ∈ O, IsSmoothNear u p := fun p hp => isSmoothNear_of_contDiffOn_isOpen hO hu hp
  have hgc : ContinuousOn g O := fun p hp =>
    (hL.isSmoothNear_traceSecondDeriv (hsmu p hp)).self_of_nhds.continuousAt.continuousWithinAt
  set W := O ∩ g ⁻¹' Ioi 0 with hWdef
  have hW : IsOpen W := hgc.isOpen_inter_preimage hO isOpen_Ioi
  have hKW : K ⊆ W := fun q hq => ⟨hKO hq, hlap q hq⟩
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_cthickening_subset_open hW hKW
  set Kt := cthickening δ K with hKtdef
  have hKt : IsCompact Kt := hK.cthickening
  have hKtO : Kt ⊆ O := fun p hp => (hδW hp).1
  have hgpos : ∀ p ∈ Kt, 0 < g p := fun p hp => (hδW hp).2
  obtain ⟨M, hM⟩ := hKt.exists_bound_of_continuousOn (f := fun p => (g p)⁻¹)
    ((hgc.mono hKtO).inv₀ fun p hp => (hgpos p hp).ne')
  set M' := max M 1 with hM'
  have hM'pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hgl : ∀ p ∈ Kt, M'⁻¹ ≤ g p := by
    intro p hp
    have h1 : (g p)⁻¹ ≤ M' := by
      have := hM p hp
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    rw [inv_le_comm₀ hM'pos (hgpos p hp)]; exact h1
  obtain ⟨Mf, hMf0, hMf⟩ := exists_jetBoundedOn_of_isCompact hO hf hKt hKtO 15
  obtain ⟨Mjet, hMjet0, hMjet⟩ := exists_jetBoundedOn_of_isCompact hO hb hKt hKtO 1
  set r := min (min r₀ δ) (min 1 (ε / (Mjet + 1))) with hrdef
  have hMjet1 : 0 < Mjet + 1 := by linarith
  have hr : 0 < r := lt_min (lt_min hr₀ hδ) (lt_min one_pos (div_pos hε hMjet1))
  have hrr₀ : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hrδ : r ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrε : r ≤ ε / (Mjet + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hmem : ∀ q ∈ K, ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → ((q.1, q.2 + (r : ℂ) * ξ) : E × ℂ) ∈ Kt := by
    intro q hq ξ hξ
    refine Metric.mem_cthickening_of_dist_le _ q δ K hq ?_
    rw [Prod.dist_eq, dist_self, Complex.dist_eq]
    have : ‖q.2 + (r : ℂ) * ξ - q.2‖ ≤ δ := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith [norm_nonneg ξ]
    exact max_le hδ.le this
  set C := max 1 (max ((Nat.factorial 15 : ℝ) * Mf * 1 ^ 15) (M' / r ^ 2)) with hCdef
  refine ⟨r, C, hr, hrr₀, le_max_left _ _, fun q hq => ⟨fun ξ hξ => ?_, ?_⟩⟩
  · have hξ1 : ‖ξ‖ ≤ 1 := by simpa using hξ
    have hpt := hmem q hq ξ hξ1
    refine ⟨hKtO hpt, ?_, ?_⟩
    · have hsm : IsSmoothNear (fun y => u (q.1, y)) (q.2 + (r : ℂ) * ξ) :=
        isSmoothNear_comp_of_contDiff_inner (h := fun y : ℂ => ((q.1, y) : E × ℂ)) (hsmu _ (hKtO hpt)) (contDiff_const.prodMk contDiff_id)
      have han : AnalyticAt ℂ (fun y : ℂ => q.2 + (r : ℂ) * y) ξ :=
        analyticAt_const.add (analyticAt_const.mul analyticAt_id)
      have hh := (hL.traceSecondDeriv_comp_analyticAt (u := fun y => u (q.1, y)) han hsm).1
      have hd : deriv (fun y : ℂ => q.2 + (r : ℂ) * y) ξ = r := by
        simp
      rw [hd, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hh
      have hh' : traceSecondDeriv (fun ξ => u (q.1, q.2 + (r : ℂ) * ξ)) ξ = r ^ 2 * g (q.1, q.2 + (r : ℂ) * ξ) := hh
      rw [hh']
      have hg1 := hgl _ hpt
      have hC1 : M' / r ^ 2 ≤ C :=
        (le_max_right ((Nat.factorial 15 : ℝ) * Mf * 1 ^ 15) (M' / r ^ 2)).trans (le_max_right _ _)
      have hpos : 0 < M' / r ^ 2 := by positivity
      calc C⁻¹ ≤ (M' / r ^ 2)⁻¹ := inv_anti₀ hpos hC1
        _ = r ^ 2 * M'⁻¹ := by rw [inv_div, div_eq_mul_inv]
        _ ≤ r ^ 2 * g (q.1, q.2 + (r : ℂ) * ξ) := by gcongr
    · set La : ℂ →L[ℝ] E × ℂ := r • ContinuousLinearMap.inr ℝ E ℂ with hLa
      have hLan : ‖La‖ ≤ r := by
        refine ContinuousLinearMap.opNorm_le_bound _ hr.le fun x => ?_
        simp [hLa, abs_of_pos hr]
        positivity
      have he : (fun ξ : ℂ => b (q.1, q.2 + (r : ℂ) * ξ)) = b ∘ (fun y => La y + q) := by
        funext y
        simp only [Function.comp, hLa, smul_apply, ContinuousLinearMap.inr_apply]
        congr 1
        ext
        · simp
        · simp [Complex.real_smul]; ring
      have hpt' : (fun y => La y + q) ξ ∈ Kt := by
        have : (fun y => La y + q) ξ = ((q.1, q.2 + (r : ℂ) * ξ) : E × ℂ) := by
          have := congrFun he ξ
          simp only [hLa, smul_apply, ContinuousLinearMap.inr_apply]
          ext
          · simp
          · simp [Complex.real_smul]; ring
        rw [this]; exact hpt
      have hcd : ContDiff ℝ ∞ (fun y => La y + q) := La.contDiff.add contDiff_const
      have key := norm_iteratedFDeriv_comp_le_factorial_mul (g := b) (h := fun y : ℂ => La y + q) (x := ξ) (n := 1) (C := Mjet) (D := r) (hMjet _ hpt').1 hcd
        (fun i hi => (hMjet _ hpt').2 i hi) (fun i h1 h2 => by
          have : i = 1 := by omega
          subst this; simpa using (norm_iteratedFDeriv_affine_le La q ξ le_rfl).trans hLan)
      rw [he, ← norm_iteratedFDeriv_one]
      refine key.trans ?_
      simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
      calc Mjet * r ≤ (Mjet + 1) * r := by nlinarith
        _ ≤ (Mjet + 1) * (ε / (Mjet + 1)) := by gcongr
        _ = ε := by field_simp
  · set Lq : E × ℂ →L[ℝ] E × ℂ := (ContinuousLinearMap.fst ℝ E ℂ).prod (r • ContinuousLinearMap.snd ℝ E ℂ)
      with hLq
    have hLqn : ‖Lq‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      simp only [hLq, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        smul_apply, ContinuousLinearMap.coe_snd', one_mul]
      rw [Prod.norm_def, Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact max_le_max le_rfl (by nlinarith [norm_nonneg x.2])
    have he : (fun p : E × ℂ => f (p.1, q.2 + (r : ℂ) * p.2)) = f ∘ (fun p => Lq p + ((0 : E), q.2)) := by
      funext p
      simp only [Function.comp, hLq, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        smul_apply, ContinuousLinearMap.coe_snd']
      congr 1
      ext
      · simp
      · simp [Complex.real_smul]; ring
    have hcd : ContDiff ℝ ∞ (fun p => Lq p + ((0 : E), q.2)) := Lq.contDiff.add contDiff_const
    have hmap : MapsTo (fun p => Lq p + ((0 : E), q.2)) ({q.1} ×ˢ ball 0 1) Kt := by
      intro p hp
      have hp1 : p.1 = q.1 := hp.1
      have hp2 : ‖p.2‖ ≤ 1 := (mem_ball_zero_iff.1 hp.2).le
      have : (fun p => Lq p + ((0 : E), q.2)) p = ((q.1, q.2 + (r : ℂ) * p.2) : E × ℂ) := by
        have := congrFun he p
        simp only [hLq, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
          smul_apply, ContinuousLinearMap.coe_snd']
        ext
        · simp [hp1]
        · simp [Complex.real_smul]; ring
      rw [this]; exact hmem q hq _ hp2
    have hj := jetBoundedOn_comp hMf hcd hmap (D := 1) (fun x _ i h1 _ => by simpa using (norm_iteratedFDeriv_affine_le Lq _ x h1).trans hLqn)
      le_rfl hMf0
    rw [he]
    exact jetBoundedOn_mono hj ((le_max_left _ _).trans (le_max_right _ _)) subset_rfl

end MonopoleEquations.UniformChartOperations
