import MonopoleEquations.CuspNeckDensities.SmoothNearJetBounds
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.UniformChartOperations
open MonopoleEquations.SurfaceDegenerationHypotheses

theorem norm_inl_le_one : ‖ContinuousLinearMap.inl ℝ ℝ ℂ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp

theorem norm_fst_le_one : ‖ContinuousLinearMap.fst ℝ ℝ ℂ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using norm_fst_le x

theorem norm_inr_comp_snd_le_one : ‖(ContinuousLinearMap.inr ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using norm_snd_le x

theorem norm_iteratedFDeriv_prodMk_zero_le (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (p : ℝ × ℂ) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun p : ℝ × ℂ => ((θ p.1, 0) : ℝ × ℂ)) p‖ ≤ ‖iteratedFDeriv ℝ i θ p.1‖ := by
  have e1 : (fun p : ℝ × ℂ => ((θ p.1, 0) : ℝ × ℂ)) =
      (ContinuousLinearMap.inl ℝ ℝ ℂ) ∘ (θ ∘ (ContinuousLinearMap.fst ℝ ℝ ℂ)) := by funext p; rfl
  rw [e1]
  have hc : ContDiff ℝ ∞ (θ ∘ (ContinuousLinearMap.fst ℝ ℝ ℂ)) :=
    hθ.comp (ContinuousLinearMap.fst ℝ ℝ ℂ).contDiff
  refine ((ContinuousLinearMap.inl ℝ ℝ ℂ).norm_iteratedFDeriv_comp_left hc.contDiffAt (natCast_le_top i)).trans ?_
  rw [(ContinuousLinearMap.fst ℝ ℝ ℂ).iteratedFDeriv_comp_right hθ p (natCast_le_top i)]
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ i θ p.1)
    (fun _ : Fin i => ContinuousLinearMap.fst ℝ ℝ ℂ)
  have h2 : ∏ _ : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ ℂ‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => norm_fst_le_one
  have h3 := norm_nonneg (iteratedFDeriv ℝ i θ p.1)
  simp only [ContinuousLinearMap.coe_fst'] at h1 ⊢
  calc ‖ContinuousLinearMap.inl ℝ ℝ ℂ‖ * _ ≤ 1 * (‖iteratedFDeriv ℝ i θ p.1‖ * 1) := by
        gcongr
        · exact norm_inl_le_one
        · exact h1.trans (mul_le_mul_of_nonneg_left h2 h3)
    _ = _ := by ring

theorem norm_iteratedFDeriv_reparam_le (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (K : ℝ)
    (hK : ∀ j, 1 ≤ j → j ≤ 15 → ∀ σ, ‖iteratedFDeriv ℝ j θ σ‖ ≤ K) (p : ℝ × ℂ) (i : ℕ) (h1 : 1 ≤ i)
    (h2 : i ≤ 15) : ‖iteratedFDeriv ℝ i (fun p : ℝ × ℂ => ((θ p.1, p.2) : ℝ × ℂ)) p‖ ≤ (|K| + 1) ^ i := by
  set L := (ContinuousLinearMap.inr ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have e : (fun p : ℝ × ℂ => ((θ p.1, p.2) : ℝ × ℂ)) = fun p => ((θ p.1, 0) : ℝ × ℂ) + L p := by
    funext p; ext <;> simp [L]
  have hc1 : ContDiff ℝ ∞ (fun p : ℝ × ℂ => ((θ p.1, 0) : ℝ × ℂ)) :=
    (hθ.comp contDiff_fst).prodMk contDiff_const
  rw [e, fun_iteratedFDeriv_add_apply (hc1.contDiffAt.of_le (natCast_le_top i)) (L.contDiff.contDiffAt.of_le (natCast_le_top i))]
  have a1 := (norm_iteratedFDeriv_prodMk_zero_le θ hθ p i).trans (hK i h1 h2 p.1)
  have a2 := (norm_iteratedFDeriv_continuousLinearMap_le L p h1).trans norm_inr_comp_snd_le_one
  have a3 : |K| + 1 ≤ (|K| + 1) ^ i := le_self_pow₀ (by linarith [abs_nonneg K]) (by omega)
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ K + 1 := add_le_add a1 a2
    _ ≤ _ := by linarith [le_abs_self K]

theorem hasUniformChart_mono {A : ℝ} {S S' : Set ℂ} {lat : ℤ → ℤ → ℂ} {be : ℂ → ℝ} {D D' : ℝ → HolomorphicFibreData} {C C' σ₀ : ℝ}
    {Wd Wd' : Set ℝ} {z₀ : ℂ} {m m' : ℝ} (h : HasUniformChart A S lat be D C σ₀ Wd z₀ m) (hC : 0 < C)
    (hC_le : C ≤ C') (hm : m ≤ m') (hW : Wd' ⊆ Wd) (hS : S ⊆ S') (hD : ∀ σ ∈ Wd', D' σ = D σ) :
    HasUniformChart A S' lat be D' C' σ₀ Wd' z₀ m' := by
  obtain ⟨ψ, Zh, ph, Uh, bh, κ, c⟩ := h
  have hWb : Wd' ×ˢ ball (0 : ℂ) 1 ⊆ Wd ×ˢ ball 0 1 := prod_mono hW subset_rfl
  refine ⟨ψ, Zh, ph, Uh, bh, κ, ⟨c.map_zero_eq_center, c.mapsTo_ball.mono_right hS, c.contDiffOn_phaseCorrection, c.coord_eq_self_at_base,
    ⟨jetBoundedOn_mono c.jetBoundedOn.1 hC_le hWb, jetBoundedOn_mono c.jetBoundedOn.2.1 hC_le hWb, jetBoundedOn_mono c.jetBoundedOn.2.2.1 hC_le hWb,
      jetBoundedOn_mono c.jetBoundedOn.2.2.2 hC_le hWb⟩, ?_, ?_, ?_, ?_, ⟨jetBoundedOn_mono c.jetBoundedOn_log_cuspDepth.1 hC_le subset_rfl, c.jetBoundedOn_log_cuspDepth.2⟩, ?_⟩⟩
  · intro σ hσ ξ hξ v
    exact (c.norm_le_mul_norm_fderiv_coord σ (hW hσ) ξ hξ v).trans (mul_le_mul_of_nonneg_right hC_le (norm_nonneg _))
  · intro σ hσ ξ hξ; rw [hD σ hσ]; exact c.carriesHolomorphicallyAt σ (hW hσ) ξ hξ
  · intro σ hσ ξ hξ
    obtain ⟨Ut, h1, h2, h3⟩ := c.exists_smooth_potential_pos σ (hW hσ) ξ hξ
    exact ⟨Ut, h1, h2, (inv_anti₀ hC hC_le).trans h3⟩
  · intro σ hσ ξ hξ; exact c.exists_analyticAt_harmonic σ (hW hσ) ξ hξ
  · intro ξ; obtain ⟨T, h1, h2⟩ := c.exists_finset_card_le_multiplicity ξ; exact ⟨T, h1.trans hm, h2⟩

theorem hasUniformChart_restrict_cuspDepth_le {A : ℝ} {S : Set ℂ} {lat : ℤ → ℤ → ℂ} {be : ℂ → ℝ} {D : ℝ → HolomorphicFibreData} {C σ₀ : ℝ}
    {Wd : Set ℝ} {z₀ : ℂ} {m : ℝ} (hA : 0 < A) (hbe : ∀ z, 0 ≤ be z)
    (h : HasUniformChart A S lat be D C σ₀ Wd z₀ m) :
    HasUniformChart A {z ∈ S | A + be z ≤ 51 / 50 * (A + be z₀)} lat be D C σ₀ Wd z₀ m := by
  obtain ⟨ψ, Zh, ph, Uh, bh, κ, c⟩ := h
  refine ⟨ψ, Zh, ph, Uh, bh, κ, { c with mapsTo_ball := ?_ }⟩
  intro ξ hξ
  refine ⟨c.mapsTo_ball hξ, ?_⟩
  set f : ℂ → ℝ := fun ξ => Real.log (A + be (ψ ξ)) with hf
  have hdiff : ∀ x ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ f x := by
    intro x hx
    have h1 := ((c.jetBoundedOn_log_cuspDepth.1 x hx).1.self_of_nhds).differentiableAt (by simp)
    simpa using h1.add_const (Real.log (A + be z₀))
  have hmvt := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun x hx => c.jetBoundedOn_log_cuspDepth.2 x hx) (mem_ball_self one_pos) hξ
  have hξ1 : ‖ξ - 0‖ < 1 := by simpa using hξ
  have hle : f ξ ≤ f 0 + 1 / 100 := by
    have := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans hmvt)
    nlinarith [norm_nonneg (ξ - 0)]
  have hpos : 0 < A + be (ψ ξ) := by linarith [hbe (ψ ξ)]
  have hpos0 : 0 < A + be z₀ := by linarith [hbe z₀]
  have hf0 : f 0 = Real.log (A + be z₀) := by simp [hf, c.map_zero_eq_center]
  rw [hf0] at hle
  have h2 : A + be (ψ ξ) ≤ Real.exp (Real.log (A + be z₀) + 1 / 100) :=
    (Real.log_le_iff_le_exp hpos).1 hle
  rw [Real.exp_add, Real.exp_log hpos0] at h2
  have h3 : Real.exp (1 / 100) ≤ 51 / 50 := by
    have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 100) (by norm_num) (by norm_num)
    linarith [show (1 : ℝ) / (1 - 1 / 100) ≤ 51 / 50 by norm_num]
  nlinarith

end MonopoleEquations.UniformChartOperations
