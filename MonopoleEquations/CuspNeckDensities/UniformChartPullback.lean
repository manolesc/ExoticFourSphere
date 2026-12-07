import MonopoleEquations.CuspNeckDensities.ProductJetBoundsAndChartRestriction
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.UniformChartOperations
open MonopoleEquations.SurfaceDegenerationHypotheses

theorem isSmoothNear_slice {Zh : ℝ × ℂ → ℂ} {σ : ℝ} {ξ : ℂ} (h : IsSmoothNear Zh (σ, ξ)) : IsSmoothNear (fun y => Zh (σ, y)) ξ :=
  isSmoothNear_comp_of_contDiff_inner (h := fun y : ℂ => ((σ, y) : ℝ × ℂ)) h (contDiff_const.prodMk contDiff_id)

theorem latticePoint_sub (l : ℝ) (j k j' k' : ℤ) : rectangularLatticePoint l j' k' - rectangularLatticePoint l j k = rectangularLatticePoint l (j' - j) (k' - k) := by
  simp only [rectangularLatticePoint]; push_cast; ring

theorem hasUniformChart_add_latticePoint (hCA : CarriesHolomorphicallySpec) {A : ℝ} {S : Set ℂ} {be : ℂ → ℝ} {D : ℝ → HolomorphicFibreData} {C σ₀ : ℝ}
    {Wd : Set ℝ} {z₀ : ℂ} {m : ℝ} (l : ℝ) (j k : ℤ) (_hσ : σ₀ ∈ Wd)
    (h : HasUniformChart A S (rectangularLatticePoint l) be D C σ₀ Wd z₀ m)
    (hS : ∀ z ∈ S, z + rectangularLatticePoint l j k ∈ S ∧ be (z + rectangularLatticePoint l j k) = be z ∧ ∀ σ ∈ Wd, IsSmoothNear (D σ).coord z ∧
      CarriesHolomorphicallyAt (D σ) (D σ) (fun y => y + rectangularLatticePoint l j k) z) :
    HasUniformChart A S (rectangularLatticePoint l) be D C σ₀ Wd (z₀ + rectangularLatticePoint l j k) m := by
  obtain ⟨ψ, Zh, ph, Uh, bh, κ, c⟩ := h
  have hψS : ∀ ξ ∈ ball (0 : ℂ) 1, ψ ξ ∈ S := fun ξ hξ => c.mapsTo_ball hξ
  have hbe : ∀ ξ ∈ ball (0 : ℂ) 1, be (ψ ξ + rectangularLatticePoint l j k) = be (ψ ξ) := fun ξ hξ => (hS _ (hψS ξ hξ)).2.1
  have hz : be (z₀ + rectangularLatticePoint l j k) = be z₀ := by rw [← c.map_zero_eq_center]; exact hbe 0 (mem_ball_self one_pos)
  refine ⟨fun ξ => ψ ξ + rectangularLatticePoint l j k, Zh, ph, Uh, bh, κ, ⟨by simp [c.map_zero_eq_center], fun ξ hξ => (hS _ (hψS ξ hξ)).1,
    c.contDiffOn_phaseCorrection, c.coord_eq_self_at_base, c.jetBoundedOn, c.norm_le_mul_norm_fderiv_coord, ?_, c.exists_smooth_potential_pos, ?_, ⟨?_, ?_⟩, ?_⟩⟩
  · intro σ hσ' ξ hξ
    have h1 := c.carriesHolomorphicallyAt σ hσ' ξ hξ
    have hZ : IsSmoothNear (fun y => Zh (σ, y)) ξ := isSmoothNear_slice (c.jetBoundedOn.1 (σ, ξ) ⟨hσ', hξ⟩).1
    exact hCA.trans hZ ((hS _ (hψS ξ hξ)).2.2 σ hσ').1 h1 ((hS _ (hψS ξ hξ)).2.2 σ hσ').2
  · intro σ hσ' ξ hξ
    obtain ⟨h, h1, h2⟩ := c.exists_analyticAt_harmonic σ hσ' ξ hξ
    refine ⟨h, h1, ?_⟩
    filter_upwards [h2, isOpen_ball.mem_nhds hξ] with y hy hy'
    rw [hbe y hy']; exact hy
  · refine jetBoundedOn_congr isOpen_ball (fun x hx => ?_) c.jetBoundedOn_log_cuspDepth.1
    simp only [hbe x hx, hz]
  · intro x hx
    have hev : (fun ξ => Real.log (A + be (ψ ξ))) =ᶠ[𝓝 x]
        (fun ξ => Real.log (A + be ((fun ξ => ψ ξ + rectangularLatticePoint l j k) ξ))) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      simp only [hbe y hy]
    rw [← hev.fderiv_eq]; exact c.jetBoundedOn_log_cuspDepth.2 x hx
  · intro ξ
    obtain ⟨T, h1, h2⟩ := c.exists_finset_card_le_multiplicity ξ
    refine ⟨T, h1, fun ξ' hξ' hex => h2 ξ' hξ' ?_⟩
    obtain ⟨j', k', he⟩ := hex
    refine ⟨j' - j, k' - k, ?_⟩
    rw [← latticePoint_sub]
    have : ψ ξ' + rectangularLatticePoint l j k = ξ + rectangularLatticePoint l j' k' := he
    linear_combination this

theorem hasUniformChart_pullback (hCA : CarriesHolomorphicallySpec) {A : ℝ} {S : Set ℂ} {be : ℂ → ℝ} {D : ℝ → HolomorphicFibreData} {C σ₀ : ℝ}
    {Wd : Set ℝ} {m : ℝ} {N N' : ℂ → ℂ} {lat lat' : ℤ → ℤ → ℂ} {z₀ : ℂ} (hσ : σ₀ ∈ Wd)
    (hN : ContDiff ℝ ∞ N) (hN' : ContDiff ℝ ∞ N') (h1 : ∀ z, N' (N z) = z) (h2 : ∀ x, N (N' x) = x)
    (hl : ∀ z j k, N (z + lat' j k) = N z + lat j k) (h : HasUniformChart A S lat be D C σ₀ Wd (N z₀) m) :
    HasUniformChart A (N ⁻¹' S) lat' (be ∘ N) (fun σ => SurfaceDegenerationHypotheses.pullback N (D σ)) C σ₀ Wd z₀ m := by
  obtain ⟨ψ, Zh, ph, Uh, bh, κ, c⟩ := h
  have hNN : N ∘ (N' ∘ ψ) = ψ := by funext x; simp [h2]
  have hbe : (fun ξ => Real.log (A + (be ∘ N) ((N' ∘ ψ) ξ))) = fun ξ => Real.log (A + be (ψ ξ)) := by
    funext x; simp [h2]
  refine ⟨N' ∘ ψ, Zh, ph, Uh, bh, κ, ⟨by simp [c.map_zero_eq_center, h1], fun ξ hξ => ?_, c.contDiffOn_phaseCorrection, c.coord_eq_self_at_base, c.jetBoundedOn, c.norm_le_mul_norm_fderiv_coord, ?_,
    c.exists_smooth_potential_pos, ?_, ?_, ?_⟩⟩
  · show N (N' (ψ ξ)) ∈ S
    rw [h2]; exact c.mapsTo_ball hξ
  · intro σ hσ' ξ hξ
    have hψ : IsSmoothNear ψ ξ := by
      obtain ⟨G, h, -, -, -, hs, -⟩ := c.carriesHolomorphicallyAt σ₀ hσ ξ hξ; exact hs
    have hs : IsSmoothNear (N' ∘ ψ) ξ := isSmoothNear_comp_of_contDiff_outer hψ hN'
    rw [hCA.pullback_right_iff hs (isSmoothNear_of_contDiff hN _), hNN]
    exact c.carriesHolomorphicallyAt σ hσ' ξ hξ
  · intro σ hσ' ξ hξ
    obtain ⟨h, h1', h2'⟩ := c.exists_analyticAt_harmonic σ hσ' ξ hξ
    exact ⟨h, h1', h2'.mono fun y hy => by simpa [h2] using hy⟩
  · refine ⟨?_, ?_⟩
    · have e : (fun ξ => Real.log (A + (be ∘ N) ((N' ∘ ψ) ξ)) - Real.log (A + (be ∘ N) z₀)) =
          fun ξ => Real.log (A + be (ψ ξ)) - Real.log (A + be (N z₀)) := by
        funext x; simp [h2]
      rw [e]; exact c.jetBoundedOn_log_cuspDepth.1
    · rw [hbe]; exact c.jetBoundedOn_log_cuspDepth.2
  · intro ξ
    obtain ⟨T, hT, hT2⟩ := c.exists_finset_card_le_multiplicity (N ξ)
    refine ⟨T, hT, fun ξ' hξ' hex => hT2 ξ' hξ' ?_⟩
    obtain ⟨j, k, he⟩ := hex
    refine ⟨j, k, ?_⟩
    rw [← hl, ← he]; simp [h2]

theorem exists_hasUniformChart_comp_reparam (C K : ℝ) (hC : 0 < C) : ∃ C', C ≤ C' ∧ ∀ {A : ℝ} {S : Set ℂ} {lat : ℤ → ℤ → ℂ}
    {be : ℂ → ℝ} {D : ℝ → HolomorphicFibreData} {σ₀ σ₁ : ℝ} {Wd Wd' : Set ℝ} {z₀ : ℂ} {m : ℝ} (θ : ℝ → ℝ),
    ContDiff ℝ ∞ θ → (∀ j, 1 ≤ j → j ≤ 15 → ∀ σ, ‖iteratedFDeriv ℝ j θ σ‖ ≤ K) → θ σ₁ = σ₀ →
    MapsTo θ Wd' Wd → HasUniformChart A S lat be D C σ₀ Wd z₀ m → HasUniformChart A S lat be (D ∘ θ) C' σ₁ Wd' z₀ m := by
  have hf : (1 : ℝ) ≤ (Nat.factorial 15 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 15)
  have hp : (1 : ℝ) ≤ (|K| + 1) ^ 15 := one_le_pow₀ (by linarith [abs_nonneg K])
  have hC_le : C ≤ (Nat.factorial 15 : ℝ) * C * (|K| + 1) ^ 15 := by
    have : C ≤ (Nat.factorial 15 : ℝ) * C := le_mul_of_one_le_left hC.le hf
    calc C ≤ (Nat.factorial 15 : ℝ) * C := this
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hp
  refine ⟨(Nat.factorial 15 : ℝ) * C * (|K| + 1) ^ 15, hC_le, ?_⟩
  intro A S lat be D σ₀ σ₁ Wd Wd' z₀ m θ hθ hK h1 hmap h
  obtain ⟨ψ, Zh, ph, Uh, bh, κ, c⟩ := h
  have hmap2 : MapsTo (fun p : ℝ × ℂ => ((θ p.1, p.2) : ℝ × ℂ)) (Wd' ×ˢ ball 0 1) (Wd ×ˢ ball 0 1) :=
    fun p hp => ⟨hmap hp.1, hp.2⟩
  have hsm : ContDiff ℝ ∞ (fun p : ℝ × ℂ => ((θ p.1, p.2) : ℝ × ℂ)) := (hθ.comp contDiff_fst).prodMk contDiff_snd
  have hD : ∀ x ∈ Wd' ×ˢ ball (0 : ℂ) 1, ∀ i, 1 ≤ i → i ≤ 15 →
      ‖iteratedFDeriv ℝ i (fun p : ℝ × ℂ => ((θ p.1, p.2) : ℝ × ℂ)) x‖ ≤ (|K| + 1) ^ i :=
    fun x _ i hi1 hi2 => norm_iteratedFDeriv_reparam_le θ hθ K hK x i hi1 hi2
  have hD1 : (1 : ℝ) ≤ |K| + 1 := by linarith [abs_nonneg K]
  refine ⟨ψ, fun p => Zh (θ p.1, p.2), fun p => ph (θ p.1, p.2), fun p => Uh (θ p.1, p.2),
    fun p => bh (θ p.1, p.2), κ, ⟨c.map_zero_eq_center, c.mapsTo_ball, c.contDiffOn_phaseCorrection, ?_,
    ⟨jetBoundedOn_comp c.jetBoundedOn.1 hsm hmap2 hD hD1 hC.le, jetBoundedOn_comp c.jetBoundedOn.2.1 hsm hmap2 hD hD1 hC.le,
      jetBoundedOn_comp c.jetBoundedOn.2.2.1 hsm hmap2 hD hD1 hC.le, jetBoundedOn_comp c.jetBoundedOn.2.2.2 hsm hmap2 hD hD1 hC.le⟩,
    ?_, ?_, ?_, ?_, ⟨jetBoundedOn_mono c.jetBoundedOn_log_cuspDepth.1 hC_le subset_rfl, c.jetBoundedOn_log_cuspDepth.2⟩, c.exists_finset_card_le_multiplicity⟩⟩
  · intro ξ hξ; show Zh (θ σ₁, ξ) = ξ; rw [h1]; exact c.coord_eq_self_at_base ξ hξ
  · intro σ hσ ξ hξ v
    exact (c.norm_le_mul_norm_fderiv_coord (θ σ) (hmap hσ) ξ hξ v).trans (mul_le_mul_of_nonneg_right hC_le (norm_nonneg _))
  · intro σ hσ ξ hξ; exact c.carriesHolomorphicallyAt (θ σ) (hmap hσ) ξ hξ
  · intro σ hσ ξ hξ
    obtain ⟨Ut, a, b, d⟩ := c.exists_smooth_potential_pos (θ σ) (hmap hσ) ξ hξ
    exact ⟨Ut, a, b, (inv_anti₀ hC hC_le).trans d⟩
  · intro σ hσ ξ hξ; exact c.exists_analyticAt_harmonic (θ σ) (hmap hσ) ξ hξ

end MonopoleEquations.UniformChartOperations
