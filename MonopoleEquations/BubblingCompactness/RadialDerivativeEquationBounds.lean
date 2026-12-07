import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace HomogeneityEquationBounds

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem norm_le_of_radialDeriv_eq {U : Set RealFourSpace} {q : RealFourSpace} {u G : RealFourSpace → W} {c C : ℝ} (hc : 1 ≤ c) (hU : IsOpen U)
    (hs : StarConvex ℝ q U) (hu : ContDiffOn ℝ ∞ u U)
    (he : ∀ x ∈ U, fderiv ℝ u x (x - q) + c • u x = G x)
    (hG : ∀ y ∈ U, ‖G y‖ ≤ C) : ∀ x ∈ U, ‖u x‖ ≤ C := by
  intro x hx
  have hq : q ∈ U := hs.mem ⟨x, hx⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans (hG x hx)
  have hc0 : c ≠ 0 := by linarith
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, q + t • (x - q) ∈ U := fun t ht =>
    hs.add_smul_sub_mem hx ht.1 ht.2
  have hdiff : ∀ y ∈ U, DifferentiableAt ℝ u y := fun y hy =>
    ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
  have hγd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => q + t • (x - q)) (x - q) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (x - q)).const_add q
  set f : ℝ → W := fun t => t ^ c • u (q + t • (x - q)) with hf
  set f' : ℝ → W := fun t => t ^ (c - 1) • G (q + t • (x - q)) with hf'
  have hder : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hmem := hγ t ⟨ht.1.le, ht.2⟩
    have h1 : HasDerivAt (fun t : ℝ => t ^ c) (c * t ^ (c - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0)
    have h2 : HasDerivAt (fun t : ℝ => u (q + t • (x - q)))
        (fderiv ℝ u (q + t • (x - q)) (x - q)) t :=
      (hdiff _ hmem).hasFDerivAt.comp_hasDerivAt t (hγd t)
    have h3 := h1.smul h2
    have h4 := he _ hmem
    have h5 : q + t • (x - q) - q = t • (x - q) := by abel
    rw [h5, map_smul] at h4
    have h6 : t ^ (c - 1) * t = t ^ c := by
      rw [Real.rpow_sub_one ht0]
      field_simp
    have h7 : f' t = t ^ c • fderiv ℝ u (q + t • (x - q)) (x - q) +
        (c * t ^ (c - 1)) • u (q + t • (x - q)) := by
      change t ^ (c - 1) • G (q + t • (x - q)) = _
      rw [← h4, smul_add, smul_smul, smul_smul, h6, mul_comm (t ^ (c - 1)) c]
    rw [h7]
    exact h3
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖f' t‖ ≤ C := by
    intro t ht
    have h1 : t ^ (c - 1) ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by linarith)
    have h0 : 0 ≤ t ^ (c - 1) := Real.rpow_nonneg ht.1.le _
    rw [hf', norm_smul, Real.norm_of_nonneg h0]
    calc t ^ (c - 1) * ‖G (q + t • (x - q))‖ ≤ 1 * C :=
          mul_le_mul h1 (hG _ (hγ t ⟨ht.1.le, ht.2⟩)) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  have hmv : ∀ ε ∈ Ioo (0 : ℝ) 1, ‖f 1 - f ε‖ ≤ C := by
    intro ε hε
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := f') (a := ε) (b := 1)
      (C := C) (fun t ht => (hder t ⟨hε.1.trans_le ht.1, ht.2⟩).hasDerivWithinAt)
      (fun t ht => hbound t ⟨hε.1.trans_le ht.1, ht.2.le⟩) 1 ⟨hε.2.le, le_rfl⟩
    refine this.trans ?_
    nlinarith [hε.1, hε.2]
  have hcont : ContinuousAt f 0 := by
    have h1 : ContinuousAt (fun t : ℝ => t ^ c) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
    have h2 : ContinuousAt (fun t : ℝ => u (q + t • (x - q))) 0 := by
      have h3 : ContinuousAt u (q + (0 : ℝ) • (x - q)) := by
        simpa using (hdiff q hq).continuousAt
      exact ContinuousAt.comp (f := fun t : ℝ => q + t • (x - q)) h3 (hγd 0).continuousAt
    exact h1.smul h2
  have hf0 : f 0 = 0 := by simp [hf, Real.zero_rpow hc0]
  have hf1 : f 1 = u x := by simp [hf]
  have hlim : Tendsto (fun ε => ‖f 1 - f ε‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖f 1 - f 0‖) :=
    ((tendsto_const_nhds.sub hcont.tendsto).norm).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖f 1 - f ε‖ ≤ C := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε using hmv ε hε
  have := le_of_tendsto hlim hev
  simpa [hf0, hf1] using this

theorem fderiv_radialDeriv_eq_succ {U : Set RealFourSpace} {q : RealFourSpace} {u G : RealFourSpace → W} {c : ℝ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U)
    (he : ∀ x ∈ U, fderiv ℝ u x (x - q) + c • u x = G x) :
    ∀ x ∈ U, fderiv ℝ (fderiv ℝ u) x (x - q) + (c + 1) • fderiv ℝ u x = fderiv ℝ G x := by
  intro x hx
  have hua : ContDiffAt ℝ ∞ u x := hu.contDiffAt (hU.mem_nhds hx)
  have hv : ContDiffAt ℝ ∞ (fderiv ℝ u) x := hua.fderiv_right (m := ∞) (by simp)
  have hvd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    (hv.differentiableAt (by simp)).hasFDerivAt
  have hud : HasFDerivAt u (fderiv ℝ u x) x := (hua.differentiableAt (by simp)).hasFDerivAt
  have hsub : HasFDerivAt (fun y : RealFourSpace => y - q) (ContinuousLinearMap.id ℝ RealFourSpace) x :=
    (hasFDerivAt_id x).sub_const q
  have h1 := (hvd.clm_apply hsub).add (hud.const_smul c)
  have hGe : G =ᶠ[𝓝 x] fun y => fderiv ℝ u y (y - q) + c • u y := by
    filter_upwards [hU.mem_nhds hx] with y hy using (he y hy).symm
  have h2 : fderiv ℝ G x = _ := (hGe.fderiv_eq).trans h1.fderiv
  rw [h2]
  ext h
  have hsym : IsSymmSndFDerivAt ℝ u x := hua.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have := hsym (x - q) h
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]
  rw [this, add_smul, one_smul]
  abel

theorem norm_iteratedFDeriv_le_of_radialDeriv_eq (j : ℕ) : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (U : Set RealFourSpace) (q : RealFourSpace)
    (u G : RealFourSpace → W) (c C : ℝ), 1 ≤ c → IsOpen U → StarConvex ℝ q U → ContDiffOn ℝ ∞ u U →
    ContDiffOn ℝ ∞ G U → (∀ x ∈ U, fderiv ℝ u x (x - q) + c • u x = G x) →
    (∀ y ∈ U, ‖iteratedFDeriv ℝ j G y‖ ≤ C) → ∀ y ∈ U, ‖iteratedFDeriv ℝ j u y‖ ≤ C := by
  induction j with
  | zero =>
    intro W _ _ U q u G c C hc hU hs hu _ he hb y hy
    rw [norm_iteratedFDeriv_zero]
    exact norm_le_of_radialDeriv_eq hc hU hs hu he (fun z hz => by simpa using hb z hz) y hy
  | succ j ih =>
    intro W _ _ U q u G c C hc hU hs hu hGs he hb y hy
    rw [← norm_iteratedFDeriv_fderiv]
    refine ih (RealFourSpace →L[ℝ] W) U q (fderiv ℝ u) (fderiv ℝ G) (c + 1) C (by linarith) hU hs
      (hu.fderiv_of_isOpen hU (by simp)) (hGs.fderiv_of_isOpen hU (by simp))
      (fderiv_radialDeriv_eq_succ hU hu he) (fun z hz => ?_) y hy
    rw [norm_iteratedFDeriv_fderiv]
    exact hb z hz

end HomogeneityEquationBounds

theorem radialDerivEquationBound_holds : RadialDerivEquationBound := by
  intro ι W _ _ _ l U q u G k c hc h hG
  obtain ⟨C, hC⟩ := hG
  refine ⟨C, ?_⟩
  filter_upwards [h, hC] with n hn hn'
  obtain ⟨hs, hu, he⟩ := hn
  obtain ⟨ho, hGs, hb⟩ := hn'
  exact ⟨ho, hu, fun j hj y hy =>
    HomogeneityEquationBounds.norm_iteratedFDeriv_le_of_radialDeriv_eq j W (U n) (q n) (u n) (G n) c C hc ho hs hu hGs he (hb j hj) y hy⟩

instance instFactRadialDerivEquationBound : Fact RadialDerivEquationBound := ⟨radialDerivEquationBound_holds⟩

end MonopoleEquations
