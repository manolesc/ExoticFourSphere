import MonopoleEquations.ThinTubeGluing.IteratedFDerivNormBounds
open scoped ContDiff Topology
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace FrameJetLinearization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem differentiableAt_of_contDiffOn_of_isOpen {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} {U : Set A} {x : A} (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (hx : x ∈ U) :
    DifferentiableAt ℝ f x := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem contDiffOn_fderiv_of_isOpen {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} {U : Set A} (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hf).2

theorem mul_div_two_mul_add_one_le_half {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) : a * (t / (2 * (a + 1))) ≤ t / 2 := by
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem mul_div_add_one_le {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) : a * (t / (a + 1)) ≤ t := by
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

theorem exists_pos_norm_sub_le_of_continuousOn_isCompact {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] (G : W → W') (O K' : Set W) (hO : IsOpen O)
    (hK : IsCompact K') (hKO : K' ⊆ O) (hG : ContinuousOn G O) (θ' : ℝ) (hθ' : 0 < θ') :
    ∃ θ > 0, ∀ p q, q ∈ K' → ‖p - q‖ ≤ θ → ‖G p - G q‖ ≤ θ' := by
  haveI := FiniteDimensional.proper_real W
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hO hKO
  have hc : IsCompact (cthickening δ K') := hK.cthickening
  have huc := hc.uniformContinuousOn_of_continuous (hG.mono hsub)
  rw [Metric.uniformContinuousOn_iff_le] at huc
  obtain ⟨δ', hδ', h⟩ := huc θ' hθ'
  refine ⟨min δ δ', lt_min hδ hδ', fun p q hq hpq => ?_⟩
  have hq' : q ∈ cthickening δ K' := self_subset_cthickening K' hq
  have hp' : p ∈ cthickening δ K' :=
    mem_cthickening_of_dist_le p q δ K' hq (by rw [dist_eq_norm]; exact hpq.trans (min_le_left _ _))
  have := h p hp' q hq' (by rw [dist_eq_norm]; exact hpq.trans (min_le_right _ _))
  rwa [dist_eq_norm] at this

theorem exists_pos_iteratedFDerivNormLe_comp_sub {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (k : ℕ) :
    ∀ (W' : Type) [NormedAddCommGroup W'] [NormedSpace ℝ W'] (G : W → W') (O K' : Set W), IsOpen O →
    IsCompact K' → K' ⊆ O → ContDiffOn ℝ ∞ G O → ∀ B θ' : ℝ, 0 < θ' → ∃ θ > 0,
    ∀ (f f0 : E → W) (U : Set E) (x : E), IsOpen U → x ∈ U → ContDiffOn ℝ ∞ f U →
    ContDiffOn ℝ ∞ f0 U → MapsTo f U O → MapsTo f0 U O → f0 x ∈ K' → IteratedFDerivNormLe f x k B → IteratedFDerivNormLe f0 x k B →
    IteratedFDerivNormLe (fun y => f y - f0 y) x k θ → IteratedFDerivNormLe (fun y => G (f y) - G (f0 y)) x k θ' := by
  induction k with
  | zero =>
    intro W' _ _ G O K' hO hK hKO hG B θ' hθ'
    obtain ⟨θ, hθ, h⟩ := exists_pos_norm_sub_le_of_continuousOn_isCompact G O K' hO hK hKO hG.continuousOn θ' hθ'
    refine ⟨θ, hθ, fun f f0 U x hU hx hf hf0 hm hm0 hK0 _ _ hd j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    have := hd 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at this ⊢
    exact h _ _ hK0 this
  | succ k ih =>
    intro W' _ _ G O K' hO hK hKO hG B θ' hθ'
    have hDG : ContDiffOn ℝ ∞ (fderiv ℝ G) O := contDiffOn_fderiv_of_isOpen hG hO
    have hcont : ∀ i : ℕ, ContinuousOn (fun p => ‖iteratedFDeriv ℝ i (fderiv ℝ G) p‖) O := fun i =>
      ((hDG.continuousOn_iteratedFDerivWithin (m := i) (natCast_le_infty i) hO.uniqueDiffOn).congr
        (fun p hp => (iteratedFDerivWithin_of_isOpen i hO hp).symm)).norm
    obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (f := fun p =>
      ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i (fderiv ℝ G) p‖)
      (continuousOn_finset_sum _ (fun i _ => (hcont i).mono hKO))
    have hC1' : ∀ p ∈ K', IteratedFDerivNormLe (fderiv ℝ G) p k (max C1 0) := by
      intro p hp i hi
      have h1 := hC1 p hp
      rw [Real.norm_eq_abs] at h1
      have h2 : ‖iteratedFDeriv ℝ i (fderiv ℝ G) p‖ ≤
          ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i (fderiv ℝ G) p‖ :=
        Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i (fderiv ℝ G) p‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
      exact h2.trans ((le_abs_self _).trans (h1.trans (le_max_left _ _)))
    set D := |B| + 1 with hD
    have hD1 : 1 ≤ D := by rw [hD]; linarith [abs_nonneg B]
    have hBD : B ≤ D := by rw [hD]; linarith [le_abs_self B]
    set B1 := (k.factorial : ℝ) * max C1 0 * D ^ k with hB1
    have hB10 : 0 ≤ B1 := by positivity
    set β := ContinuousLinearMap.compL ℝ E W W' with hβ
    set a1 := ‖β‖ * 2 ^ k * D with ha1
    have ha1p : 0 ≤ a1 := by positivity
    set a2 := ‖β‖ * 2 ^ k * B1 with ha2
    have ha2p : 0 ≤ a2 := by positivity
    set ε := θ' / (2 * (a1 + 1)) with hε
    have hεp : 0 < ε := by positivity
    obtain ⟨θ1, hθ1, h1⟩ := ih (W →L[ℝ] W') (fderiv ℝ G) O K' hO hK hKO hDG B ε hεp
    obtain ⟨θ0, hθ0, h0⟩ := exists_pos_norm_sub_le_of_continuousOn_isCompact G O K' hO hK hKO hG.continuousOn θ' hθ'
    set θ2 := θ' / (2 * (a2 + 1)) with hθ2
    have hθ2p : 0 < θ2 := by positivity
    refine ⟨min θ0 (min θ1 θ2), by positivity, ?_⟩
    intro f f0 U x hU hx hf hf0 hm hm0 hK0 hJf hJf0 hd j hj
    have hθa : min θ0 (min θ1 θ2) ≤ θ0 := min_le_left _ _
    have hθb : min θ0 (min θ1 θ2) ≤ θ1 := (min_le_right _ _).trans (min_le_left _ _)
    have hθc : min θ0 (min θ1 θ2) ≤ θ2 := (min_le_right _ _).trans (min_le_right _ _)
    rcases j with _ | m
    · have := hd 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero] at this ⊢
      exact h0 _ _ hK0 (this.trans hθa)
    have hm' : m ≤ k := by omega
    rw [← norm_iteratedFDeriv_fderiv]
    have hDf : ContDiffOn ℝ ∞ (fderiv ℝ f) U := contDiffOn_fderiv_of_isOpen hf hU
    have hDf0 : ContDiffOn ℝ ∞ (fderiv ℝ f0) U := contDiffOn_fderiv_of_isOpen hf0 hU
    have hGf : ContDiffOn ℝ ∞ (fun y => fderiv ℝ G (f y)) U := hDG.comp hf hm
    have hGf0 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ G (f0 y)) U := hDG.comp hf0 hm0
    have heq : fderiv ℝ (fun y => G (f y) - G (f0 y)) =ᶠ[𝓝 x] fun y =>
        β (fderiv ℝ G (f y) - fderiv ℝ G (f0 y)) (fderiv ℝ f y) +
          β (fderiv ℝ G (f0 y)) (fderiv ℝ f y - fderiv ℝ f0 y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have a := differentiableAt_of_contDiffOn_of_isOpen hf hU hy
      have b := differentiableAt_of_contDiffOn_of_isOpen hf0 hU hy
      have c := differentiableAt_of_contDiffOn_of_isOpen hG hO (hm hy)
      have d := differentiableAt_of_contDiffOn_of_isOpen hG hO (hm0 hy)
      rw [fderiv_fun_sub (f := fun y => G (f y)) (g := fun y => G (f0 y)) (c.comp y a) (d.comp y b),
        fderiv_comp' y c a, fderiv_comp' y d b]
      simp only [hβ, ContinuousLinearMap.compL_apply, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.comp_sub]
      abel
    have hdd : fderiv ℝ (fun y => f y - f0 y) =ᶠ[𝓝 x] fun y => fderiv ℝ f y - fderiv ℝ f0 y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact fderiv_fun_sub (differentiableAt_of_contDiffOn_of_isOpen hf hU hy) (differentiableAt_of_contDiffOn_of_isOpen hf0 hU hy)
    have J1 : IteratedFDerivNormLe (fun y => fderiv ℝ G (f y) - fderiv ℝ G (f0 y)) x k ε :=
      h1 f f0 U x hU hx hf hf0 hm hm0 hK0 (hJf.mono (by omega) le_rfl) (hJf0.mono (by omega) le_rfl)
        (hd.mono (by omega) hθb)
    have J2 : IteratedFDerivNormLe (fderiv ℝ f) x k D := iteratedFDerivNormLe_fderiv (hJf.mono le_rfl hBD)
    have J3 : IteratedFDerivNormLe (fun y => fderiv ℝ G (f0 y)) x k B1 := by
      have := iteratedFDerivNormLe_comp hO hU hx hDG hf0 hm0 (hC1' _ hK0) hD1 (hJf0.mono (by omega) hBD)
      exact this
    have J4 : IteratedFDerivNormLe (fun y => fderiv ℝ f y - fderiv ℝ f0 y) x k (min θ0 (min θ1 θ2)) :=
      iteratedFDerivNormLe_congr hdd (iteratedFDerivNormLe_fderiv hd)
    have F1 := iteratedFDerivNormLe_bilinear β hU hx (hGf.sub hGf0) hDf J1 J2
    have F2 := iteratedFDerivNormLe_bilinear β hU hx hGf0 (hDf.sub hDf0) J3 J4
    have c1 : ContDiffOn ℝ ∞ (fun y => β (fderiv ℝ G (f y) - fderiv ℝ G (f0 y)) (fderiv ℝ f y)) U :=
      (β.contDiff.comp_contDiffOn (hGf.sub hGf0)).clm_apply hDf
    have c2 : ContDiffOn ℝ ∞ (fun y => β (fderiv ℝ G (f0 y)) (fderiv ℝ f y - fderiv ℝ f0 y)) U :=
      (β.contDiff.comp_contDiffOn hGf0).clm_apply (hDf.sub hDf0)
    have F := iteratedFDerivNormLe_add (c1.contDiffAt (hU.mem_nhds hx)) (c2.contDiffAt (hU.mem_nhds hx)) F1 F2
    rw [(heq.iteratedFDeriv ℝ m).eq_of_nhds]
    refine (F m hm').trans ?_
    have e1 : ‖β‖ * 2 ^ k * ε * D = a1 * ε := by rw [ha1]; ring
    have e2 : ‖β‖ * 2 ^ k * B1 * min θ0 (min θ1 θ2) ≤ a2 * θ2 := by
      rw [ha2]; exact mul_le_mul_of_nonneg_left hθc (by positivity)
    have e3 : a1 * ε ≤ θ' / 2 := mul_div_two_mul_add_one_le_half ha1p hθ'.le
    have e4 : a2 * θ2 ≤ θ' / 2 := mul_div_two_mul_add_one_le_half ha2p hθ'.le
    linarith

end FrameJetLinearization
end MonopoleEquations
