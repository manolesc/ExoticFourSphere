import MonopoleEquations.QuotientGluingModel.FoldMapBranchEquations
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FoldMapLocalBranches

variable (g : GluingData)

lemma exists_horizontalDeckFoldRel_mem_tubeStrip (hP : g.CutoffProfileProperties) {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .horizontalDeck 1) :
    ∃ p' ∈ g.tubeStrip .horizontalDeck 1, g.HorizontalDeckFoldRel p p' := by
  obtain ⟨hp1, hp2, hp21, hl1, hl2, -, -, hX⟩ := (mem_tubeStrip_horizontalDeck_iff g).mp hp
  obtain ⟨hL, hr, hr0, -⟩ := depth_heightUnit_expNegDepth_spec g hP
  have hr' : 0 < g.heightUnit := by linarith
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.log p.2 := ⟨_, rfl⟩
  have he : p.2 = exp (z.re + z.im * I) := by rw [Complex.re_add_im, hz, Complex.exp_log hp2]
  have ha := abs_lt_of_mem_tubeStrip_of_eq_exp g hP hp he
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = round (g.areaCoord z.re + g.twists.angularTwist z.im) := ⟨_, rfl⟩
  set y := -g.areaCoord z.re - g.twists.angularTwist z.im + j with hy
  obtain ⟨s', hs'⟩ : ∃ s' : ℝ, s' = (areaCoordHomeomorph g).symm y := ⟨_, rfl⟩
  have hS : g.areaCoord s' = -g.areaCoord z.re - g.twists.angularTwist z.im + j := by rw [hs', areaCoord_areaCoordHomeomorph_symm]
  have hr2 : |s'| ≤ g.depth / 2 := by
    apply abs_le_depth_div_two_of_abs_areaCoord_le g
    have := abs_sub_round (g.areaCoord z.re + g.twists.angularTwist z.im)
    rw [hS, show -g.areaCoord z.re - g.twists.angularTwist z.im + j = -(g.areaCoord z.re + g.twists.angularTwist z.im - round (g.areaCoord z.re + g.twists.angularTwist z.im))
        by rw [hj]; ring, abs_neg]
    exact this
  refine ⟨((-1) ^ j * foldPhaseFactor g z.re z.im / conj p.1, exp (s' + z.im * I)), ?_,
    z.re, s', z.im, j, he, rfl, hS, rfl⟩
  have hl : g.scaledLogNorm ((-1) ^ j * foldPhaseFactor g z.re z.im / conj p.1) = -g.scaledLogNorm p.1 := scaledLogNorm_neg_one_zpow_mul_foldPhaseFactor_div_conj g j _ _ _
  have hne1 : (-1 : ℂ) ^ j * foldPhaseFactor g z.re z.im / conj p.1 ≠ 0 := by
    rw [← norm_pos_iff, norm_neg_one_zpow_mul_foldPhaseFactor_div_conj]; exact inv_pos.mpr (norm_pos_iff.mpr hp1)
  rw [abs_le] at hr2
  have key : exp ((s' : ℂ) + z.im * I) ≠ 1 ∧
      -1 < g.scaledLogNorm (localCoordAtOne (exp ((s' : ℂ) + z.im * I))) + 1000 := by
    by_cases hn : ‖exp ((s' : ℂ) + z.im * I) - 1‖ < 1 / 4
    · obtain ⟨hab, -, -⟩ := eq_neg_and_angularTwist_eq_of_areaCoord_add_eq g hP (a := z.re) (b := s') (θ := z.im) (j := j)
        (by linarith) ha hn
      have hs'' : s' = -z.re := by linarith
      have hXc : g.scaledLogNorm (localCoordAtOne (conj p.2)⁻¹) = g.scaledLogNorm (localCoordAtOne p.2) := by
        unfold GluingData.scaledLogNorm logNorm; rw [norm_localCoordAtOne_conj_inv hp2]
      rw [hs'', exp_neg_add_mul_I_eq_inv_conj, ← he, hXc]
      refine ⟨fun h => hp21 ?_, hX⟩
      have := congrArg conj (inv_eq_one.mp h)
      simpa using this
    · push Not at hn
      refine ⟨fun h => ?_, neg_one_lt_scaledLogNorm_localCoordAtOne_add g hP hn⟩
      rw [h, sub_self, norm_zero] at hn; norm_num at hn
  have hlr : g.scaledLogNorm (exp (s' + z.im * I)) = s' / g.heightUnit := by unfold GluingData.scaledLogNorm; rw [logNorm_exp]
  have b1 : -500 ≤ s' / g.heightUnit := by
    rw [le_div_iff₀ hr']; linarith
  have b2 : s' / g.heightUnit ≤ 500 := by
    rw [div_le_iff₀ hr']; linarith
  refine (mem_tubeStrip_horizontalDeck_iff g).mpr ⟨hne1, exp_ne_zero _, key.1, by linarith, by linarith, ?_, ?_, key.2⟩
  · show -1 < g.scaledLogNorm (exp (s' + z.im * I)) + 500
    rw [hlr]; linarith
  · show -1 < 500 - g.scaledLogNorm (exp (s' + z.im * I))
    rw [hlr]; linarith

lemma horizontalDeckFoldRel_unique_mod_period (hP : g.CutoffProfileProperties) {p p' p'' : ComplexTwoSpace} (h1 : p' ∈ g.tubeStrip .horizontalDeck 1)
    (h2 : p'' ∈ g.tubeStrip .horizontalDeck 1) (f1 : g.HorizontalDeckFoldRel p p') (f2 : g.HorizontalDeckFoldRel p p'') :
    p'' = p' ∨ p'' = g.horizontalDeckPeriodMap p' ∨ p' = g.horizontalDeckPeriodMap p'' := by
  obtain ⟨s1, s1', θ1, j1, e1, e1', g1, h1'⟩ := f1
  obtain ⟨s2, s2', θ2, j2, e2, e2', g2, h2'⟩ := f2
  obtain ⟨hL, hr, hr0, hq⟩ := depth_heightUnit_expNegDepth_spec g hP
  have hs : s2 = s1 := by
    have := logNorm_exp s2 θ2; rw [← e2, e1, logNorm_exp] at this; exact this.symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (e2.symm.trans e1)
  have hθ : θ2 = θ1 + n * (2 * π) := by
    have := congrArg Complex.im hn; simp at this; linarith
  subst hs
  have hg : g.twists.angularTwist θ2 = g.twists.angularTwist θ1 + ((n : ℤ) : ℝ) := by
    rw [hθ, angularTwist_add_int_mul_two_pi]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = j2 - j1 - n := ⟨_, rfl⟩
  have hS : g.areaCoord s2' = g.areaCoord s1' + m := by rw [g1, g2, hg, hm]; push_cast; ring
  have hsm : s2' = s1' + m * g.depth := eq_add_int_mul_depth_of_areaCoord_eq_add g hS
  have a1 := abs_lt.mp (abs_lt_of_mem_tubeStrip_of_eq_exp g hP h1 e1')
  have a2 := abs_lt.mp (abs_lt_of_mem_tubeStrip_of_eq_exp g hP h2 e2')
  obtain ⟨hm2', hm1'⟩ := neg_two_lt_and_lt_two_of_abs_mul_lt (m := m) (depth_pos g) (by
    rw [show (m : ℝ) * g.depth = s2' - s1' by linarith, abs_lt]; constructor <;> linarith)
  have hp2 : p''.2 = exp (((m * g.depth : ℝ)) : ℂ) * p'.2 := by
    rw [e2', e1', ← exp_add, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n, by rw [hsm, hθ]; push_cast; ring⟩
  have hp1 : p''.1 = (-1) ^ m * p'.1 := by
    have h1e : p'.1 = (-1) ^ j1 * foldPhaseFactor g s2 θ1 / conj p.1 := h1'
    have h2e : p''.1 = (-1) ^ j2 * foldPhaseFactor g s2 θ2 / conj p.1 := h2'
    rw [h2e, h1e, foldPhaseFactor_of_angularTwist_eq_add_int g s2 θ1 θ2 n hg]
    have : j2 = j1 + m + n := by omega
    rw [this, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
    have hh := neg_one_zpow_mul_self n
    linear_combination ((-1 : ℂ) ^ j1 * (-1) ^ m * foldPhaseFactor g s2 θ1 / conj p.1) * hh
  have hq' : exp ((-g.depth : ℝ) : ℂ) = g.expNegDepth := by rw [← ofReal_exp, hq]
  rcases (show m = -1 ∨ m = 0 ∨ m = 1 by omega) with h | h | h <;> subst h
  · right; left
    refine Prod.ext ?_ ?_
    · rw [hp1]; show _ = -p'.1; simp
    · rw [hp2]; show _ = (g.expNegDepth : ℂ) * p'.2; rw [← hq']; push_cast; ring_nf
  · left
    refine Prod.ext ?_ ?_
    · rw [hp1]; simp
    · rw [hp2]; simp
  · right; right
    refine Prod.ext ?_ ?_
    · show p'.1 = -p''.1; rw [hp1]; simp
    · show p'.2 = (g.expNegDepth : ℂ) * p''.2
      rw [hp2, ← hq', ← mul_assoc, ← exp_add]; push_cast; simp

end MonopoleEquations.FoldMapLocalBranches
