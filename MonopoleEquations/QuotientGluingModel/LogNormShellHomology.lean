import MonopoleEquations.QuotientGluingModel.LogNormCoordinates

open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient MonopoleEquations.BubbleGluing

noncomputable section
namespace MonopoleEquations
namespace ModelCellDecomposition

def logNormShellPolarHomeomorph (r : ℝ) (hr : r ≠ 0) : ↥(logNormShell r) ≃ₜ ((↥(Ioo (35 : ℝ) 40) × Circle) × Circle) × Circle where
  toFun κ := (((⟨scaledLogSupNorm r κ.1, κ.2.2.2.1, κ.2.2.2.2⟩, circleOfNeZero (scaledLogCoords r κ.1) (scaledLogCoords_ne_zero κ.2)),
    circleOfNeZero κ.1.1 κ.2.1), circleOfNeZero κ.1.2 κ.2.2.1)
  invFun y := ⟨pointOfLogCoords r (rescaleToSupNorm y.1.1.1.1 y.1.1.2) y.1.2 y.2, pointOfLogCoords_fst_ne_zero _ _ (Circle.norm_coe _) _,
    pointOfLogCoords_snd_ne_zero _ _ _ (Circle.norm_coe _), by
      rw [scaledLogSupNorm_pointOfLogCoords hr _ (Circle.norm_coe _) (Circle.norm_coe _),
        norm_rescaleToSupNorm (by linarith [y.1.1.1.2.1]) (Circle.coe_ne_zero _)]
      exact y.1.1.1.2⟩
  left_inv κ := by
    apply Subtype.ext
    simp only [coe_circleOfNeZero]
    rw [rescaleToSupNorm_scaledLogCoords κ.2]
    exact Prod.ext (ofReal_exp_logNorm_mul_unitVector hr κ.2.1) (ofReal_exp_logNorm_mul_unitVector hr κ.2.2.1)
  right_inv y := by
    obtain ⟨⟨⟨⟨s, hs⟩, u⟩, a⟩, b⟩ := y
    have hs0 : 0 < s := by linarith [hs.1]
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
    · apply Subtype.ext
      exact (scaledLogSupNorm_pointOfLogCoords hr _ (Circle.norm_coe _) (Circle.norm_coe _)).trans
        (norm_rescaleToSupNorm hs0 (Circle.coe_ne_zero _))
    · apply Circle.coe_injective
      simp only [coe_circleOfNeZero]
      rw [scaledLogCoords_pointOfLogCoords hr _ (Circle.norm_coe _) (Circle.norm_coe _),
        unitVector_ofReal_mul (div_pos hs0 (supNormReIm_pos (Circle.coe_ne_zero _))) (Circle.norm_coe _)]
    · apply Circle.coe_injective
      simp only [coe_circleOfNeZero, pointOfLogCoords]
      exact unitVector_ofReal_mul (Real.exp_pos _) (Circle.norm_coe _)
    · apply Circle.coe_injective
      simp only [coe_circleOfNeZero, pointOfLogCoords]
      exact unitVector_ofReal_mul (Real.exp_pos _) (Circle.norm_coe _)
  continuous_toFun := by
    have c1 : Continuous (fun κ : ↥(logNormShell r) => κ.1.1) := continuous_fst.comp continuous_subtype_val
    have c2 : Continuous (fun κ : ↥(logNormShell r) => κ.1.2) := continuous_snd.comp continuous_subtype_val
    have l1 : Continuous (fun κ : ↥(logNormShell r) => logNorm κ.1.1 / r) :=
      (c1.norm.log (fun κ => (norm_pos_iff.2 κ.2.1).ne')).div_const r
    have l2 : Continuous (fun κ : ↥(logNormShell r) => logNorm κ.1.2 / r) :=
      (c2.norm.log (fun κ => (norm_pos_iff.2 κ.2.2.1).ne')).div_const r
    have ck : Continuous (fun κ : ↥(logNormShell r) => scaledLogSupNorm r κ.1) := (l1.prodMk l2).norm
    have cw : Continuous (fun κ : ↥(logNormShell r) => scaledLogCoords r κ.1) :=
      Complex.equivRealProdCLM.symm.continuous.comp (l1.prodMk l2)
    have cun : ∀ f : ↥(logNormShell r) → ℂ, Continuous f → (∀ κ, f κ ≠ 0) → Continuous (fun κ => unitVector (f κ)) :=
      fun f hf h0 => hf.div (Complex.continuous_ofReal.comp hf.norm)
        (fun κ => by exact_mod_cast (norm_pos_iff.2 (h0 κ)).ne')
    exact (((ck.subtype_mk _).prodMk ((cun _ cw (fun κ => scaledLogCoords_ne_zero κ.2)).subtype_mk _)).prodMk
      ((cun _ c1 (fun κ => κ.2.1)).subtype_mk _)).prodMk ((cun _ c2 (fun κ => κ.2.2.1)).subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    have cs : Continuous (fun y : ((↥(Ioo (35 : ℝ) 40) × Circle) × Circle) × Circle =>
      (y.1.1.1 : ℝ)) := continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
    have cu : Continuous (fun y : ((↥(Ioo (35 : ℝ) 40) × Circle) × Circle) × Circle =>
      (y.1.1.2 : ℂ)) := continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
    have ca : Continuous (fun y : ((↥(Ioo (35 : ℝ) 40) × Circle) × Circle) × Circle =>
      (y.1.2 : ℂ)) := continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have cb : Continuous (fun y : ((↥(Ioo (35 : ℝ) 40) × Circle) × Circle) × Circle =>
      (y.2 : ℂ)) := continuous_subtype_val.comp continuous_snd
    have cN : Continuous supNormReIm := (Complex.continuous_re.prodMk Complex.continuous_im).norm
    have cm : Continuous (fun y : ((↥(Ioo (35 : ℝ) 40) × Circle) × Circle) × Circle =>
        rescaleToSupNorm y.1.1.1.1 y.1.1.2) :=
      (cs.div (cN.comp cu) (fun y => (supNormReIm_pos (Circle.coe_ne_zero _)).ne')).smul
        ((Complex.continuous_re.comp cu).prodMk (Complex.continuous_im.comp cu))
    exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_fst.comp cm)))).mul ca).prodMk
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_snd.comp cm)))).mul cb)

theorem hasFiniteHomology_logNormShell (hB : AlternatingRankSumBasicProperties) (hC : AlternatingRankSumProdCircleZero) {r : ℝ} (hr : r ≠ 0) : HasFiniteHomology ↥(logNormShell r) := by
  have : ContractibleSpace ↥(Ioo (35 : ℝ) 40) :=
    (convex_Ioo (35 : ℝ) 40).contractibleSpace ⟨37, by norm_num, by norm_num⟩
  have h0 : HasFiniteHomology ↥(Ioo (35 : ℝ) 40) := hasFiniteHomology_of_hasAlternatingRankSum (hB.2.2.2.2.1 _)
  have h1 := hasFiniteHomology_of_hasAlternatingRankSum (hC _ (Or.inl h0)).1
  have h2 := hasFiniteHomology_of_hasAlternatingRankSum (hC _ (Or.inl h1)).1
  have h3 := hasFiniteHomology_of_hasAlternatingRankSum (hC _ (Or.inl h2)).1
  exact hasFiniteHomology_of_homeomorph hB (logNormShellPolarHomeomorph r hr).symm h3

end ModelCellDecomposition
end MonopoleEquations
