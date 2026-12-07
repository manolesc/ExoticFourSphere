import MonopoleEquations.ControlledCharts.FoldTubeChart
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldChartGluing
open MonopoleEquations MonopoleEquations.BubbleGluing

def conjFoldLargeSnd (g : GluingData) (P : ComplexTwoSpace) : ComplexTwoSpace := (-g.expNegDepth ^ 2 * conj P.2 / conj P.1, -(conj P.2)⁻¹)
def conjFoldSmallSnd (g : GluingData) (P : ComplexTwoSpace) : ComplexTwoSpace := (g.expNegDepth ^ 2 / (conj P.1 * conj P.2), -(conj P.2)⁻¹)
def foldLargeSnd (g : GluingData) (P : ComplexTwoSpace) : ComplexTwoSpace := (-g.expNegDepth ^ 2 * P.2 / P.1, -(P.2)⁻¹)
def foldSmallSnd (g : GluingData) (P : ComplexTwoSpace) : ComplexTwoSpace := (g.expNegDepth ^ 2 / (P.1 * P.2), -(P.2)⁻¹)

lemma conjFoldLargeSnd_eq_comp (g : GluingData) : conjFoldLargeSnd g = conjComplexPair ∘ foldLargeSnd g := by
  funext P; simp [conjFoldLargeSnd, foldLargeSnd, conjComplexPair, map_div₀]

lemma conjFoldSmallSnd_eq_comp (g : GluingData) : conjFoldSmallSnd g = conjComplexPair ∘ foldSmallSnd g := by
  funext P; simp [conjFoldSmallSnd, foldSmallSnd, conjComplexPair, map_div₀]

lemma conjFoldSmallSnd_conjFoldLargeSnd (g : GluingData) (hq : g.expNegDepth ≠ 0) (P : ComplexTwoSpace) (h1 : P.1 ≠ 0) (h2 : P.2 ≠ 0) : conjFoldSmallSnd g (conjFoldLargeSnd g P) = P := by
  have hq' : (g.expNegDepth : ℂ) ≠ 0 := by exact_mod_cast hq
  have c1 : conj P.1 ≠ 0 := by simpa using h1
  have c2 : conj P.2 ≠ 0 := by simpa using h2
  simp only [conjFoldLargeSnd, conjFoldSmallSnd, map_div₀, map_mul, map_neg, map_pow, Complex.conj_ofReal, map_inv₀, Complex.conj_conj]
  ext <;> simp only
  · field_simp
  · field_simp

lemma analyticAt_foldLargeSnd (g : GluingData) {P : ComplexTwoSpace} (h1 : P.1 ≠ 0) (h2 : P.2 ≠ 0) : AnalyticAt ℂ (foldLargeSnd g) P := by
  have a1 : AnalyticAt ℂ (fun z : ComplexTwoSpace => -(g.expNegDepth : ℂ) ^ 2 * z.2 / z.1) P :=
    (analyticAt_const.mul analyticAt_snd).div analyticAt_fst h1
  have a2 : AnalyticAt ℂ (fun z : ComplexTwoSpace => -(z.2)⁻¹) P := (analyticAt_snd.inv h2).neg
  exact a1.prod a2

lemma analyticAt_foldSmallSnd (g : GluingData) {P : ComplexTwoSpace} (h1 : P.1 ≠ 0) (h2 : P.2 ≠ 0) : AnalyticAt ℂ (foldSmallSnd g) P := by
  have a1 : AnalyticAt ℂ (fun z : ComplexTwoSpace => (g.expNegDepth : ℂ) ^ 2 / (z.1 * z.2)) P :=
    analyticAt_const.div (analyticAt_fst.mul analyticAt_snd) (mul_ne_zero h1 h2)
  have a2 : AnalyticAt ℂ (fun z : ComplexTwoSpace => -(z.2)⁻¹) P := (analyticAt_snd.inv h2).neg
  exact a1.prod a2

lemma fderiv_apply_eq_of_hasDerivAt_line {Φ : ComplexTwoSpace → ComplexTwoSpace} {P v : ComplexTwoSpace} (hd : DifferentiableAt ℂ Φ P) {c : ComplexTwoSpace}
    (h : HasDerivAt (fun s : ℂ => Φ (P + s • v)) c 0) : fderiv ℂ Φ P v = c := by
  have hl : HasDerivAt (fun s : ℂ => P + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add P
  have := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  exact this.unique h

lemma complexDerivDet_foldLargeSnd (g : GluingData) {P : ComplexTwoSpace} (h1 : P.1 ≠ 0) (h2 : P.2 ≠ 0) :
    complexDerivDet (foldLargeSnd g) P = g.expNegDepth ^ 2 / (P.1 ^ 2 * P.2) := by
  have hd := (analyticAt_foldLargeSnd g h1 h2).differentiableAt
  have e10 : fderiv ℂ (foldLargeSnd g) P (1, 0) = ((g.expNegDepth : ℂ) ^ 2 * P.2 / P.1 ^ 2, 0) := by
    apply fderiv_apply_eq_of_hasDerivAt_line hd
    have k1 := ((hasDerivAt_id (0 : ℂ)).const_add P.1).inv (by simpa using h1)
    have k2 := (k1.const_mul (-(g.expNegDepth : ℂ) ^ 2 * P.2)).prodMk (hasDerivAt_const (0 : ℂ) (-(P.2)⁻¹))
    convert k2 using 1
    · funext s; simp [foldLargeSnd, div_eq_mul_inv]
    · ext <;> simp <;> field_simp
  have e01 : fderiv ℂ (foldLargeSnd g) P (0, 1) = (-(g.expNegDepth : ℂ) ^ 2 / P.1, (P.2 ^ 2)⁻¹) := by
    apply fderiv_apply_eq_of_hasDerivAt_line hd
    have k1 := (((hasDerivAt_id (0 : ℂ)).const_add P.2).const_mul (-(g.expNegDepth : ℂ) ^ 2)).div_const P.1
    have k2 := (((hasDerivAt_id (0 : ℂ)).const_add P.2).inv (by simpa using h2)).neg
    convert k1.prodMk k2 using 1
    · funext s; simp [foldLargeSnd]
    · ext <;> simp <;> field_simp
  unfold complexDerivDet
  rw [e10, e01]
  simp only
  field_simp
  ring

lemma complexDerivDet_foldSmallSnd (g : GluingData) {P : ComplexTwoSpace} (h1 : P.1 ≠ 0) (h2 : P.2 ≠ 0) :
    complexDerivDet (foldSmallSnd g) P = -g.expNegDepth ^ 2 / (P.1 ^ 2 * P.2 ^ 3) := by
  have hd := (analyticAt_foldSmallSnd g h1 h2).differentiableAt
  have e10 : fderiv ℂ (foldSmallSnd g) P (1, 0) = (-(g.expNegDepth : ℂ) ^ 2 / (P.1 ^ 2 * P.2), 0) := by
    apply fderiv_apply_eq_of_hasDerivAt_line hd
    have k1 := (((hasDerivAt_id (0 : ℂ)).const_add P.1).mul_const P.2).inv (by simpa using mul_ne_zero h1 h2)
    have k2 := (k1.const_mul ((g.expNegDepth : ℂ) ^ 2)).prodMk (hasDerivAt_const (0 : ℂ) (-(P.2)⁻¹))
    convert k2 using 1
    · funext s; simp [foldSmallSnd, div_eq_mul_inv]
    · ext <;> simp <;> field_simp
  have e01 : fderiv ℂ (foldSmallSnd g) P (0, 1) = (-(g.expNegDepth : ℂ) ^ 2 / (P.1 * P.2 ^ 2), (P.2 ^ 2)⁻¹) := by
    apply fderiv_apply_eq_of_hasDerivAt_line hd
    have k1 := (((hasDerivAt_id (0 : ℂ)).const_add P.2).const_mul P.1).inv (by simpa using mul_ne_zero h1 h2)
    have k1' := k1.const_mul ((g.expNegDepth : ℂ) ^ 2)
    have k2 := (((hasDerivAt_id (0 : ℂ)).const_add P.2).inv (by simpa using h2)).neg
    convert k1'.prodMk k2 using 1
    · funext s; simp [foldSmallSnd, div_eq_mul_inv]
    · ext <;> simp <;> field_simp
  unfold complexDerivDet
  rw [e10, e01]
  simp only
  field_simp
  ring

lemma logAbsDetFDeriv_conj_comp_eq_two_mul_logNorm [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] {W Ψ : ComplexTwoSpace → ComplexTwoSpace} (hW : W = conjComplexPair ∘ Ψ) {P : ComplexTwoSpace}
    (ha : AnalyticAt ℂ Ψ P) : logAbsDetFDeriv W P = 2 * logNorm (complexDerivDet Ψ P) := by
  have h1 := (Fact.out : LogAbsDetFDerivPullbackProperties).det_fderiv_real_eq_det_fderiv W (complexPairToRealFourSpace P)
  rw [realFourSpaceToComplexPair_complexPairToRealFourSpace] at h1
  have h2 := ((Fact.out : HolomorphicMapCalculus).smooth_antilinear_conjComp_of_analyticAt (Φ := Ψ) (x := complexPairToRealFourSpace P) (by rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace])).2.2
  rw [realFourSpaceToComplexPair_complexPairToRealFourSpace, ← hW] at h2
  unfold logAbsDetFDeriv logNorm
  rw [← h1, h2, abs_of_nonneg (by positivity), Real.log_pow]
  push_cast; ring

end MonopoleEquations.FoldChartGluing
