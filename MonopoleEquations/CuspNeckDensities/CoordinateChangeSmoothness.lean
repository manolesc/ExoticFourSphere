import MonopoleEquations.CuspNeckDensities.DensityWithFreeParamsSmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.PotentialSmoothness
noncomputable section
namespace MonopoleEquations.PeriodicInitialDensity

lemma contDiff_exp_two_mul_ofReal : ContDiff ℝ ∞ (fun l : ℝ => ((Real.exp (2 * l) : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

lemma contDiff_cexp_real : ContDiff ℝ ∞ (fun V : ℂ => exp V) := Complex.contDiff_exp (𝕜 := ℝ)

lemma contDiffAt_localCoordAtOne_exp {V : ℂ} (he : exp V + 1 ≠ 0) : ContDiffAt ℝ ∞ (fun V : ℂ => localCoordAtOne (exp V)) V :=
  (contDiffAt_localCoordAtOne he).comp V contDiff_cexp_real.contDiffAt

lemma contDiffAt_twistCoordinate {η : ℂ} (h : 2 * η + 1 ≠ 0) : ContDiffAt ℝ ∞ twistCoordinate η := by
  have : ContDiffAt ℂ ∞ (fun η : ℂ => (2 * η - 1) / (2 * η + 1)) η :=
    ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).div
      ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const) h
  exact this.restrict_scalars ℝ

def scaledLocalCoord (p : ℝ × ℂ) : ℂ := ((Real.exp (2 * p.1) : ℝ) : ℂ) * localCoordAtOne (exp p.2)

lemma contDiffAt_scaledLocalCoord {p : ℝ × ℂ} (he : exp p.2 + 1 ≠ 0) : ContDiffAt ℝ ∞ scaledLocalCoord p :=
  (contDiff_exp_two_mul_ofReal.contDiffAt.comp p contDiffAt_fst).mul ((contDiffAt_localCoordAtOne_exp he).comp p contDiffAt_snd)

lemma contDiffAt_twistCoordOfLog {p : ℝ × ℂ} (he : exp p.2 + 1 ≠ 0) (h1 : 2 * scaledLocalCoord p + 1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => twistCoordOfLog p.1 p.2) p :=
  ContDiffAt.comp (g := twistCoordinate) (f := scaledLocalCoord) p (contDiffAt_twistCoordinate h1) (contDiffAt_scaledLocalCoord he)

def derivCoordChange (p : ℝ × ℂ) : ℂ := 4 * ((2 * scaledLocalCoord p + 1) ^ 2)⁻¹ * (((Real.exp (2 * p.1) : ℝ) : ℂ) *
  (4 * ((exp p.2 + 1) ^ 2)⁻¹ * exp p.2))

lemma contDiffAt_derivCoordChange {p : ℝ × ℂ} (he : exp p.2 + 1 ≠ 0) (h1 : 2 * scaledLocalCoord p + 1 ≠ 0) : ContDiffAt ℝ ∞ derivCoordChange p := by
  unfold derivCoordChange
  refine (contDiffAt_const.mul ((((contDiffAt_const.mul (contDiffAt_scaledLocalCoord he)).add contDiffAt_const).pow 2).inv
    (pow_ne_zero _ h1))).mul ((contDiff_exp_two_mul_ofReal.contDiffAt.comp p contDiffAt_fst).mul ?_)
  have he' : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => exp p.2) p := contDiff_cexp_real.contDiffAt.comp p contDiffAt_snd
  exact (contDiffAt_const.mul (((he'.add contDiffAt_const).pow 2).inv (pow_ne_zero _ he))).mul he'

lemma derivCoordChange_ne_zero {p : ℝ × ℂ} (he : exp p.2 + 1 ≠ 0) (h1 : 2 * scaledLocalCoord p + 1 ≠ 0) : derivCoordChange p ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero _ h1))) (mul_ne_zero
    (by exact_mod_cast (Real.exp_pos _).ne') (mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero _ he)))
      (Complex.exp_ne_zero _)))

lemma deriv_twistCoordOfLog_eventuallyEq {p : ℝ × ℂ} (he : exp p.2 + 1 ≠ 0) (h1 : 2 * scaledLocalCoord p + 1 ≠ 0) :
    ∀ᶠ q in 𝓝 p, deriv (twistCoordOfLog q.1) q.2 = derivCoordChange q := by
  have c1 : ContinuousAt (fun q : ℝ × ℂ => exp q.2 + 1) p := by fun_prop
  have c2 : ContinuousAt (fun q : ℝ × ℂ => 2 * scaledLocalCoord q + 1) p :=
    (((contDiffAt_const.mul (contDiffAt_scaledLocalCoord he)).add contDiffAt_const)).continuousAt
  filter_upwards [c1.eventually_ne he, c2.eventually_ne h1] with q hq1 hq2
  rw [(hasDerivAt_twistCoordOfLog q.1 hq1 hq2).deriv]; simp only [derivCoordChange, scaledLocalCoord, div_eq_mul_inv]

lemma contDiffAt_scaleOfModulus (c : ConstantChoice) {l : ℝ} (h : 2 * l + 2 * c.lengthOffset ≠ 0) : ContDiffAt ℝ ∞ (scaleOfModulus c) l := by
  show ContDiffAt ℝ ∞ (fun l => (2 * l + 2 * c.lengthOffset)⁻¹) l
  exact ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).inv h

def latticeRelativeCoord (j k : ℤ) (q : ℝ × ℝ × ℂ) : ℂ := q.2.2 - rectangularLatticePoint q.1 j k

lemma contDiff_latticeRelativeCoord (j k : ℤ) : ContDiff ℝ ∞ (latticeRelativeCoord j k) := by
  unfold latticeRelativeCoord rectangularLatticePoint
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℂ => ((q.1 : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  exact (contDiff_snd.comp contDiff_snd).sub ((contDiff_const.mul h1).add contDiff_const)

lemma continuous_latticeRelativeCoord (j k : ℤ) : Continuous (latticeRelativeCoord j k) := (contDiff_latticeRelativeCoord j k).continuous

def potentialViaExpCoord (c : ConstantChoice) (j k : ℤ) (q : ℝ × ℝ × ℂ) : ℝ := c.basePotential (scaleOfModulus c q.1) .horizontalDeck (exp (latticeRelativeCoord j k q)) + 2 * (latticeRelativeCoord j k q).re
def potentialViaConjCoord (c : ConstantChoice) (j k : ℤ) (q : ℝ × ℝ × ℂ) : ℝ :=
  densityWithFreeParams c (q.2.1, scaleOfModulus c q.1, conj (twistCoordOfLog q.1 (latticeRelativeCoord j k q))) + 2 * logNorm (deriv (twistCoordOfLog q.1) (latticeRelativeCoord j k q))

lemma contDiffAt_potentialViaExpCoord {c : ConstantChoice} (hc : AdmissibleConstants c) (hP : ProfileFunctionProperties) (j k : ℤ) {q : ℝ × ℝ × ℂ} (hl : 0 < q.1)
    (h1 : exp (latticeRelativeCoord j k q) ≠ 1)
    (hj : ∀ j', |scaleOfModulus c q.1 * c.lengthOffset| < 1 ∧ |scaleOfModulus c q.1 * (c.lengthOffset + c.neighbourDepth .horizontalDeck j' (exp (latticeRelativeCoord j k q)))| < 1) :
    ContDiffAt ℝ ∞ (potentialViaExpCoord c j k) q := by
  have hB := contDiffAt_basePotential_uncurry hc hP (D := .horizontalDeck) rfl (Complex.exp_ne_zero _) h1 hj
  have hm : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => (scaleOfModulus c q.1, exp (latticeRelativeCoord j k q))) q :=
    ((contDiffAt_scaleOfModulus c (by linarith [hc.one_le_lengthOffset])).comp q contDiffAt_fst).prodMk (contDiff_cexp_real.contDiffAt.comp q (contDiff_latticeRelativeCoord j k).contDiffAt)
  have hre : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => (latticeRelativeCoord j k q).re) q :=
    (Complex.reCLM.contDiff.comp (contDiff_latticeRelativeCoord j k)).contDiffAt
  unfold potentialViaExpCoord
  exact (ContDiffAt.comp (g := fun z : ℝ × ℂ => c.basePotential z.1 .horizontalDeck z.2) (f := fun q : ℝ × ℝ × ℂ => (scaleOfModulus c q.1, exp (latticeRelativeCoord j k q))) q hB hm).add (contDiffAt_const.mul hre)

lemma contDiffAt_potentialViaConjCoord {c : ConstantChoice} (hc : AdmissibleConstants c) (hP : ProfileFunctionProperties) (j k : ℤ) {q : ℝ × ℝ × ℂ} (hl : 0 < q.1)
    (he : exp (latticeRelativeCoord j k q) + 1 ≠ 0) (h1 : 2 * scaledLocalCoord (q.1, latticeRelativeCoord j k q) + 1 ≠ 0) (h2 : 2 * scaledLocalCoord (q.1, latticeRelativeCoord j k q) - 1 ≠ 0)
    (ht : |q.2.1 * c.lengthOffset| < 1)
    (ht0 : |q.2.1 * (c.lengthOffset + c.neighbourDepth .horizontalNeg 0 (conj (twistCoordOfLog q.1 (latticeRelativeCoord j k q))))| < 1)
    (ht1 : |q.2.1 * (c.lengthOffset + c.neighbourDepth .horizontalNeg 1 (conj (twistCoordOfLog q.1 (latticeRelativeCoord j k q))))| < 1)
    (ht' : |scaleOfModulus c q.1 * c.lengthOffset| < 1) (ht2 : |scaleOfModulus c q.1 * (c.lengthOffset + c.neighbourDepth .horizontalNeg 2 (conj (twistCoordOfLog q.1 (latticeRelativeCoord j k q))))| < 1) :
    ContDiffAt ℝ ∞ (potentialViaConjCoord c j k) q := by
  have hv : twistCoordOfLog q.1 (latticeRelativeCoord j k q) = twistCoordinate (scaledLocalCoord (q.1, latticeRelativeCoord j k q)) := rfl
  have hw0 : conj (twistCoordOfLog q.1 (latticeRelativeCoord j k q)) ≠ 0 := by
    rw [hv]; exact (map_ne_zero _).2 (twistCoordinate_ne_zero h1 h2)
  have hw1 : conj (twistCoordOfLog q.1 (latticeRelativeCoord j k q)) ≠ 1 := by
    rw [hv]; intro h; apply twistCoordinate_ne_one h1; have := congrArg conj h; simpa using this
  have hB := contDiffAt_densityWithFreeParams hc hP hw0 hw1 ht ht0 ht1 ht' ht2
  have hp : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => (q.1, latticeRelativeCoord j k q)) q :=
    contDiffAt_fst.prodMk (contDiff_latticeRelativeCoord j k).contDiffAt
  have hvq : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => twistCoordOfLog q.1 (latticeRelativeCoord j k q)) q :=
    ContDiffAt.comp (g := fun p : ℝ × ℂ => twistCoordOfLog p.1 p.2) (f := fun q : ℝ × ℝ × ℂ => (q.1, latticeRelativeCoord j k q)) q (contDiffAt_twistCoordOfLog (p := (q.1, latticeRelativeCoord j k q)) he h1) hp
  have hwq : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => conj (twistCoordOfLog q.1 (latticeRelativeCoord j k q))) q :=
    (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt).comp q hvq
  have hm : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => (q.2.1, scaleOfModulus c q.1, conj (twistCoordOfLog q.1 (latticeRelativeCoord j k q)))) q :=
    (contDiffAt_fst.comp q contDiffAt_snd).prodMk (((contDiffAt_scaleOfModulus c (by linarith [hc.one_le_lengthOffset])).comp q contDiffAt_fst).prodMk hwq)
  have hD : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => logNorm (derivCoordChange (q.1, latticeRelativeCoord j k q))) q :=
    ContDiffAt.comp (g := logNorm) (f := fun q : ℝ × ℝ × ℂ => derivCoordChange (q.1, latticeRelativeCoord j k q)) q (contDiffAt_logNorm (derivCoordChange_ne_zero (p := (q.1, latticeRelativeCoord j k q)) he h1))
      (ContDiffAt.comp (g := derivCoordChange) (f := fun q : ℝ × ℝ × ℂ => (q.1, latticeRelativeCoord j k q)) q (contDiffAt_derivCoordChange (p := (q.1, latticeRelativeCoord j k q)) he h1) hp)
  have hev : ∀ᶠ q' in 𝓝 q, deriv (twistCoordOfLog q'.1) (latticeRelativeCoord j k q') = derivCoordChange (q'.1, latticeRelativeCoord j k q') :=
    hp.continuousAt.eventually (deriv_twistCoordOfLog_eventuallyEq (p := (q.1, latticeRelativeCoord j k q)) he h1)
  have hD' : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => logNorm (deriv (twistCoordOfLog q.1) (latticeRelativeCoord j k q))) q :=
    hD.congr_of_eventuallyEq (by filter_upwards [hev] with q' h'; rw [h'])
  unfold potentialViaConjCoord
  exact (ContDiffAt.comp (g := densityWithFreeParams c) (f := fun q : ℝ × ℝ × ℂ => (q.2.1, scaleOfModulus c q.1, conj (twistCoordOfLog q.1 (latticeRelativeCoord j k q)))) q hB hm).add (contDiffAt_const.mul hD')

end MonopoleEquations.PeriodicInitialDensity
