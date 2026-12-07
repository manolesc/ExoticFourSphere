import MonopoleEquations.QuotientGluingModel.HorizontalShear

open scoped Manifold ContDiff Topology
open Set Metric Complex Filter FourManifoldQuotient

noncomputable section
namespace MonopoleEquations
namespace HorizontalTubeChart
open MonopoleEquations.BubbleGluing

variable {k : Parameters} {g : ComplexTwoSpace → ℂ}

lemma contDiffAt_ofReal_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun y => (f y : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x h

lemma contDiffAt_horizontalCoefficient (hB : BasicCutoffProperties) (k : Parameters) {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (horizontalCoefficient k) w := by
  have hc : ContDiffAt ℝ ∞ (fun v : ℂ => (k.cutoffNearOne v : ℂ)) w :=
    contDiffAt_ofReal_comp (hB.contDiff_cutoffNearOne k).contDiffAt
  have hp := hB.contDiffAt_cutoffOneSub_of_ne_zero w hw
  unfold horizontalCoefficient
  exact ((contDiffAt_const.sub hc).mul hp).add (hc.mul (contDiffAt_const.sub
    (contDiffAt_const.mul contDiffAt_id)))

lemma contDiffAt_horizontalZCoord (G : HorizontalShearHypotheses k g) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k) :
    ContDiffAt ℝ ∞ (fun q : ComplexTwoSpace => horizontalZCoord k q) p := by
  have hB : ContDiffAt ℝ ∞ (fun q : ComplexTwoSpace => horizontalCoefficient k q.2) p :=
    (G.contDiffAt_horizontalCoefficient p.2 hp.2.2.1).comp p contDiffAt_snd
  unfold horizontalZCoord
  simp only [div_eq_mul_inv]
  exact ((contDiffAt_const.mul contDiffAt_snd).mul contDiffAt_fst).mul
    ((contDiffAt_const.sub (contDiffAt_fst.mul hB)).inv (two_sub_mul_horizontalCoefficient_ne_zero G hp))

lemma contDiffAt_horizontalTubeChart (G : HorizontalShearHypotheses k g) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k) : ContDiffAt ℝ ∞ (horizontalTubeChart k) p := by
  have hz := contDiffAt_horizontalZCoord G hp
  have hH : ContDiffAt ℝ ∞ (fun q : ComplexTwoSpace => horizontalShear k q.1 q.2) (horizontalZCoord k p, p.2) :=
    (G.isShearInverse _ p.2 (norm_horizontalZCoord_lt G hp)).2.2.2
  have e : horizontalTubeChart k = fun q : ComplexTwoSpace => (horizontalShear k (horizontalZCoord k q) q.2, 2 * (2 - horizontalZCoord k q)⁻¹) := by
    funext q; rw [horizontalTubeChart_eq, ← div_eq_mul_inv]
  rw [e]
  exact (hH.comp p (hz.prodMk contDiffAt_snd)).prodMk
    (contDiffAt_const.mul ((contDiffAt_const.sub hz).inv (two_sub_horizontalZCoord_ne_zero G hp)))

def IsLeftInverseRegularPoint (k : Parameters) (g : ComplexTwoSpace → ℂ) (v : ComplexTwoSpace) : Prop :=
  v.2 ≠ 0 ∧ ‖zCoordOfSnd v‖ < k.cutoffRadius ^ 2 ∧ wCoordOfShearInverse g v ≠ 0 ∧ shearDenominator k (wCoordOfShearInverse g v) (zCoordOfSnd v) ≠ 0

lemma contDiffAt_zCoordOfSnd {v : ComplexTwoSpace} (h : v.2 ≠ 0) : ContDiffAt ℝ ∞ (fun u : ComplexTwoSpace => zCoordOfSnd u) v := by
  unfold zCoordOfSnd
  simp only [div_eq_mul_inv]
  exact contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_snd.inv h))

lemma contDiffAt_horizontalTubeLeftInverse (G : HorizontalShearHypotheses k g) {v : ComplexTwoSpace} (h : IsLeftInverseRegularPoint k g v) : ContDiffAt ℝ ∞ (horizontalTubeLeftInverse k g) v := by
  obtain ⟨h1, h2, h3, h5⟩ := h
  have hz := contDiffAt_zCoordOfSnd (v := v) h1
  have hw : ContDiffAt ℝ ∞ (fun u : ComplexTwoSpace => wCoordOfShearInverse g u) v :=
    (G.isShearInverse (zCoordOfSnd v) v.1 h2).2.2.1.comp v (hz.prodMk contDiffAt_fst)
  have hB : ContDiffAt ℝ ∞ (fun u : ComplexTwoSpace => horizontalCoefficient k (wCoordOfShearInverse g u)) v := (G.contDiffAt_horizontalCoefficient _ h3).comp v hw
  have hD : ContDiffAt ℝ ∞ (fun u : ComplexTwoSpace => shearDenominator k (wCoordOfShearInverse g u) (zCoordOfSnd u)) v :=
    (contDiffAt_const.mul hw).add (hz.mul hB)
  unfold horizontalTubeLeftInverse
  simp only [div_eq_mul_inv]
  exact ((contDiffAt_const.mul hz).mul (hD.inv h5)).prodMk hw

lemma eventually_isLeftInverseRegularPoint (G : HorizontalShearHypotheses k g) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k) :
    ∀ᶠ v in 𝓝 (horizontalTubeChart k p), IsLeftInverseRegularPoint k g v := by
  set y₀ := horizontalTubeChart k p with hv0d
  have hv0 : y₀.2 ≠ 0 := by
    rw [hv0d, horizontalTubeChart_eq]; exact div_ne_zero two_ne_zero (two_sub_horizontalZCoord_ne_zero G hp)
  have hzc : ContinuousAt (fun u : ComplexTwoSpace => zCoordOfSnd u) y₀ := (contDiffAt_zCoordOfSnd hv0).continuousAt
  have hzv : zCoordOfSnd y₀ = horizontalZCoord k p := zCoordOfSnd_horizontalTubeChart G hp
  have hwv : wCoordOfShearInverse g y₀ = p.2 := wCoordOfShearInverse_horizontalTubeChart G hp
  have hgc : ContinuousAt g (zCoordOfSnd y₀, y₀.1) :=
    (G.isShearInverse (zCoordOfSnd y₀) y₀.1 (by rw [hzv]; exact norm_horizontalZCoord_lt G hp)).2.2.1.continuousAt
  have hwc : ContinuousAt (fun u : ComplexTwoSpace => wCoordOfShearInverse g u) y₀ :=
    ContinuousAt.comp (f := fun u : ComplexTwoSpace => (zCoordOfSnd u, u.1)) hgc (hzc.prodMk continuousAt_fst)
  have hBc : ContinuousAt (fun u : ComplexTwoSpace => horizontalCoefficient k (wCoordOfShearInverse g u)) y₀ :=
    ContinuousAt.comp (f := fun u : ComplexTwoSpace => wCoordOfShearInverse g u)
      (G.contDiffAt_horizontalCoefficient _ (by rw [hwv]; exact hp.2.2.1)).continuousAt hwc
  have e1 := continuousAt_snd.eventually_ne hv0
  have e2 : ∀ᶠ u in 𝓝 y₀, ‖zCoordOfSnd u‖ < k.cutoffRadius ^ 2 :=
    hzc.norm.eventually_lt continuousAt_const (by rw [hzv]; exact norm_horizontalZCoord_lt G hp)
  have e3 : ∀ᶠ u in 𝓝 y₀, wCoordOfShearInverse g u ≠ 0 := hwc.eventually_ne (by rw [hwv]; exact hp.2.2.1)
  have h5c : ContinuousAt (fun u : ComplexTwoSpace => shearDenominator k (wCoordOfShearInverse g u) (zCoordOfSnd u)) y₀ :=
    (continuousAt_const.mul hwc).add (hzc.mul hBc)
  have hD0 : shearDenominator k (wCoordOfShearInverse g y₀) (zCoordOfSnd y₀) ≠ 0 := by
    rw [hwv, hzv]; exact shearDenominator_horizontalZCoord_ne_zero G hp
  have e5 : ∀ᶠ u in 𝓝 y₀, shearDenominator k (wCoordOfShearInverse g u) (zCoordOfSnd u) ≠ 0 := h5c.eventually_ne hD0
  filter_upwards [e1, e2, e3, e5] with u a b c e
  exact ⟨a, b, c, e⟩

lemma isSmoothLocalDiffeomorphAt_horizontalTubeChart (hC : LocalDiffeomorphCriteria) (G : HorizontalShearHypotheses k g) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k) :
    IsSmoothLocalDiffeomorphAt (horizontalTubeChart k) p :=
  hC.2.1 (horizontalTubeChart k) (horizontalTubeLeftInverse k g) p
    (Filter.eventually_of_mem ((isOpen_horizontalTubeDomain k).mem_nhds hp) fun _ hv => ⟨contDiffAt_horizontalTubeChart G hv, horizontalTubeLeftInverse_horizontalTubeChart G hv⟩)
    ((eventually_isLeftInverseRegularPoint G hp).mono fun _ h => contDiffAt_horizontalTubeLeftInverse G h)

end HorizontalTubeChart
end MonopoleEquations
