import MonopoleEquations.QuotientGluingModel.TubeAtlas
import FourManifoldQuotient.TubeShearCutoffs.BasicCutoffProperties
import FourManifoldQuotient.EtaleQuotientGluing.LocalDiffeomorphCriterion

open scoped Manifold ContDiff Topology
open Set Metric Complex Filter FourManifoldQuotient

noncomputable section
namespace MonopoleEquations
namespace HorizontalTubeChart
open MonopoleEquations.BubbleGluing

def horizontalShear (k : Parameters) (z w : ℂ) : ℂ := w * (1 - k.cutoffNearOne w * z / 2)
def zCoordOfSnd (u : ComplexTwoSpace) : ℂ := 2 - 2 / u.2
def wCoordOfShearInverse (g : ComplexTwoSpace → ℂ) (u : ComplexTwoSpace) : ℂ := g (zCoordOfSnd u, u.1)
def shearDenominator (k : Parameters) (w z : ℂ) : ℂ := 4 * w + z * horizontalCoefficient k w
def horizontalTubeLeftInverse (k : Parameters) (g : ComplexTwoSpace → ℂ) (u : ComplexTwoSpace) : ComplexTwoSpace := (2 * zCoordOfSnd u / shearDenominator k (wCoordOfShearInverse g u) (zCoordOfSnd u), wCoordOfShearInverse g u)

structure HorizontalShearHypotheses (k : Parameters) (g : ComplexTwoSpace → ℂ) : Prop where
  cutoffRadius_pos : 0 < k.cutoffRadius
  cutoffRadius_lt_quarter : k.cutoffRadius < 1 / 4
  isShearInverse : k.IsShearInverse (fun z w => w * (1 - k.cutoffNearOne w * z / 2)) g
  norm_lt_on_horizontalTubeDomain : ∀ p ∈ horizontalTubeDomain k, ‖horizontalZCoord k p‖ < k.cutoffRadius ^ 2 / 2 ∧ ‖p.1 * horizontalCoefficient k p.2‖ < 1 / 2
  contDiffAt_horizontalCoefficient : ∀ w : ℂ, w ≠ 0 → ContDiffAt ℝ ∞ (horizontalCoefficient k) w

variable {k : Parameters} {g : ComplexTwoSpace → ℂ}

lemma norm_horizontalZCoord_lt (G : HorizontalShearHypotheses k g) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k) : ‖horizontalZCoord k p‖ < k.cutoffRadius ^ 2 := by
  have := (G.norm_lt_on_horizontalTubeDomain p hp).1
  have : 0 < k.cutoffRadius ^ 2 := pow_pos G.cutoffRadius_pos 2
  linarith

lemma two_sub_horizontalZCoord_ne_zero (G : HorizontalShearHypotheses k g) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k) : (2 : ℂ) - horizontalZCoord k p ≠ 0 := by
  intro h
  have e : horizontalZCoord k p = 2 := by linear_combination -h
  have h1 := norm_horizontalZCoord_lt G hp
  rw [e] at h1
  have : k.cutoffRadius ^ 2 < 1 := by nlinarith [G.cutoffRadius_pos, G.cutoffRadius_lt_quarter]
  norm_num at h1; linarith

lemma two_sub_mul_horizontalCoefficient_ne_zero (G : HorizontalShearHypotheses k g) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k) : (2 : ℂ) - p.1 * horizontalCoefficient k p.2 ≠ 0 := by
  intro h
  have e : p.1 * horizontalCoefficient k p.2 = 2 := by linear_combination -h
  have h1 := (G.norm_lt_on_horizontalTubeDomain p hp).2
  rw [e] at h1; norm_num at h1

lemma horizontalTubeChart_eq (p : ComplexTwoSpace) : horizontalTubeChart k p = (horizontalShear k (horizontalZCoord k p) p.2, 2 / (2 - horizontalZCoord k p)) := rfl

lemma zCoordOfSnd_horizontalTubeChart (G : HorizontalShearHypotheses k g) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k) : zCoordOfSnd (horizontalTubeChart k p) = horizontalZCoord k p := by
  have h2 := two_sub_horizontalZCoord_ne_zero G hp
  rw [zCoordOfSnd, horizontalTubeChart_eq]
  field_simp
  ring

lemma wCoordOfShearInverse_horizontalTubeChart (G : HorizontalShearHypotheses k g) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k) : wCoordOfShearInverse g (horizontalTubeChart k p) = p.2 := by
  rw [wCoordOfShearInverse, zCoordOfSnd_horizontalTubeChart G hp]
  exact (G.isShearInverse _ _ (norm_horizontalZCoord_lt G hp)).1

lemma shearDenominator_horizontalZCoord (G : HorizontalShearHypotheses k g) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k) :
    shearDenominator k p.2 (horizontalZCoord k p) = 2 * horizontalZCoord k p / p.1 := by
  have h2 := two_sub_mul_horizontalCoefficient_ne_zero G hp
  have h : horizontalZCoord k p * (2 - p.1 * horizontalCoefficient k p.2) = 4 * p.2 * p.1 := by
    rw [horizontalZCoord]; exact div_mul_cancel₀ _ h2
  rw [eq_div_iff hp.1, shearDenominator]
  linear_combination -h

lemma horizontalZCoord_ne_zero (G : HorizontalShearHypotheses k g) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k) : horizontalZCoord k p ≠ 0 := by
  rw [horizontalZCoord]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp.2.2.1) hp.1) (two_sub_mul_horizontalCoefficient_ne_zero G hp)

lemma shearDenominator_horizontalZCoord_ne_zero (G : HorizontalShearHypotheses k g) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k) : shearDenominator k p.2 (horizontalZCoord k p) ≠ 0 := by
  rw [shearDenominator_horizontalZCoord G hp]
  exact div_ne_zero (mul_ne_zero two_ne_zero (horizontalZCoord_ne_zero G hp)) hp.1

lemma horizontalTubeLeftInverse_horizontalTubeChart (G : HorizontalShearHypotheses k g) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k) : horizontalTubeLeftInverse k g (horizontalTubeChart k p) = p := by
  have hz := horizontalZCoord_ne_zero G hp
  have h1 := hp.1
  unfold horizontalTubeLeftInverse
  rw [wCoordOfShearInverse_horizontalTubeChart G hp, zCoordOfSnd_horizontalTubeChart G hp, shearDenominator_horizontalZCoord G hp]
  refine Prod.ext ?_ rfl
  show 2 * horizontalZCoord k p / (2 * horizontalZCoord k p / p.1) = p.1
  field_simp

lemma injOn_horizontalTubeChart (G : HorizontalShearHypotheses k g) : InjOn (horizontalTubeChart k) (horizontalTubeDomain k) := by
  intro p hp p' hp' h
  rw [← horizontalTubeLeftInverse_horizontalTubeChart G hp, ← horizontalTubeLeftInverse_horizontalTubeChart G hp', h]

lemma isOpen_horizontalTubeDomain (k : Parameters) : IsOpen (horizontalTubeDomain k) := by
  have e : horizontalTubeDomain k = ({p : ComplexTwoSpace | p.1 ≠ 0} ∩ {p | ‖p.1‖ * max 1 ‖p.2‖ < tubeRadius k}) ∩
      ({p | p.2 ≠ 0} ∩ {p | p.2 ≠ 1}) := by
    ext p; simp only [horizontalTubeDomain, mem_setOf_eq, mem_inter_iff]; tauto
  rw [e]
  exact ((isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)).inter
    ((isOpen_ne_fun continuous_snd continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const))

end HorizontalTubeChart
end MonopoleEquations
