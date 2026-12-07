import MonopoleEquations.ControlledCharts.TubeChartCutoffs
open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HolomorphicTubeCharts
open MonopoleEquations.BubbleGluing

def cutoffNumerator (k : Parameters) (p : ComplexTwoSpace) : ℂ := (k.cutoffNearOne p.2 : ℂ) * p.1 * (1 + p.2)
def horizontalDenominator (k : Parameters) (p : ComplexTwoSpace) : ℂ := 2 - p.1 * horizontalCoefficient k p.2
def cutoffDenominator (k : Parameters) (p : ComplexTwoSpace) : ℂ := 1 - (k.cutoffNearOne p.2 : ℂ) * horizontalZCoord k p / 2

lemma contDiffAt_div {f g : ComplexTwoSpace → ℂ} {y : ComplexTwoSpace} (hf : ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g y) (h : g y ≠ 0) :
    ContDiffAt ℝ ∞ (fun p => f p / g p) y := by
  simp_rw [div_eq_mul_inv]; exact hf.mul (hg.inv h)
lemma contDiffAt_cutoffNearOne_snd (k : Parameters) (y : ComplexTwoSpace) : ContDiffAt ℝ ∞ (fun p : ComplexTwoSpace => (k.cutoffNearOne p.2 : ℂ)) y :=
  (contDiff_ofReal_cutoffNearOne k).contDiffAt.comp y contDiffAt_snd
lemma contDiffAt_cutoffNumerator (k : Parameters) (y : ComplexTwoSpace) : ContDiffAt ℝ ∞ (cutoffNumerator k) y :=
  ((contDiffAt_cutoffNearOne_snd k y).mul contDiffAt_fst).mul (contDiffAt_const.add contDiffAt_snd)
lemma contDiffAt_horizontalDenominator (k : Parameters) {y : ComplexTwoSpace} (h : y.2 ≠ 0) : ContDiffAt ℝ ∞ (horizontalDenominator k) y :=
  contDiffAt_const.sub (contDiffAt_fst.mul ((contDiffAt_horizontalCoefficient k h).comp y contDiffAt_snd))
lemma contDiffAt_horizontalZCoord (k : Parameters) {y : ComplexTwoSpace} (h : y.2 ≠ 0) (h1 : horizontalDenominator k y ≠ 0) : ContDiffAt ℝ ∞ (horizontalZCoord k) y := by
  show ContDiffAt ℝ ∞ (fun p : ComplexTwoSpace => 4 * p.2 * p.1 / horizontalDenominator k p) y
  exact contDiffAt_div ((contDiffAt_const.mul contDiffAt_snd).mul contDiffAt_fst) (contDiffAt_horizontalDenominator k h) h1
lemma contDiffAt_cutoffDenominator (k : Parameters) {y : ComplexTwoSpace} (h : y.2 ≠ 0) (h1 : horizontalDenominator k y ≠ 0) : ContDiffAt ℝ ∞ (cutoffDenominator k) y := by
  show ContDiffAt ℝ ∞ (fun p : ComplexTwoSpace => 1 - (k.cutoffNearOne p.2 : ℂ) * horizontalZCoord k p / 2) y
  exact contDiffAt_const.sub (contDiffAt_div ((contDiffAt_cutoffNearOne_snd k y).mul (contDiffAt_horizontalZCoord k h h1)) contDiffAt_const two_ne_zero)

lemma tubeCoordChangeFactor_of_isVertical (k : Parameters) {D : TubeFace} (hD : isVertical D = true) : tubeCoordChangeFactor k D = fun _ => 1 := by
  funext p; simp only [tubeCoordChangeFactor, hD, ↓reduceIte]
lemma tubeCoordChangeFactor_of_not_isVertical (k : Parameters) {D : TubeFace} (hD : isVertical D = false) :
    tubeCoordChangeFactor k D = fun p => 2 / (horizontalDenominator k p * cutoffDenominator k p) := by
  funext p; simp only [tubeCoordChangeFactor, hD, Bool.false_eq_true, ↓reduceIte]; rfl
lemma tubeCoordChangeSnd_of_isVertical (k : Parameters) {D : TubeFace} (hD : isVertical D = true) :
    tubeCoordChangeSnd k D = fun p => (4 * p.2 + cutoffNumerator k p) / (4 - cutoffNumerator k p) := by
  funext p; simp only [tubeCoordChangeSnd, hD, ↓reduceIte]; rfl
lemma tubeCoordChangeSnd_of_not_isVertical (k : Parameters) {D : TubeFace} (hD : isVertical D = false) : tubeCoordChangeSnd k D = fun p => p.2 * cutoffDenominator k p := by
  funext p; simp only [tubeCoordChangeSnd, hD, Bool.false_eq_true, ↓reduceIte]; rfl

lemma cutoffNumerator_zero_fst (k : Parameters) (t : ℂ) : cutoffNumerator k (0, t) = 0 := by simp [cutoffNumerator]
lemma horizontalZCoord_zero_fst (k : Parameters) (t : ℂ) : horizontalZCoord k (0, t) = 0 := by simp [horizontalZCoord]
lemma horizontalDenominator_zero_fst (k : Parameters) (t : ℂ) : horizontalDenominator k (0, t) = 2 := by simp [horizontalDenominator]
lemma cutoffDenominator_zero_fst (k : Parameters) (t : ℂ) : cutoffDenominator k (0, t) = 1 := by simp [cutoffDenominator, horizontalZCoord_zero_fst]

lemma tubeCoordChangeFactor_zero_fst (k : Parameters) (D : TubeFace) (t : ℂ) : tubeCoordChangeFactor k D (0, t) = 1 := by
  cases hD : isVertical D
  · rw [tubeCoordChangeFactor_of_not_isVertical k hD]; simp [horizontalDenominator_zero_fst, cutoffDenominator_zero_fst]
  · rw [tubeCoordChangeFactor_of_isVertical k hD]
lemma tubeCoordChangeSnd_zero_fst (k : Parameters) (D : TubeFace) (t : ℂ) : tubeCoordChangeSnd k D (0, t) = t := by
  cases hD : isVertical D
  · rw [tubeCoordChangeSnd_of_not_isVertical k hD]; simp [cutoffDenominator_zero_fst]
  · rw [tubeCoordChangeSnd_of_isVertical k hD]; simp [cutoffNumerator_zero_fst]

section
variable (k : Parameters) {w : ℂ} (h0 : w ≠ 0)
include h0

lemma eventually_snd_ne_zero : ∀ᶠ y in 𝓝 ((0, w) : ComplexTwoSpace), y.2 ≠ 0 := continuousAt_snd.eventually_ne h0
lemma eventually_horizontalDenominator_ne_zero : ∀ᶠ y in 𝓝 ((0, w) : ComplexTwoSpace), horizontalDenominator k y ≠ 0 :=
  (contDiffAt_horizontalDenominator k (y := (0, w)) h0).continuousAt.eventually_ne (by rw [horizontalDenominator_zero_fst]; norm_num)
lemma contDiffAt_horizontalZCoord_zero_fst : ContDiffAt ℝ ∞ (horizontalZCoord k) ((0, w) : ComplexTwoSpace) := contDiffAt_horizontalZCoord k (y := (0, w)) h0 (by rw [horizontalDenominator_zero_fst]; norm_num)
lemma eventually_cutoffDenominator_ne_zero : ∀ᶠ y in 𝓝 ((0, w) : ComplexTwoSpace), cutoffDenominator k y ≠ 0 :=
  (contDiffAt_cutoffDenominator k (y := (0, w)) h0 (by rw [horizontalDenominator_zero_fst]; norm_num)).continuousAt.eventually_ne (by rw [cutoffDenominator_zero_fst]; norm_num)
lemma eventually_two_sub_horizontalZCoord_ne_zero : ∀ᶠ y in 𝓝 ((0, w) : ComplexTwoSpace), 2 - horizontalZCoord k y ≠ 0 :=
  (continuousAt_const.sub (contDiffAt_horizontalZCoord_zero_fst k h0).continuousAt).eventually_ne (by simp only [Pi.sub_apply, horizontalZCoord_zero_fst]; norm_num)

lemma isSmoothNear_tubeCoordChangeFactor (D : TubeFace) : IsSmoothNear (tubeCoordChangeFactor k D) ((0, w) : ComplexTwoSpace) := by
  cases hD : isVertical D
  · rw [tubeCoordChangeFactor_of_not_isVertical k hD]
    filter_upwards [eventually_snd_ne_zero h0, eventually_horizontalDenominator_ne_zero k h0, eventually_cutoffDenominator_ne_zero k h0] with y hy1 hy2 hy3
    exact contDiffAt_div contDiffAt_const ((contDiffAt_horizontalDenominator k hy1).mul (contDiffAt_cutoffDenominator k hy1 hy2)) (mul_ne_zero hy2 hy3)
  · rw [tubeCoordChangeFactor_of_isVertical k hD]; exact Eventually.of_forall fun _ => contDiffAt_const

lemma isSmoothNear_tubeCoordChangeSnd (D : TubeFace) : IsSmoothNear (tubeCoordChangeSnd k D) ((0, w) : ComplexTwoSpace) := by
  cases hD : isVertical D
  · rw [tubeCoordChangeSnd_of_not_isVertical k hD]
    filter_upwards [eventually_snd_ne_zero h0, eventually_horizontalDenominator_ne_zero k h0] with y hy1 hy2
    exact contDiffAt_snd.mul (contDiffAt_cutoffDenominator k hy1 hy2)
  · rw [tubeCoordChangeSnd_of_isVertical k hD]
    have e : ∀ᶠ y in 𝓝 ((0, w) : ComplexTwoSpace), 4 - cutoffNumerator k y ≠ 0 :=
      (continuousAt_const.sub (contDiffAt_cutoffNumerator k _).continuousAt).eventually_ne (by simp only [Pi.sub_apply, cutoffNumerator_zero_fst]; norm_num)
    filter_upwards [e] with y hy
    exact contDiffAt_div ((contDiffAt_const.mul contDiffAt_snd).add (contDiffAt_cutoffNumerator k y))
      (contDiffAt_const.sub (contDiffAt_cutoffNumerator k y)) hy
end

section
variable (k : Parameters) {w : ℂ} (h0 : w ≠ 0)
include h0

lemma eventually_contDiffAt_tubeCoordChange (D : TubeFace) : ∀ᶠ y in 𝓝 ((0, w) : ComplexTwoSpace), ContDiffAt ℝ ∞ (tubeCoordChange k D) y := by
  filter_upwards [isSmoothNear_tubeCoordChangeFactor k h0 D, isSmoothNear_tubeCoordChangeSnd k h0 D] with y h1 h2
  exact (contDiffAt_fst.mul h1).prodMk h2

lemma injective_fderiv_tubeCoordChange (D : TubeFace) : Function.Injective (fderiv ℝ (tubeCoordChange k D) ((0, w) : ComplexTwoSpace)) := by
  have hM := ((isSmoothNear_tubeCoordChangeFactor k h0 D).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hW := ((isSmoothNear_tubeCoordChangeSnd k h0 D).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hT : HasFDerivAt (tubeCoordChange k D) _ ((0, w) : ComplexTwoSpace) := (hasFDerivAt_fst.mul hM).prodMk hW
  rw [hT.fderiv]
  have hline : HasFDerivAt (fun t : ℂ => ((0 : ℂ), t)) (ContinuousLinearMap.inr ℝ ℂ ℂ) w :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id w)
  have hcomp := hW.comp w hline
  have hid : HasFDerivAt (fun t : ℂ => tubeCoordChangeSnd k D (0, t)) (ContinuousLinearMap.id ℝ ℂ) w := by
    have : (fun t : ℂ => tubeCoordChangeSnd k D (0, t)) = id := funext fun t => tubeCoordChangeSnd_zero_fst k D t
    rw [this]; exact hasFDerivAt_id w
  have heq := hcomp.unique hid
  rw [injective_iff_map_eq_zero]
  intro v hv
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero, tubeCoordChangeFactor_zero_fst, zero_mul, one_mul, zero_add] at hv
  obtain ⟨h1, h2⟩ := hv
  have h3 := DFunLike.congr_fun heq v.2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.id_apply] at h3
  have hv : v = (0, v.2) := Prod.ext h1 rfl
  rw [hv] at h2
  rw [h3] at h2
  exact Prod.ext h1 h2

lemma isSmoothLocalDiffeomorphAt_tubeCoordChange (D : TubeFace) : IsSmoothLocalDiffeomorphAt (tubeCoordChange k D) ((0, w) : ComplexTwoSpace) := by
  have hi := injective_fderiv_tubeCoordChange k h0 D
  exact isLocalDiffeomorphAt_of_bijective_fderiv (tubeCoordChange k D) ((0, w) : ComplexTwoSpace) (eventually_contDiffAt_tubeCoordChange k h0 D)
    ⟨hi, LinearMap.injective_iff_surjective (f := (fderiv ℝ (tubeCoordChange k D) ((0, w) : ComplexTwoSpace) : ComplexTwoSpace →ₗ[ℝ] ComplexTwoSpace)).mp hi⟩
end

end MonopoleEquations.HolomorphicTubeCharts
