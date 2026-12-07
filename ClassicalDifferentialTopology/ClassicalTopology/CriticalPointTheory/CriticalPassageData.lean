import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.DefiniteQuadraticChart
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.PartialSumsOfSquares
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
set_option backward.isDefEq.respectTransparency false

open scoped Topology ContDiff Manifold
open Set Filter Metric Function Module
open ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow (sublevelSet mem_sublevelSet)

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

section

variable {ε : ℝ}

def plateauBump (hε : 0 < ε) : ContDiffBump (ε : ℝ) where
  rIn := 3 * ε / 4
  rOut := ε
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

def scaledBumpTailIntegral (hε : 0 < ε) (r : ℝ) : ℝ := 9 / 10 * ∫ s in r..(2 * ε), (plateauBump hε : ℝ → ℝ) s

variable (hε : 0 < ε)

lemma plateauBump_eq_one {s : ℝ} (hs : s ∈ Icc (ε / 4) (7 * ε / 4)) : (plateauBump hε : ℝ → ℝ) s = 1 := by
  apply (plateauBump hε).one_of_mem_closedBall
  rw [mem_closedBall, Real.dist_eq, abs_le]
  simp only [plateauBump]
  constructor <;> linarith [hs.1, hs.2]

lemma plateauBump_eq_zero_of_le {s : ℝ} (hs : 2 * ε ≤ s) : (plateauBump hε : ℝ → ℝ) s = 0 := by
  apply (plateauBump hε).zero_of_le_dist
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  simp only [plateauBump]
  linarith

lemma hasDerivAt_scaledBumpTailIntegral (r : ℝ) :
    HasDerivAt (scaledBumpTailIntegral hε) (-(9 / 10) * (plateauBump hε : ℝ → ℝ) r) r := by
  have h : scaledBumpTailIntegral hε = fun r => 9 / 10 * -∫ s in (2 * ε)..r, (plateauBump hε : ℝ → ℝ) s :=
    funext fun r => by rw [scaledBumpTailIntegral, intervalIntegral.integral_symm]
  rw [h]
  have := (((plateauBump hε).continuous.integral_hasStrictDerivAt (2 * ε) r).hasDerivAt.neg).const_mul
    (9 / 10 : ℝ)
  simpa [neg_mul, mul_neg] using this

lemma deriv_scaledBumpTailIntegral : deriv (scaledBumpTailIntegral hε) = fun r => -(9 / 10) * (plateauBump hε : ℝ → ℝ) r :=
  funext fun r => (hasDerivAt_scaledBumpTailIntegral hε r).deriv

lemma differentiable_scaledBumpTailIntegral : Differentiable ℝ (scaledBumpTailIntegral hε) :=
  fun r => (hasDerivAt_scaledBumpTailIntegral hε r).differentiableAt

lemma contDiff_scaledBumpTailIntegral : ContDiff ℝ ∞ (scaledBumpTailIntegral hε) := by
  rw [contDiff_infty_iff_deriv, deriv_scaledBumpTailIntegral]
  exact ⟨differentiable_scaledBumpTailIntegral hε, contDiff_const.mul (plateauBump hε).contDiff⟩

lemma neg_one_lt_deriv_scaledBumpTailIntegral (r : ℝ) : -1 < -(9 / 10) * (plateauBump hε : ℝ → ℝ) r := by
  have := (plateauBump hε).le_one (x := r)
  linarith

lemma deriv_scaledBumpTailIntegral_nonpos (r : ℝ) : -(9 / 10) * (plateauBump hε : ℝ → ℝ) r ≤ 0 := by
  have := (plateauBump hε).nonneg (x := r)
  linarith

lemma scaledBumpTailIntegral_eq_zero_of_le {r : ℝ} (hr : 2 * ε ≤ r) : scaledBumpTailIntegral hε r = 0 := by
  rw [scaledBumpTailIntegral, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => ?_)]
  · simp
  · rw [uIcc_of_ge hr] at hs
    exact plateauBump_eq_zero_of_le hε hs.1

lemma scaledBumpTailIntegral_nonneg (r : ℝ) : 0 ≤ scaledBumpTailIntegral hε r := by
  rcases le_or_gt (2 * ε) r with hr | hr
  · rw [scaledBumpTailIntegral_eq_zero_of_le hε hr]
  · exact mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg hr.le fun s _ => (plateauBump hε).nonneg)

lemma lt_scaledBumpTailIntegral_zero : ε < scaledBumpTailIntegral hε 0 := by
  have hint : IntervalIntegrable (plateauBump hε : ℝ → ℝ) MeasureTheory.volume 0 (2 * ε) :=
    (plateauBump hε).continuous.intervalIntegrable _ _
  have h1 : ∫ s in (ε / 4)..(7 * ε / 4), (plateauBump hε : ℝ → ℝ) s = 3 * ε / 2 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun s hs => ?_),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    · ring
    · rw [uIcc_of_le (by linarith)] at hs
      exact plateauBump_eq_one hε hs
  have h2 : ∫ s in (ε / 4)..(7 * ε / 4), (plateauBump hε : ℝ → ℝ) s ≤
      ∫ s in (0:ℝ)..(2 * ε), (plateauBump hε : ℝ → ℝ) s :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall fun s => (plateauBump hε).nonneg) hint
  rw [scaledBumpTailIntegral]
  linarith

end

section

variable {d : ℕ} (k : ℕ)

def indexSignWeight (k : ℕ) (i : Fin d) : ℝ := if (i : ℕ) < k then -1 else 1

def ellipsoidWeight (k : ℕ) (i : Fin d) : ℝ := if (i : ℕ) < k then 1 else 2

lemma normalFormSign_eq_indexSignWeight (i : Fin d) : normalFormSign k i = indexSignWeight k i := rfl

lemma neg_sumSqBelow_add_sumSqFrom (y : Fin d → ℝ) : -sumSqBelow k y + sumSqFrom k y = weightedSumSq (indexSignWeight k) y := by
  rw [sumSqBelow, sumSqFrom, weightedSumSq, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold indexSignWeight; split_ifs <;> ring

lemma sum_normalFormSign_mul_sq (y : Fin d → ℝ) :
    ∑ i, normalFormSign k i * y i ^ 2 = -sumSqBelow k y + sumSqFrom k y := by
  rw [neg_sumSqBelow_add_sumSqFrom]; rfl

def ellipsoidForm (k : ℕ) (y : Fin d → ℝ) : ℝ := sumSqBelow k y + 2 * sumSqFrom k y

lemma ellipsoidForm_eq_weightedSumSq (y : Fin d → ℝ) : ellipsoidForm k y = weightedSumSq (ellipsoidWeight k) y := by
  rw [ellipsoidForm, sumSqBelow, sumSqFrom, weightedSumSq, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold ellipsoidWeight; split_ifs <;> ring

@[simp] lemma ellipsoidForm_zero : ellipsoidForm k (0 : Fin d → ℝ) = 0 := by simp [ellipsoidForm]

lemma sumSq_le_ellipsoidForm (y : Fin d → ℝ) : sumSq y ≤ ellipsoidForm k y := by
  rw [sumSq, ← sumSqBelow_add_sumSqFrom k y, ellipsoidForm]
  linarith [sumSqFrom_nonneg k y]

lemma continuous_ellipsoidForm : Continuous (ellipsoidForm (d := d) k) :=
  (continuous_sumSqBelow k).add (continuous_const.mul (continuous_sumSqFrom k))

lemma contDiff_ellipsoidForm {n : WithTop ℕ∞} : ContDiff ℝ n (ellipsoidForm (d := d) k) :=
  (contDiff_sumSqBelow k).add (contDiff_const.mul (contDiff_sumSqFrom k))

theorem fderiv_normalForm_sub_comp_ellipsoidForm_eq_zero_iff {c : ℝ} {μ μ' : ℝ → ℝ} (hμ : ∀ r, HasDerivAt μ (μ' r) r)
    (h1 : ∀ r, -1 < μ' r) (h2 : ∀ r, μ' r ≤ 0) (y : Fin d → ℝ) :
    fderiv ℝ (fun y => c - sumSqBelow k y + sumSqFrom k y - μ (ellipsoidForm k y)) y = 0 ↔ y = 0 := by
  have hGeq : (fun y : Fin d → ℝ => c - sumSqBelow k y + sumSqFrom k y - μ (ellipsoidForm k y)) =
      fun y => c + weightedSumSq (indexSignWeight k) y - μ (weightedSumSq (ellipsoidWeight k) y) := by
    funext y; rw [← neg_sumSqBelow_add_sumSqFrom, ← ellipsoidForm_eq_weightedSumSq]; ring
  have hG : HasFDerivAt (fun y : Fin d → ℝ => c - sumSqBelow k y + sumSqFrom k y - μ (ellipsoidForm k y))
      (weightedSumSqDeriv (indexSignWeight k) y - μ' (weightedSumSq (ellipsoidWeight k) y) • weightedSumSqDeriv (ellipsoidWeight k) y) y := by
    rw [hGeq]
    exact ((hasFDerivAt_weightedSumSq _ y).const_add c).sub
      ((hμ _).comp_hasFDerivAt y (hasFDerivAt_weightedSumSq _ y))
  rw [hG.fderiv]
  constructor
  · intro h0
    funext j
    have hj := DFunLike.congr_fun h0 (Pi.single j 1)
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, weightedSumSqDeriv_apply_single,
      weightedSumSqDeriv_apply_single, smul_eq_mul, ContinuousLinearMap.zero_apply] at hj
    have hfac : indexSignWeight k j - μ' (weightedSumSq (ellipsoidWeight k) y) * ellipsoidWeight k j ≠ 0 := by
      unfold indexSignWeight ellipsoidWeight
      split_ifs with hjk
      · have := h1 (weightedSumSq (fun i : Fin d => if (i : ℕ) < k then (1:ℝ) else 2) y); linarith
      · have := h2 (weightedSumSq (fun i : Fin d => if (i : ℕ) < k then (1:ℝ) else 2) y); linarith
    have : 2 * y j * (indexSignWeight k j - μ' (weightedSumSq (ellipsoidWeight k) y) * ellipsoidWeight k j) = 0 := by
      linear_combination hj
    simpa [hfac] using this
  · rintro rfl
    simp [weightedSumSqDeriv]

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

structure CriticalPassageData (I : ModelWithCorners ℝ E H) [I.Boundaryless] (f : M → ℝ) (p : M)
    (ε : ℝ) where
  chart : OpenPartialHomeomorph M (Fin (finrank ℝ E) → ℝ)
  mem_chart_source : p ∈ chart.source
  chart_apply_eq_zero : chart p = 0
  contMDiffOn_chart : ContMDiffOn I 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) ∞ chart chart.source
  contMDiffOn_chart_symm : ContMDiffOn 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) I ∞ chart.symm chart.target
  index : ℕ
  index_eq : index = negativeIndex (secondDeriv I f p)
  eq_normalForm : ∀ x ∈ chart.source, f x = f p - sumSqBelow index (chart x) + sumSqFrom index (chart x)
  size_pos : 0 < ε
  sumSq_le_subset_target : {y | sumSq y ≤ 2 * ε} ⊆ chart.target
  bump : ℝ → ℝ
  contDiff_bump : ContDiff ℝ ∞ bump
  lt_bump_zero : ε < bump 0
  bump_eq_zero_of_le : ∀ r, 2 * ε ≤ r → bump r = 0
  bump_nonneg : ∀ r, 0 ≤ bump r
  bumpDeriv : ℝ → ℝ
  hasDerivAt_bump : ∀ r, HasDerivAt bump (bumpDeriv r) r
  neg_one_lt_bumpDeriv : ∀ r, -1 < bumpDeriv r
  bumpDeriv_nonpos : ∀ r, bumpDeriv r ≤ 0

namespace CriticalPassageData

variable {f : M → ℝ} {p : M} {ε : ℝ}

theorem exists_pos_forall_nonempty [FiniteDimensional ℝ E] [IsManifold I ∞ M] (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hp : IsCriticalPoint I f p) (hH : IsNondegenerate (secondDeriv I f p)) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → Nonempty (CriticalPassageData I f p ε) := by
  obtain ⟨Φ, hpΦ, hΦp, hsm, hsymm, hquad⟩ := exists_chart_eq_sum_sq hf hp hH
  have h0t : (0 : Fin (finrank ℝ E) → ℝ) ∈ Φ.target := hΦp ▸ Φ.map_source hpΦ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Φ.open_target.mem_nhds h0t)
  refine ⟨(r / 2) ^ 2 / 2, by positivity, fun ε hε hεr => ⟨?_⟩⟩
  exact
    { chart := Φ
      mem_chart_source := hpΦ
      chart_apply_eq_zero := hΦp
      contMDiffOn_chart := hsm
      contMDiffOn_chart_symm := hsymm
      index := negativeIndex (secondDeriv I f p)
      index_eq := rfl
      eq_normalForm := fun x hx => by rw [hquad x hx, sum_normalFormSign_mul_sq]; ring
      size_pos := hε
      sumSq_le_subset_target := fun y hy => hball <| by
        rw [mem_ball_zero_iff]
        refine (norm_le_sqrt_of_sumSq_le hy).trans_lt ?_
        calc Real.sqrt (2 * ε) ≤ Real.sqrt ((r / 2) ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = r / 2 := Real.sqrt_sq (by positivity)
          _ < r := by linarith
      bump := scaledBumpTailIntegral hε
      contDiff_bump := contDiff_scaledBumpTailIntegral hε
      lt_bump_zero := lt_scaledBumpTailIntegral_zero hε
      bump_eq_zero_of_le := fun r hr => scaledBumpTailIntegral_eq_zero_of_le hε hr
      bump_nonneg := scaledBumpTailIntegral_nonneg hε
      bumpDeriv := fun r => -(9 / 10) * (plateauBump hε : ℝ → ℝ) r
      hasDerivAt_bump := hasDerivAt_scaledBumpTailIntegral hε
      neg_one_lt_bumpDeriv := neg_one_lt_deriv_scaledBumpTailIntegral hε
      bumpDeriv_nonpos := deriv_scaledBumpTailIntegral_nonpos hε }

variable (D : CriticalPassageData I f p ε)

def chartEllipsoidForm (y : Fin (finrank ℝ E) → ℝ) : ℝ := ellipsoidForm D.index y

def correction : M → ℝ := D.chart.source.indicator fun x => D.bump (D.chartEllipsoidForm (D.chart x))

def modifiedFunction : M → ℝ := fun x => f x - D.correction x

def ellipsoid : Set M := D.chart.symm '' {y | D.chartEllipsoidForm y ≤ 2 * ε}

lemma setOf_ellipsoidForm_le_subset_target : {y | D.chartEllipsoidForm y ≤ 2 * ε} ⊆ D.chart.target :=
  fun y hy => D.sumSq_le_subset_target ((sumSq_le_ellipsoidForm D.index y).trans hy)

lemma ellipsoid_subset_source : D.ellipsoid ⊆ D.chart.source := by
  rintro _ ⟨y, hy, rfl⟩; exact D.chart.map_target (D.setOf_ellipsoidForm_le_subset_target hy)

lemma mem_ellipsoid_iff {x : M} : x ∈ D.ellipsoid ↔ x ∈ D.chart.source ∧ D.chartEllipsoidForm (D.chart x) ≤ 2 * ε := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyt := D.setOf_ellipsoidForm_le_subset_target hy
    exact ⟨D.chart.map_target hyt, by rwa [D.chart.right_inv hyt]⟩
  · rintro ⟨hx, hQ⟩
    exact ⟨D.chart x, hQ, D.chart.left_inv hx⟩

lemma center_mem_ellipsoid : p ∈ D.ellipsoid :=
  D.mem_ellipsoid_iff.2 ⟨D.mem_chart_source, by rw [D.chart_apply_eq_zero, chartEllipsoidForm, ellipsoidForm_zero]; linarith [D.size_pos]⟩

lemma isCompact_ellipsoid : IsCompact D.ellipsoid :=
  ((isCompact_setOf_sumSq_le (2 * ε)).of_isClosed_subset
      (isClosed_le (continuous_ellipsoidForm D.index) continuous_const) (fun y hy => (sumSq_le_ellipsoidForm D.index y).trans hy)
    ).image_of_continuousOn (D.chart.continuousOn_symm.mono D.setOf_ellipsoidForm_le_subset_target)

lemma isClosed_ellipsoid [T2Space M] : IsClosed D.ellipsoid := D.isCompact_ellipsoid.isClosed

lemma correction_of_mem_source {x : M} (hx : x ∈ D.chart.source) : D.correction x = D.bump (D.chartEllipsoidForm (D.chart x)) :=
  indicator_of_mem hx _

lemma correction_of_not_mem_source {x : M} (hx : x ∉ D.chart.source) : D.correction x = 0 := indicator_of_notMem hx _

lemma correction_nonneg (x : M) : 0 ≤ D.correction x := by
  by_cases hx : x ∈ D.chart.source
  · rw [D.correction_of_mem_source hx]; exact D.bump_nonneg _
  · rw [D.correction_of_not_mem_source hx]

lemma correction_eq_zero_of_not_mem_ellipsoid {x : M} (hx : x ∉ D.ellipsoid) : D.correction x = 0 := by
  by_cases hxs : x ∈ D.chart.source
  · rw [D.correction_of_mem_source hxs]
    exact D.bump_eq_zero_of_le _ (le_of_not_ge fun h => hx (D.mem_ellipsoid_iff.2 ⟨hxs, h⟩))
  · exact D.correction_of_not_mem_source hxs

theorem modifiedFunction_eq_of_mem_source {x : M} (hx : x ∈ D.chart.source) :
    D.modifiedFunction x = f p - sumSqBelow D.index (D.chart x) + sumSqFrom D.index (D.chart x) - D.bump (D.chartEllipsoidForm (D.chart x)) := by
  rw [modifiedFunction, D.correction_of_mem_source hx, D.eq_normalForm x hx]

theorem modifiedFunction_eq_of_not_mem_ellipsoid {x : M} (hx : x ∉ D.ellipsoid) : D.modifiedFunction x = f x := by
  rw [modifiedFunction, D.correction_eq_zero_of_not_mem_ellipsoid hx, sub_zero]

theorem modifiedFunction_le (x : M) : D.modifiedFunction x ≤ f x := sub_le_self _ (D.correction_nonneg x)

theorem modifiedFunction_eventuallyEq [T2Space M] {x : M} (hx : x ∉ D.ellipsoid) : D.modifiedFunction =ᶠ[𝓝 x] f := by
  filter_upwards [D.isClosed_ellipsoid.isOpen_compl.mem_nhds hx] with z hz
  exact D.modifiedFunction_eq_of_not_mem_ellipsoid hz

theorem modifiedFunction_apply_center : D.modifiedFunction p = f p - D.bump 0 := by
  rw [D.modifiedFunction_eq_of_mem_source D.mem_chart_source, D.chart_apply_eq_zero]; simp [chartEllipsoidForm]

theorem modifiedFunction_apply_center_lt : D.modifiedFunction p < f p - ε := by rw [D.modifiedFunction_apply_center]; linarith [D.lt_bump_zero]

theorem contMDiff_correction [T2Space M] : ContMDiff I 𝓘(ℝ, ℝ) ∞ D.correction := by
  intro x
  by_cases hx : x ∈ D.chart.source
  · have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => D.bump (D.chartEllipsoidForm (D.chart x))) x :=
      ((D.contDiff_bump.comp (contDiff_ellipsoidForm D.index)).contMDiff.contMDiffAt).comp x
        (D.contMDiffOn_chart.contMDiffAt (D.chart.open_source.mem_nhds hx))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [D.chart.open_source.mem_nhds hx] with z hz
    exact D.correction_of_mem_source hz
  · have hx' : x ∉ D.ellipsoid := fun h => hx (D.ellipsoid_subset_source h)
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [D.isClosed_ellipsoid.isOpen_compl.mem_nhds hx'] with z hz
    exact D.correction_eq_zero_of_not_mem_ellipsoid hz

theorem contMDiff_modifiedFunction [T2Space M] (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : ContMDiff I 𝓘(ℝ, ℝ) ∞ D.modifiedFunction :=
  hf.sub D.contMDiff_correction

lemma lt_add_of_ellipsoidForm_lt {x : M} (hx : x ∈ D.chart.source) (hQ : D.chartEllipsoidForm (D.chart x) < 2 * ε) : f x < f p + ε := by
  rw [D.eq_normalForm x hx]
  have := sumSqBelow_nonneg D.index (D.chart x)
  unfold chartEllipsoidForm ellipsoidForm at hQ
  linarith

theorem sublevelSet_modifiedFunction_add_eq : sublevelSet D.modifiedFunction (f p + ε) = sublevelSet f (f p + ε) := by
  ext x
  simp only [mem_sublevelSet]
  refine ⟨fun h => ?_, fun h => (D.modifiedFunction_le x).trans h⟩
  by_cases hx : x ∈ D.ellipsoid
  · obtain ⟨hxs, hQ⟩ := D.mem_ellipsoid_iff.1 hx
    rcases hQ.lt_or_eq with hQ | hQ
    · exact (D.lt_add_of_ellipsoidForm_lt hxs hQ).le
    · rwa [modifiedFunction, D.correction_of_mem_source hxs, hQ, D.bump_eq_zero_of_le _ le_rfl, sub_zero] at h
  · rwa [D.modifiedFunction_eq_of_not_mem_ellipsoid hx] at h

lemma mdifferentiable_normalCoordinates : D.chart.MDifferentiable I 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) :=
  ⟨D.contMDiffOn_chart.mdifferentiableOn (by simp), D.contMDiffOn_chart_symm.mdifferentiableOn (by simp)⟩

theorem isCriticalPoint_iff_fderiv_eq_zero_of_eventuallyEq {h : M → ℝ}
    {G : (Fin (finrank ℝ E) → ℝ) → ℝ} (hG : ContDiff ℝ 1 G) {x : M} (hx : x ∈ D.chart.source)
    (heq : h =ᶠ[𝓝 x] G ∘ D.chart) : IsCriticalPoint I h x ↔ fderiv ℝ G (D.chart x) = 0 := by
  have hΦ : MDifferentiableAt I 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) D.chart x :=
    (D.mdifferentiable_normalCoordinates.1 x hx).mdifferentiableAt (D.chart.open_source.mem_nhds hx)
  have hGd : MDifferentiableAt 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) 𝓘(ℝ, ℝ) G (D.chart x) :=
    ((hG.differentiable one_ne_zero) _).mdifferentiableAt
  have h1 : mfderiv I 𝓘(ℝ, ℝ) h x =
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) 𝓘(ℝ, ℝ) G (D.chart x)).comp
        (mfderiv I 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) D.chart x) := by
    rw [heq.mfderiv_eq, mfderiv_comp x hGd hΦ]
  have hsurj := D.mdifferentiable_normalCoordinates.mfderiv_surjective hx
  rw [IsCriticalPoint, h1, mfderiv_eq_fderiv]
  constructor
  · intro h0
    ext v
    obtain ⟨w, rfl⟩ := hsurj v
    exact DFunLike.congr_fun h0 w
  · intro h0
    ext w
    change fderiv ℝ G (D.chart x) (mfderiv I 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) D.chart x w) = 0
    rw [h0]; rfl

theorem isCriticalPoint_iff_eq_of_mem_source {x : M} (hx : x ∈ D.chart.source) :
    IsCriticalPoint I f x ↔ x = p := by
  have hG : ContDiff ℝ 1 (fun y : Fin (finrank ℝ E) → ℝ => f p - sumSqBelow D.index y + sumSqFrom D.index y) :=
    (contDiff_const.sub (contDiff_sumSqBelow D.index)).add (contDiff_sumSqFrom D.index)
  have heq : f =ᶠ[𝓝 x] (fun y => f p - sumSqBelow D.index y + sumSqFrom D.index y) ∘ D.chart := by
    filter_upwards [D.chart.open_source.mem_nhds hx] with z hz
    exact D.eq_normalForm z hz
  rw [D.isCriticalPoint_iff_fderiv_eq_zero_of_eventuallyEq hG hx heq]
  have key := fderiv_normalForm_sub_comp_ellipsoidForm_eq_zero_iff D.index (c := f p) (μ := fun _ => (0 : ℝ))
    (μ' := fun _ => 0) (fun r => hasDerivAt_const r (0 : ℝ)) (fun _ => by norm_num)
    (fun _ => le_rfl) (D.chart x)
  simp only [sub_zero] at key
  rw [key, ← D.chart_apply_eq_zero]
  exact ⟨fun h => D.chart.injOn hx D.mem_chart_source h, fun h => congrArg D.chart h⟩

theorem isCriticalPoint_modifiedFunction_iff_eq_of_mem_source {x : M} (hx : x ∈ D.chart.source) :
    IsCriticalPoint I D.modifiedFunction x ↔ x = p := by
  have hG : ContDiff ℝ 1 (fun y : Fin (finrank ℝ E) → ℝ =>
      f p - sumSqBelow D.index y + sumSqFrom D.index y - D.bump (ellipsoidForm D.index y)) :=
    ((contDiff_const.sub (contDiff_sumSqBelow D.index)).add (contDiff_sumSqFrom D.index)).sub
      ((D.contDiff_bump.of_le (by simp)).comp (contDiff_ellipsoidForm D.index))
  have heq : D.modifiedFunction =ᶠ[𝓝 x] (fun y => f p - sumSqBelow D.index y + sumSqFrom D.index y - D.bump (ellipsoidForm D.index y)) ∘ D.chart := by
    filter_upwards [D.chart.open_source.mem_nhds hx] with z hz
    exact D.modifiedFunction_eq_of_mem_source hz
  rw [D.isCriticalPoint_iff_fderiv_eq_zero_of_eventuallyEq hG hx heq,
    fderiv_normalForm_sub_comp_ellipsoidForm_eq_zero_iff D.index D.hasDerivAt_bump D.neg_one_lt_bumpDeriv D.bumpDeriv_nonpos, ← D.chart_apply_eq_zero]
  exact ⟨fun h => D.chart.injOn hx D.mem_chart_source h, fun h => congrArg D.chart h⟩

theorem isCriticalPoint_modifiedFunction_iff [T2Space M] (x : M) :
    IsCriticalPoint I D.modifiedFunction x ↔ IsCriticalPoint I f x := by
  by_cases hx : x ∈ D.chart.source
  · rw [D.isCriticalPoint_modifiedFunction_iff_eq_of_mem_source hx, D.isCriticalPoint_iff_eq_of_mem_source hx]
  · have hx' : x ∉ D.ellipsoid := fun h => hx (D.ellipsoid_subset_source h)
    simp only [IsCriticalPoint, (D.modifiedFunction_eventuallyEq hx').mfderiv_eq]

theorem not_isCriticalPoint_modifiedFunction [T2Space M]
    (honly : ∀ x, IsCriticalPoint I f x → f x ∈ Icc (f p - ε) (f p + ε) → x = p) {x : M}
    (hFx : D.modifiedFunction x ∈ Icc (f p - ε) (f p + ε)) : ¬ IsCriticalPoint I D.modifiedFunction x := by
  intro hcrit
  have hcf : IsCriticalPoint I f x := (D.isCriticalPoint_modifiedFunction_iff x).1 hcrit
  by_cases hx : x ∈ D.ellipsoid
  · have hxp : x = p :=
      (D.isCriticalPoint_iff_eq_of_mem_source (D.ellipsoid_subset_source hx)).1 hcf
    rw [hxp] at hFx
    linarith [D.modifiedFunction_apply_center_lt, hFx.1]
  · rw [D.modifiedFunction_eq_of_not_mem_ellipsoid hx] at hFx
    exact hx ((honly x hcf hFx) ▸ D.center_mem_ellipsoid)

theorem sublevelSet_subset_sublevelSet_modifiedFunction (a : ℝ) : sublevelSet f a ⊆ sublevelSet D.modifiedFunction a :=
  fun x hx => (D.modifiedFunction_le x).trans hx

theorem mem_sublevelSet_iff_of_mem_source {x : M} (hx : x ∈ D.chart.source) :
    x ∈ sublevelSet f (f p - ε) ↔ -sumSqBelow D.index (D.chart x) + sumSqFrom D.index (D.chart x) ≤ -ε := by
  rw [mem_sublevelSet, D.eq_normalForm x hx]
  constructor <;> intro h <;> linarith

theorem mem_sublevelSet_modifiedFunction_iff_of_mem_source {x : M} (hx : x ∈ D.chart.source) :
    x ∈ sublevelSet D.modifiedFunction (f p - ε) ↔
      -sumSqBelow D.index (D.chart x) + sumSqFrom D.index (D.chart x) - D.bump (sumSqBelow D.index (D.chart x) + 2 * sumSqFrom D.index (D.chart x)) ≤ -ε := by
  rw [mem_sublevelSet, D.modifiedFunction_eq_of_mem_source hx]
  unfold chartEllipsoidForm ellipsoidForm
  constructor <;> intro h <;> linarith

end CriticalPassageData

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
