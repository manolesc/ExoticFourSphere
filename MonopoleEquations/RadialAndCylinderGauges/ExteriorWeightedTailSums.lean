import MonopoleEquations.RadialAndCylinderGauges.ExteriorCoshWeightedIntegrability
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace ExteriorWeightedDerivBounds
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma exists_sq_iteratedFDerivNorm_le_sum_integral_ball [Fact DiscSupInterpolationBounds] (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] :
    ∃ K, 0 ≤ K ∧ ∀ (z₀ : ℂ) (f : ℂ → A) (j : ℕ), ContDiffOn ℝ ∞ f (ball z₀ (1 / 4)) →
      (∀ i ≤ j + 2, IntegrableOn (fun z => iteratedFDerivNorm i f z ^ 2) (ball z₀ (1 / 4))) →
      iteratedFDerivNorm j f z₀ ^ 2 ≤ K * ∑ i ∈ Finset.range 3, ∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + i) f z ^ 2 := by
  obtain ⟨C, hC⟩ := (Fact.out : DiscSupInterpolationBounds).1
  let L : A →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ A)) := (toEuclidean (E := A) : _)
  let L' : EuclideanSpace ℝ (Fin (Module.finrank ℝ A)) →L[ℝ] A := ((toEuclidean (E := A)).symm : _)
  refine ⟨‖L'‖ ^ 2 * |C| * ‖L‖ ^ 2, by positivity, fun z₀ f j hf hi => ?_⟩
  have hU : IsOpen (ball z₀ (1 / 4)) := isOpen_ball
  have hz₀ : z₀ ∈ ball z₀ (1 / 4) := mem_ball_self (by norm_num)
  set g : ℂ → EuclideanSpace ℝ (Fin (Module.finrank ℝ A)) := fun x => L (f x) with hgdef
  have hg : ContDiffOn ℝ ∞ g (ball z₀ (1 / 4)) := contDiffOn_clm_comp hf L
  have hfg : f = fun x => L' (g x) := by funext x; simp [g, L, L']
  have bnd : ∀ i, ∀ z ∈ ball z₀ (1 / 4), iteratedFDerivNorm i g z ^ 2 ≤ ‖L‖ ^ 2 * iteratedFDerivNorm i f z ^ 2 := fun i z hz => by
    have a := iteratedFDerivNorm_clm_comp_le hU hf L hz i
    have b := iteratedFDerivNorm_nonneg i g z
    calc iteratedFDerivNorm i g z ^ 2 ≤ (‖L‖ * iteratedFDerivNorm i f z) ^ 2 := pow_le_pow_left₀ b a 2
      _ = _ := by ring
  have gi : ∀ i ≤ j + 2, IntegrableOn (fun z => iteratedFDerivNorm i g z ^ 2) (ball z₀ (1 / 4)) := fun i hi' =>
    ((hi i hi').const_mul (‖L‖ ^ 2)).mono' (((continuousOn_iteratedFDerivNorm hU hg i).pow 2).aestronglyMeasurable measurableSet_ball)
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact bnd i z hz))
  have h1 := hC (EuclideanSpace ℝ (Fin (Module.finrank ℝ A))) z₀ g j hg gi
  have h2 : iteratedFDerivNorm j f z₀ ^ 2 ≤ ‖L'‖ ^ 2 * iteratedFDerivNorm j g z₀ ^ 2 := by
    have a := iteratedFDerivNorm_clm_comp_le hU hg L' hz₀ j
    have b : iteratedFDerivNorm j f z₀ = iteratedFDerivNorm j (fun x => L' (g x)) z₀ := by rw [← hfg]
    rw [b]
    calc iteratedFDerivNorm j (fun x => L' (g x)) z₀ ^ 2 ≤ (‖L'‖ * iteratedFDerivNorm j g z₀) ^ 2 :=
          pow_le_pow_left₀ (iteratedFDerivNorm_nonneg _ _ _) a 2
      _ = _ := by ring
  have h3 : ∑ i ∈ Finset.range 3, ∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + i) g z ^ 2 ≤
      ‖L‖ ^ 2 * ∑ i ∈ Finset.range 3, ∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + i) f z ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi3 => ?_
    have hi3' : j + i ≤ j + 2 := by simp at hi3; omega
    rw [← integral_const_mul]
    exact setIntegral_mono_on (gi _ hi3') ((hi _ hi3').const_mul _) measurableSet_ball (bnd (j + i))
  have hS : 0 ≤ ∑ i ∈ Finset.range 3, ∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + i) g z ^ 2 :=
    Finset.sum_nonneg fun i _ => setIntegral_nonneg measurableSet_ball fun z _ => by positivity
  have h4 := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hS)
  calc iteratedFDerivNorm j f z₀ ^ 2 ≤ ‖L'‖ ^ 2 * iteratedFDerivNorm j g z₀ ^ 2 := h2
    _ ≤ ‖L'‖ ^ 2 * (|C| * ∑ i ∈ Finset.range 3, ∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + i) g z ^ 2) := by
        gcongr
    _ ≤ ‖L'‖ ^ 2 * (|C| * (‖L‖ ^ 2 * ∑ i ∈ Finset.range 3, ∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + i) f z ^ 2)) := by
        gcongr
    _ = _ := by ring

lemma norm_bounds_of_mem_ball {z₀ z : ℂ} (h0 : 3 / 4 ≤ ‖z₀‖) (hz : z ∈ ball z₀ (1 / 4)) :
    ‖z₀‖ - 1 / 4 ≤ ‖z‖ ∧ ‖z₀‖ ≤ 2 * ‖z‖ := by
  rw [mem_ball, dist_eq_norm] at hz
  have := norm_sub_norm_le z₀ z
  rw [norm_sub_rev] at this
  constructor <;> linarith

lemma ball_subset_halfNormExterior {z₀ : ℂ} (h0 : 3 / 4 ≤ ‖z₀‖) : ball z₀ (1 / 4) ⊆ halfNormExterior := fun z hz => by
  have := (norm_bounds_of_mem_ball h0 hz).1; show (1 : ℝ) / 2 ≤ ‖z‖; linarith

lemma ball_subset_puncturedPlane {z₀ : ℂ} (h0 : 3 / 4 ≤ ‖z₀‖) : ball z₀ (1 / 4) ⊆ puncturedPlane := fun z hz =>
  mem_puncturedPlane_of_le_norm (by norm_num : (0 : ℝ) < 1 / 2) (ball_subset_halfNormExterior h0 hz)

def weightedDerivSqExterior (f : ℂ → A) (i : ℕ) : ℂ → ℝ := Set.indicator halfNormExterior (fun z => coshWeight z * iteratedFDerivNorm i f z ^ 2)

lemma weightedDerivSqExterior_nonneg (f : ℂ → A) (i : ℕ) (z : ℂ) : 0 ≤ weightedDerivSqExterior f i z :=
  Set.indicator_nonneg (fun z _ => mul_nonneg (by linarith [one_le_coshWeight z]) (sq_nonneg _)) z

lemma integrable_weightedDerivSqExterior {f : ℂ → A} (hF : AllDerivsWeightedL2AwayFromOrigin f) (i : ℕ) : Integrable (weightedDerivSqExterior f i) :=
  (integrable_indicator_iff (measurableSet_le_norm _)).2 (allDerivsWeightedL2AwayFromOrigin_iff.1 hF i)

lemma integrableOn_ball_iteratedFDerivNorm_sq {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (hF : AllDerivsWeightedL2AwayFromOrigin f) (i : ℕ) {z₀ : ℂ}
    (h0 : 3 / 4 ≤ ‖z₀‖) : IntegrableOn (fun z => iteratedFDerivNorm i f z ^ 2) (ball z₀ (1 / 4)) := by
  refine ((allDerivsWeightedL2AwayFromOrigin_iff.1 hF i).mono_set (ball_subset_halfNormExterior h0)).mono'
    ((((continuousOn_iteratedFDerivNorm isOpen_puncturedPlane hf i).pow 2).mono (ball_subset_puncturedPlane h0)).aestronglyMeasurable measurableSet_ball) ?_
  refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z _ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_coshWeight z)

lemma sq_norm_mul_integral_ball_le_integral_weightedDerivSq {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (hF : AllDerivsWeightedL2AwayFromOrigin f) (i : ℕ) {z₀ : ℂ}
    (h0 : 3 / 4 ≤ ‖z₀‖) : ‖z₀‖ ^ 2 * ∫ z in ball z₀ (1 / 4), iteratedFDerivNorm i f z ^ 2 ≤
      64 * ∫ z in {z : ℂ | ‖z₀‖ - 1 / 4 ≤ ‖z‖}, weightedDerivSqExterior f i z := by
  rw [← integral_const_mul, ← integral_const_mul]
  calc ∫ z in ball z₀ (1 / 4), ‖z₀‖ ^ 2 * iteratedFDerivNorm i f z ^ 2 ≤ ∫ z in ball z₀ (1 / 4), 64 * weightedDerivSqExterior f i z := by
        refine setIntegral_mono_on ((integrableOn_ball_iteratedFDerivNorm_sq hf hF i h0).const_mul _)
          ((integrable_weightedDerivSqExterior hF i).integrableOn.const_mul 64) measurableSet_ball fun z hz => ?_
        rw [weightedDerivSqExterior, Set.indicator_of_mem (ball_subset_halfNormExterior h0 hz)]
        have a : ‖z₀‖ ^ 2 ≤ 64 * coshWeight z := by
          nlinarith [norm_nonneg z₀, norm_sq_div_sixteen_le_coshWeight z, (norm_bounds_of_mem_ball h0 hz).2]
        have := mul_le_mul_of_nonneg_right a (sq_nonneg (iteratedFDerivNorm i f z))
        linarith
    _ ≤ ∫ z in {z : ℂ | ‖z₀‖ - 1 / 4 ≤ ‖z‖}, 64 * weightedDerivSqExterior f i z := by
        refine setIntegral_mono_set ((integrable_weightedDerivSqExterior hF i).integrableOn.const_mul 64)
          (Eventually.of_forall fun z => mul_nonneg (by norm_num) (weightedDerivSqExterior_nonneg f i z)) ?_
        exact (show ball z₀ (1 / 4) ⊆ {z : ℂ | ‖z₀‖ - 1 / 4 ≤ ‖z‖} from
          fun z hz => (norm_bounds_of_mem_ball h0 hz).1).eventuallyLE

def exteriorTailSum (f : ℂ → A) (j : ℕ) (R : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 3, ∫ z in {z : ℂ | R ≤ ‖z‖}, weightedDerivSqExterior f (j + i) z

lemma exists_sq_norm_mul_iteratedFDerivNorm_sq_le_tailSum [Fact DiscSupInterpolationBounds] [FiniteDimensional ℝ A] {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane)
    (hF : AllDerivsWeightedL2AwayFromOrigin f) : ∃ K, 0 ≤ K ∧ ∀ (j : ℕ) (z₀ : ℂ), 3 / 4 ≤ ‖z₀‖ →
      ‖z₀‖ ^ 2 * iteratedFDerivNorm j f z₀ ^ 2 ≤ K * exteriorTailSum f j (‖z₀‖ - 1 / 4) := by
  obtain ⟨K, hK0, hK⟩ := exists_sq_iteratedFDerivNorm_le_sum_integral_ball A
  refine ⟨64 * K, by positivity, fun j z₀ h0 => ?_⟩
  have h := hK z₀ f j (hf.mono (ball_subset_puncturedPlane h0)) (fun i _ => integrableOn_ball_iteratedFDerivNorm_sq hf hF i h0)
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg ‖z₀‖)
  calc ‖z₀‖ ^ 2 * iteratedFDerivNorm j f z₀ ^ 2
      ≤ ‖z₀‖ ^ 2 * (K * ∑ i ∈ Finset.range 3, ∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + i) f z ^ 2) := h'
    _ = K * ∑ i ∈ Finset.range 3, ‖z₀‖ ^ 2 * ∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + i) f z ^ 2 := by
        rw [← Finset.mul_sum]; ring
    _ ≤ K * ∑ i ∈ Finset.range 3, 64 * ∫ z in {z : ℂ | ‖z₀‖ - 1 / 4 ≤ ‖z‖}, weightedDerivSqExterior f (j + i) z := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => sq_norm_mul_integral_ball_le_integral_weightedDerivSq hf hF (j + i) h0) hK0
    _ = 64 * K * exteriorTailSum f j (‖z₀‖ - 1 / 4) := by
        rw [exteriorTailSum, ← Finset.mul_sum]; ring

lemma tendsto_exteriorTailSum_atTop_zero {f : ℂ → A} (hF : AllDerivsWeightedL2AwayFromOrigin f) (j : ℕ) : Tendsto (exteriorTailSum f j) atTop (𝓝 0) := by
  have : Tendsto (fun R => ∑ i ∈ Finset.range 3, ∫ z in {z : ℂ | R ≤ ‖z‖}, weightedDerivSqExterior f (j + i) z) atTop
      (𝓝 (∑ i ∈ Finset.range 3, (0 : ℝ))) :=
    tendsto_finsetSum _ fun i _ => tendsto_setIntegral_norm_ge_zero (integrable_weightedDerivSqExterior hF (j + i))
  show Tendsto (fun R => ∑ i ∈ Finset.range 3, ∫ z in {z : ℂ | R ≤ ‖z‖}, weightedDerivSqExterior f (j + i) z) atTop (𝓝 0)
  simpa using this

lemma exteriorTailSum_le_sum_integral {f : ℂ → A} (hF : AllDerivsWeightedL2AwayFromOrigin f) (j : ℕ) (R : ℝ) :
    exteriorTailSum f j R ≤ ∑ i ∈ Finset.range 3, ∫ z, weightedDerivSqExterior f (j + i) z :=
  Finset.sum_le_sum fun _ _ => setIntegral_le_integral (integrable_weightedDerivSqExterior hF _)
    (Eventually.of_forall fun z => weightedDerivSqExterior_nonneg f _ z)

end ExteriorWeightedDerivBounds
end MonopoleEquations
