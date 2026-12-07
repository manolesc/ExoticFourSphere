import MonopoleEquations.CollarDepthCharts.BubbleGluingConstructions
import MonopoleEquations.GeometricFamilyAssembly.NeckRegionVolume
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

def neckPotential (A m : ℝ) (x : RealFourSpace) : ℝ := pantsLogDensity (realFourSpaceToComplexPair x).2 - 2 * Real.log (Real.sin (π * (A - x 0) / m))
def neckSlabRegion (A m : ℝ) : Set RealFourSpace := {u | 0 < A - u 0 ∧ A - u 0 < m ∧ |u 2| < 1 / 5 ∧ 4 / 5 < u 3 ∧ u 3 < 6 / 5}
def NeckPotentialBounds : Prop := ∀ A m : ℝ, IsOpen (neckSlabRegion A m) ∧ ∀ u ∈ neckSlabRegion A m,
  IsSmoothNear (neckPotential A m) u ∧ complexSecondDeriv (neckPotential A m) u ∈ posDefComplexLinearOperators ∧
  min (A - u 0) (m - (A - u 0)) * ‖(potentialFrame (neckPotential A m)).coframe u (EuclideanSpace.single 0 1)‖ ≤ 2 ∧
  1 ≤ 10 * min (A - u 0) (m - (A - u 0)) ^ 2 * (potentialFrame (neckPotential A m)).volumeDensity u

namespace NeckPotential
def logSineProfile (A m s : ℝ) : ℝ := Real.log (Real.sin (π * (A - s) / m))
theorem sin_pi_mul_sub_div_pos {A m s : ℝ} (h0 : 0 < A - s) (h1 : A - s < m) : 0 < Real.sin (π * (A - s) / m) := by
  have hm : 0 < m := by linarith
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hm]; nlinarith [Real.pi_pos]
theorem eventually_nhds_sub_mem_Ioo {A m s : ℝ} (h0 : 0 < A - s) (h1 : A - s < m) : ∀ᶠ t in 𝓝 s, 0 < A - t ∧ A - t < m :=
  (continuousAt_const.eventually_lt (by fun_prop) h0).and (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const h1)
theorem isSmoothNear_logSineProfile {A m s : ℝ} (h0 : 0 < A - s) (h1 : A - s < m) : IsSmoothNear (logSineProfile A m) s :=
  (eventually_nhds_sub_mem_Ioo h0 h1).mono fun t ht => ContDiffAt.log (by fun_prop) (sin_pi_mul_sub_div_pos ht.1 ht.2).ne'
theorem hasDerivAt_pi_mul_sub_div (A m s : ℝ) : HasDerivAt (fun s => π * (A - s) / m) (-(π / m)) s := by
  have := (((hasDerivAt_id s).const_sub A).const_mul π).div_const m
  exact this.congr_deriv (by ring)
theorem deriv_deriv_logSineProfile {A m s : ℝ} (h0 : 0 < A - s) (h1 : A - s < m) :
    deriv (deriv (logSineProfile A m)) s = -((π / m) ^ 2 / Real.sin (π * (A - s) / m) ^ 2) := by
  have e : deriv (logSineProfile A m) =ᶠ[𝓝 s] fun t => Real.cos (π * (A - t) / m) * -(π / m) / Real.sin (π * (A - t) / m) :=
    (eventually_nhds_sub_mem_Ioo h0 h1).mono fun t ht => ((hasDerivAt_pi_mul_sub_div A m t).sin.log (sin_pi_mul_sub_div_pos ht.1 ht.2).ne').deriv
  have hs := (sin_pi_mul_sub_div_pos h0 h1).ne'
  have d : HasDerivAt (fun t => Real.cos (π * (A - t) / m) * -(π / m) / Real.sin (π * (A - t) / m)) _ s :=
    ((hasDerivAt_pi_mul_sub_div A m s).cos.mul_const _).div (hasDerivAt_pi_mul_sub_div A m s).sin hs
  rw [e.deriv_eq, d.deriv]
  have := Real.sin_sq_add_cos_sq (π * (A - s) / m)
  rw [div_eq_iff (pow_ne_zero 2 hs), neg_mul ((π / m) ^ 2 / _), div_mul_cancel₀ _ (pow_ne_zero 2 hs)]
  linear_combination (-(π / m) ^ 2) * this
theorem one_le_min_mul_div_sin_and_le_two {a m : ℝ} (h0 : 0 < a) (h1 : a < m) :
    1 ≤ min a (m - a) * (π / m / Real.sin (π * a / m)) ∧ min a (m - a) * (π / m / Real.sin (π * a / m)) ≤ 2 := by
  have hm : 0 < m := by linarith
  have key : ∀ b, 0 < b → b ≤ m / 2 → 1 ≤ b * (π / m / Real.sin (π * b / m)) ∧
      b * (π / m / Real.sin (π * b / m)) ≤ 2 := by
    intro b b0 b1
    have p0 : 0 < π * b / m := by positivity
    have p1 : π * b / m ≤ π / 2 := by rw [div_le_iff₀ hm]; nlinarith [Real.pi_pos]
    have s0 : 0 < Real.sin (π * b / m) := Real.sin_pos_of_pos_of_lt_pi p0 (by linarith [Real.pi_pos])
    have e : b * (π / m / Real.sin (π * b / m)) = π * b / m / Real.sin (π * b / m) := by field_simp
    rw [e, le_div_iff₀ s0, div_le_iff₀ s0]
    refine ⟨by linarith [Real.sin_le p0.le], ?_⟩
    have j := Real.mul_le_sin p0.le p1
    have : 2 / π * (π * b / m) = 2 * (b / m) := by field_simp
    rw [this] at j
    have : π * b / m = π * (b / m) := by ring
    have bm : 0 < b / m := by positivity
    nlinarith [Real.pi_lt_four]
  rcases le_total a (m - a) with h | h
  · rw [min_eq_left h]; exact key a h0 (by linarith)
  · rw [min_eq_right h]
    have e : Real.sin (π * a / m) = Real.sin (π * (m - a) / m) := by
      rw [← Real.sin_pi_sub]; congr 1; field_simp
    rw [e]; exact key _ (by linarith) (by linarith)

theorem isSmoothNear_and_inner_complexSecondDeriv_neckPotential [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact OrthogonalComplexStructureFacts] {A m : ℝ} {u : RealFourSpace} (hu : u ∈ neckSlabRegion A m) :
    IsSmoothNear (neckPotential A m) u ∧ ∀ v : RealFourSpace, ⟪complexSecondDeriv (neckPotential A m) u v, v⟫ =
      (π / m / Real.sin (π * (A - u 0) / m)) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) +
      6 / (1 + ‖(realFourSpaceToComplexPair u).2‖ ^ 2 + ‖(realFourSpaceToComplexPair u).2 - 1‖ ^ 2) ^ 2 * (v 2 ^ 2 + v 3 ^ 2) := by
  have LA := (Fact.out : ComplexSecondDerivCalculus); have HA := (Fact.out : HolomorphicMapCalculus); have OA := (Fact.out : OrthogonalComplexStructureFacts)
  obtain ⟨h0, h1, -, h3, -⟩ := hu
  let h : Fin 3 → ℂ × ℂ → ℂ := ![fun _ => 1, fun z => z.2, fun z => z.2 - 1]
  have ha : ∀ i, AnalyticAt ℂ (h i) (realFourSpaceToComplexPair u) := fun i => by
    fin_cases i
    · exact analyticAt_const
    · exact analyticAt_snd
    · exact analyticAt_snd.sub analyticAt_const
  obtain ⟨s1, q1⟩ := HA.inner_complexSecondDeriv_log_sum_sq ha ⟨0, by simp [h]⟩
  have w0 : (realFourSpaceToComplexPair u).2 * ((realFourSpaceToComplexPair u).2 - 1) ≠ 0 := by
    refine mul_ne_zero (fun e => ?_) fun e => ?_
    · have := congrArg Complex.im e; simp [realFourSpaceToComplexPair] at this; linarith
    · have := congrArg Complex.im e; simp [realFourSpaceToComplexPair] at this; linarith
  obtain ⟨s2, q2⟩ := (HA.complexSecondDeriv_of_analyticAt (h := fun z => z.2 * (z.2 - 1)) (x := u)
    (analyticAt_snd.mul (analyticAt_snd.sub analyticAt_const))).2.2.2.1 w0
  have s0 : IsSmoothNear (fun y : RealFourSpace => y 0) u := Eventually.of_forall fun y => (piLpProj ℝ (0 : Fin 4)).contDiff.contDiffAt
  have s3 : IsSmoothNear (logSineProfile A m ∘ fun y : RealFourSpace => y 0) u :=
    ((piLpProj ℝ (0 : Fin 4)).continuous.continuousAt.eventually (isSmoothNear_logSineProfile h0 h1)).mono fun y hy =>
      hy.comp y (piLpProj ℝ (0 : Fin 4)).contDiff.contDiffAt
  have sc : IsSmoothNear (fun y : RealFourSpace => -Real.log 2 + (0 : RealFourSpace →L[ℝ] ℝ) y) u := Eventually.of_forall fun y => by fun_prop
  have m2 : ∀ {f : RealFourSpace → ℝ}, IsSmoothNear f u → IsSmoothNear (fun y => 2 * f y) u := fun hf => hf.mono fun y hy => contDiffAt_const.mul hy
  have e : neckPotential A m = fun y => (((-Real.log 2 + (0 : RealFourSpace →L[ℝ] ℝ) y) + Real.log (∑ i, ‖h i (realFourSpaceToComplexPair y)‖ ^ 2)) -
      2 * Real.log ‖(realFourSpaceToComplexPair y).2 * ((realFourSpaceToComplexPair y).2 - 1)‖) - 2 * (logSineProfile A m ∘ fun y : RealFourSpace => y 0) y := by
    funext y
    have : (0 : ℝ) < 1 + ‖(realFourSpaceToComplexPair y).2‖ ^ 2 + ‖(realFourSpaceToComplexPair y).2 - 1‖ ^ 2 := by positivity
    simp only [neckPotential, pantsLogDensity, logNorm, logSineProfile, h, Fin.sum_univ_three, Function.comp]
    rw [Real.log_div this.ne' two_ne_zero]
    simp; ring
  have sa : IsSmoothNear (fun y => (-Real.log 2 + (0 : RealFourSpace →L[ℝ] ℝ) y) + Real.log (∑ i, ‖h i (realFourSpaceToComplexPair y)‖ ^ 2)) u :=
    (sc.and s1).mono fun y hy => hy.1.add hy.2
  have sb := (sa.and (m2 s2)).mono fun y hy => hy.1.sub hy.2
  rw [e]
  refine ⟨(sb.and (m2 s3)).mono fun y hy => hy.1.sub hy.2, fun v => ?_⟩
  have l0 : complexSecondDeriv (fun y : RealFourSpace => y 0) u = 0 := by simpa using LA.complexSecondDeriv_const_add_linear 0 (piLpProj ℝ (0 : Fin 4)) u
  have f0 : fderiv ℝ (fun y : RealFourSpace => y 0) u = piLpProj ℝ (0 : Fin 4) := (piLpProj ℝ (0 : Fin 4)).fderiv
  have J0 : complexStructure v 0 = -v 1 := by
    have : v = complexPairToRealFourSpace (realFourSpaceToComplexPair v) := by ext i; fin_cases i <;> simp [complexPairToRealFourSpace, realFourSpaceToComplexPair]
    rw [this, OA.complexStructure_complexPairToRealFourSpace]; simp [complexPairToRealFourSpace, realFourSpaceToComplexPair]
  rw [(LA.complexSecondDeriv_add_sub sb (m2 s3)).2, (LA.complexSecondDeriv_add_sub sa (m2 s2)).2, (LA.complexSecondDeriv_add_sub sc s1).1, LA.complexSecondDeriv_const_add_linear, LA.complexSecondDeriv_const_mul 2 s2, q2, LA.complexSecondDeriv_const_mul 2 s3,
    LA.complexSecondDeriv_comp s0 (isSmoothNear_logSineProfile h0 h1), l0, f0, deriv_deriv_logSineProfile h0 h1]
  simp only [zero_add, smul_zero, sub_zero, sub_apply, smul_apply,
    inner_sub_left, real_inner_smul_left, q1, LA.inner_complexSymmProduct_apply, piLpProj_apply, J0]
  have d1 : fderiv ℂ (fun z : ℂ × ℂ => z.2) (realFourSpaceToComplexPair u) (realFourSpaceToComplexPair v) = (realFourSpaceToComplexPair v).2 := by rw [fderiv_snd]; rfl
  have d2 : fderiv ℂ (fun z : ℂ × ℂ => z.2 - 1) (realFourSpaceToComplexPair u) (realFourSpaceToComplexPair v) = (realFourSpaceToComplexPair v).2 := by rw [fderiv_sub_const, fderiv_snd]; rfl
  have n2 : ‖(realFourSpaceToComplexPair v).2‖ ^ 2 = v 2 ^ 2 + v 3 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [realFourSpaceToComplexPair]; ring
  have x1 : (realFourSpaceToComplexPair u).2 * (realFourSpaceToComplexPair v).2 - ((realFourSpaceToComplexPair u).2 - 1) * (realFourSpaceToComplexPair v).2 = (realFourSpaceToComplexPair v).2 := by ring
  have x2 : ((realFourSpaceToComplexPair u).2 - 1) * (realFourSpaceToComplexPair v).2 - (realFourSpaceToComplexPair u).2 * (realFourSpaceToComplexPair v).2 = -(realFourSpaceToComplexPair v).2 := by ring
  simp [h, Fin.sum_univ_three, d1, d2, x1, x2, n2]
  ring
end NeckPotential

open NeckPotential NeckRegionVolume in
theorem neckPotential_bounds [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact OrthogonalComplexStructureFacts] [Fact InverseSqrtProperties] [Fact FrameOfMetricCalculus] : NeckPotentialBounds := by
  intro A m
  have c : ∀ i, Continuous fun u : RealFourSpace => u i := fun i => by fun_prop
  refine ⟨(isOpen_lt continuous_const (continuous_const.sub (c 0))).inter
    ((isOpen_lt (continuous_const.sub (c 0)) continuous_const).inter ((isOpen_lt (c 2).abs continuous_const).inter
      ((isOpen_lt continuous_const (c 3)).inter (isOpen_lt (c 3) continuous_const)))), fun u hu => ?_⟩
  obtain ⟨sm, q⟩ := isSmoothNear_and_inner_complexSecondDeriv_neckPotential hu
  obtain ⟨sy, cm⟩ := (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_selfAdjoint_complexLinear sm
  obtain ⟨h0, h1, h2, h3, h4⟩ := hu
  obtain ⟨c1, c2⟩ := one_le_min_mul_div_sin_and_le_two h0 h1
  have mn : 0 < min (A - u 0) (m - (A - u 0)) := lt_min h0 (by linarith)
  generalize min (A - u 0) (m - (A - u 0)) = n at c1 c2 mn ⊢
  generalize π / m / Real.sin (π * (A - u 0) / m) = k at c1 c2 q
  have k0 : 0 < k := by by_contra hk; push Not at hk; nlinarith
  have N1 : 1 + ‖(realFourSpaceToComplexPair u).2‖ ^ 2 + ‖(realFourSpaceToComplexPair u).2 - 1‖ ^ 2 ≤ 6 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [realFourSpaceToComplexPair]; rw [abs_lt] at h2; nlinarith
  have N0 : 0 < 1 + ‖(realFourSpaceToComplexPair u).2‖ ^ 2 + ‖(realFourSpaceToComplexPair u).2 - 1‖ ^ 2 := by positivity
  have g1 : 1 / 6 ≤ 6 / (1 + ‖(realFourSpaceToComplexPair u).2‖ ^ 2 + ‖(realFourSpaceToComplexPair u).2 - 1‖ ^ 2) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  generalize 6 / (1 + ‖(realFourSpaceToComplexPair u).2‖ ^ 2 + ‖(realFourSpaceToComplexPair u).2 - 1‖ ^ 2) ^ 2 = g at g1 q
  have g0 : 0 < g := by linarith
  have eq : complexSecondDeriv (neckPotential A m) u = diagonalCLM ![k ^ 2, k ^ 2, g, g] := by
    have s1 : (↑(complexSecondDeriv (neckPotential A m) u - diagonalCLM ![k ^ 2, k ^ 2, g, g]) : RealFourSpace →ₗ[ℝ] RealFourSpace).IsSymmetric := by
      intro v w
      simp only [ContinuousLinearMap.coe_coe, sub_apply, inner_sub_left, inner_sub_right, sy]
      simp [diagonalCLM, PiLp.inner_apply, Fin.sum_univ_four]; ring
    have := s1.inner_map_self_eq_zero.mp fun v => by
      simp only [ContinuousLinearMap.coe_coe, sub_apply, inner_sub_left, q]
      simp [diagonalCLM, PiLp.inner_apply, Fin.sum_univ_four]; ring
    exact sub_eq_zero.mp (ContinuousLinearMap.coe_injective this)
  have pos : complexSecondDeriv (neckPotential A m) u ∈ posDefOperators := ((Fact.out : InverseSqrtProperties).invSqrt_diagonal ![k ^ 2, k ^ 2, g, g]
    (fun i => by fin_cases i <;> simp <;> positivity) _ fun v i => by rw [eq]; simp [diagonalCLM]).1
  obtain ⟨-, i1, i2⟩ := (Fact.out : FrameOfMetricCalculus).isInvertible_frameOfMetric (θ := fun _ => 1) (H := complexSecondDeriv (neckPotential A m)) (x := u)
    ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩ pos
  rw [← (Fact.out : FrameOfMetricCalculus).potentialFrame_eq_frameOfMetric] at i1 i2
  refine ⟨sm, ⟨pos, cm⟩, ?_, ?_⟩
  · have : ‖(potentialFrame (neckPotential A m)).coframe u (EuclideanSpace.single 0 1)‖ = k := by
      rw [← sq_eq_sq₀ (norm_nonneg _) k0.le, ← real_inner_self_eq_norm_sq, i1]
      simp [q]
    rw [this]; exact c2
  · rw [i2, eq, det_diagonalCLM, Fin.prod_univ_four]
    have : √(k ^ 2 * k ^ 2 * g * g) = k ^ 2 * g := by
      rw [show k ^ 2 * k ^ 2 * g * g = (k ^ 2 * g) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    simp [this, ContinuousLinearMap.det]
    nlinarith [mul_le_mul c1 c1 zero_le_one (by linarith), sq_nonneg (n * k)]
end MonopoleEquations.BubbleGluing
