import MonopoleEquations.PhaseTransitionEnergy.UniformGeometryBounds
import MonopoleEquations.ConnectionsAndCurvature.WedgeProductComplexForms
import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace ScalarCurvatureBounds

theorem scalarCurvature_congr {e e' : Frame} {x : RealFourSpace} (h : e =ᶠ[𝓝 x] e') : e.scalarCurvature x = e'.scalarCurvature x := by
  have hl : ∀ᶠ y in 𝓝 x, ∀ i j m : Fin 4, e.connectionCoeff i j m y = e'.connectionCoeff i j m y := by
    simp only [Filter.eventually_all]
    exact fun i j m => Frame.connectionCoeff_eventuallyEq h i j m
  have hlc : e.torsionFreeMetricConnection =ᶠ[𝓝 x] e'.torsionFreeMetricConnection := by
    filter_upwards [hl] with y hy
    funext i
    simp only [Frame.torsionFreeMetricConnection, Connection.cotangentTensor, hy]
  have hc := (curvature_congr h hlc).eq_of_nhds
  simp only [Frame.scalarCurvature, Frame.contractedCurvature, Frame.curvatureTensor, hc]

theorem abs_scalarCurvature_le (e : Frame) (x : RealFourSpace) (C : ℝ) (h : ∀ i j k l, |e.curvatureTensor x i j k l| ≤ C) :
    |e.scalarCurvature x| ≤ 16 * C := by
  unfold Frame.scalarCurvature Frame.contractedCurvature
  calc |∑ j, ∑ i, e.curvatureTensor x i j j i| ≤ ∑ j : Fin 4, ∑ i : Fin 4, |e.curvatureTensor x i j j i| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 4, ∑ i : Fin 4, C :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => h _ _ _ _
    _ = 16 * C := by simp; ring

theorem covariantDeriv_smul (e : Frame) (c : ℝ) (f : RealFourSpace → ℝ) :
    covariantDeriv e (0 : Connection ℝ) (fun y => c • f y) = fun x => c • covariantDeriv e (0 : Connection ℝ) f x := by
  funext x
  ext i
  simp only [covariantDeriv, PiLp.smul_apply, covariantDerivAlong_const_smul]

theorem divCovariantDeriv_smul (e : Frame) (c : ℝ) (f : RealFourSpace → ℝ) (x : RealFourSpace) :
    divCovariantDeriv e (0 : Connection ℝ) (fun y => c • f y) x = c * divCovariantDeriv e (0 : Connection ℝ) f x := by
  have h2 : covariantDeriv e ((0 : Connection ℝ).cotangentTensor e) (fun y => c • covariantDeriv e (0 : Connection ℝ) f y) x =
      c • covariantDeriv e ((0 : Connection ℝ).cotangentTensor e) (covariantDeriv e (0 : Connection ℝ) f) x := by
    show (WithLp.toLp 2 fun i =>
        covariantDerivAlong e ((0 : Connection ℝ).cotangentTensor e) i (fun y => c • covariantDeriv e (0 : Connection ℝ) f y) x) =
      c • WithLp.toLp 2 fun i => covariantDerivAlong e ((0 : Connection ℝ).cotangentTensor e) i (covariantDeriv e (0 : Connection ℝ) f) x
    simp only [covariantDerivAlong_const_smul]
    rfl
  unfold divCovariantDeriv divergence
  rw [covariantDeriv_smul, h2]
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem div_two_eq_half_smul (g : RealFourSpace → ℝ) : (fun y => g y / 2) = fun y => (1 / 2 : ℝ) • g y := by
  funext y; simp only [smul_eq_mul]; ring

theorem abs_curvature_combination_le (S L N C : ℝ) (hS : |S| ≤ 16 * C) (hL : |L| ≤ C) (hN0 : 0 ≤ N) (hN : N ≤ C) :
    |S + 6 * (1 / 2 * L) - 6 * (1 / 2 * N) ^ 2| ≤ 16 * |C| + 3 * |C| + 2 * C ^ 2 := by
  have hC : 0 ≤ C := hN0.trans hN
  rw [abs_of_nonneg hC]
  have h1 := abs_le.1 hS
  have h2 := abs_le.1 hL
  have h3 : N ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hN0 hN 2
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg N]

end ScalarCurvatureBounds

open ScalarCurvatureBounds in
theorem scalarCurvature_conformal_bound [Fact AtlasPropertiesHold] [Fact WedgeProductIdentities] : ScalarCurvatureBoundedOfConformalRescaling := by
  intro C
  refine ⟨Real.exp |C| * (16 * |C| + 3 * |C| + 2 * C ^ 2) + 1, by positivity, ?_⟩
  intro X _ _ _ _ _ r s V _ _ P 𝒜 B M M' f hf hB hconf a x hx
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hgs : ContDiffOn ℝ ∞ (fun y => 𝒜.localize f a y / 2) (𝒜.chartTarget a) := (hA.isSmooth_localize hf a).div_const 2
  have heq : M'.frame a =ᶠ[𝓝 x] (M.frame a).conformalRescale (fun y => Real.exp (𝒜.localize f a y / 2)) :=
    Filter.eventuallyEq_of_mem ((hA.isOpen_chartTarget a).mem_nhds hx) fun y hy => hconf a y hy
  have hv : |𝒜.localize f a x| ≤ C := hB.abs_le _
  have hC : 0 ≤ C := (abs_nonneg _).trans hv
  have hE : Real.exp (2 * (𝒜.localize f a x / 2)) ≤ Real.exp |C| := by
    refine Real.exp_le_exp.2 ?_
    rw [abs_of_nonneg hC]; linarith [(abs_le.1 hv).2]
  rw [scalarCurvature_congr heq, (Fact.out (p := WedgeProductIdentities)).scalarCurvature_conformalRescale_exp (M.frame_isSmoothOn a) hgs x hx, div_two_eq_half_smul,
    divCovariantDeriv_smul, covariantDeriv_smul, norm_smul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hin := abs_curvature_combination_le _ _ _ C (abs_scalarCurvature_le _ x C (hB.abs_curvatureTensor_le a x hx)) (hB.abs_traceSecondCovariantDeriv_le a x hx)
    (norm_nonneg _) (hB.norm_covariantDeriv_le a x hx)
  have hh : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [hh]
  have := mul_le_mul hE hin (abs_nonneg _) (Real.exp_pos _).le
  linarith

instance instFactScalarCurvatureConformalChange [Fact AtlasPropertiesHold] [Fact WedgeProductIdentities] : Fact ScalarCurvatureBoundedOfConformalRescaling :=
  ⟨scalarCurvature_conformal_bound⟩

end MonopoleEquations
