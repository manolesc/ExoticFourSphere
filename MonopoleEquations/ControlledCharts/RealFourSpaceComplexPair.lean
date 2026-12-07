import MonopoleEquations.ControlledCharts.ControlledChartEstimates
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.ExpChartDerivBounds
open MonopoleEquations.BubbleGluing

def realFourSpaceToComplexPairCLM : RealFourSpace →L[ℝ] ℂ × ℂ := LinearMap.toContinuousLinearMap
  { toFun := realFourSpaceToComplexPair
    map_add' := fun x y => by refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp [realFourSpaceToComplexPair]
    map_smul' := fun c x => by refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp [realFourSpaceToComplexPair] }

theorem realFourSpaceToComplexPairCLM_apply (x : RealFourSpace) : realFourSpaceToComplexPairCLM x = realFourSpaceToComplexPair x := rfl

theorem norm_complex_mk_eq_sqrt (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ = √(a ^ 2 + b ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_mk]; congr 1; ring

theorem norm_realFourSpace_eq_sqrt (x : RealFourSpace) : ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]

theorem norm_fst_realFourSpaceToComplexPair_le (x : RealFourSpace) : ‖(realFourSpaceToComplexPair x).1‖ ≤ ‖x‖ := by
  rw [show (realFourSpaceToComplexPair x).1 = ⟨x 0, x 1⟩ from rfl, norm_complex_mk_eq_sqrt, norm_realFourSpace_eq_sqrt]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)])

theorem norm_snd_realFourSpaceToComplexPair_le (x : RealFourSpace) : ‖(realFourSpaceToComplexPair x).2‖ ≤ ‖x‖ := by
  rw [show (realFourSpaceToComplexPair x).2 = ⟨x 2, x 3⟩ from rfl, norm_complex_mk_eq_sqrt, norm_realFourSpace_eq_sqrt]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])

theorem re_fst_realFourSpaceToComplexPair_le_norm (x : RealFourSpace) : (realFourSpaceToComplexPair x).1.re ≤ ‖x‖ :=
  (Complex.re_le_norm _).trans (norm_fst_realFourSpaceToComplexPair_le x)

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem isSmoothNear_comp_smul {f : RealFourSpace → A} {c : ℝ} {ξ : RealFourSpace} (h : IsSmoothNear f (c • ξ)) : IsSmoothNear (fun ξ => f (c • ξ)) ξ := by
  have ht : Tendsto (fun ξ : RealFourSpace => c • ξ) (𝓝 ξ) (𝓝 (c • ξ)) := (continuous_const_smul c).tendsto ξ
  filter_upwards [ht.eventually h] with y hy
  exact hy.comp y (contDiff_const_smul c).contDiffAt

theorem norm_iteratedFDeriv_comp_smul_le (f : RealFourSpace → A) {c : ℝ} (hc : 0 < c) (ξ : RealFourSpace) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun ξ => f (c • ξ)) ξ‖ ≤ c ^ j * ‖iteratedFDeriv ℝ j f (c • ξ)‖ := by
  let g : RealFourSpace ≃L[ℝ] RealFourSpace := (LinearEquiv.smulOfNeZero ℝ RealFourSpace c hc.ne').toContinuousLinearEquiv
  have hg : ∀ x, g x = c • x := fun x => by simp [g]
  have h := g.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (g ξ)) j
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  have e : (fun ξ => f (c • ξ)) = f ∘ g := by funext x; simp [hg]
  have hn : ‖(g : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ c := ContinuousLinearMap.opNorm_le_bound _ hc.le fun x => by
    rw [ContinuousLinearEquiv.coe_coe, hg, norm_smul, Real.norm_of_nonneg hc.le]
  rw [e, h, ← hg ξ]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  gcongr
end
end MonopoleEquations.ExpChartDerivBounds
