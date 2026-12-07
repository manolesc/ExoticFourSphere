import MonopoleEquations.ExponentialDecay.PerturbationEquivariance
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PolynomialPerturbationJets
open PlanarFieldEquations

def equationGaugeComponent (a : Fin 3) : EquationSpace →L[ℝ] GaugeAlgebra := piLpProj GaugeAlgebra a ∘L orthogonalSumFst (SelfDualTensor GaugeAlgebra) MatterSpace
def equationMatterComponent : EquationSpace →L[ℝ] MatterSpace := orthogonalSumSnd (SelfDualTensor GaugeAlgebra) MatterSpace
def evalPolynomial (p : BoundedPolynomialMap × MatterSpace) : EquationSpace := p.1.eval p.2
def smulPolynomialProdMap (e : ℂ → BoundedPolynomialMap) (c : ℝ) (p : RealFourSpace × MatterSpace) : BoundedPolynomialMap × MatterSpace := (c • e (planeComplexCoord p.1), p.2)

theorem eval_smul (c : ℝ) (q : BoundedPolynomialMap) (v : MatterSpace) : (c • q).eval v = c • q.eval v := by
  simp [BoundedPolynomialMap.eval, Finset.smul_sum]

theorem curvaturePerturbation_eq_comp (e : ℂ → BoundedPolynomialMap) (b : ℝ) (hb : b ≠ 0) (a : Fin 3) :
    curvaturePerturbation e a = (b • equationGaugeComponent a) ∘ (evalPolynomial ∘ smulPolynomialProdMap e b⁻¹) := by
  funext p
  simp only [Function.comp_apply, evalPolynomial, smulPolynomialProdMap, eval_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply, map_smul,
    smul_smul, mul_inv_cancel₀ hb, inv_mul_cancel₀ hb, one_smul]
  rfl

theorem matterPerturbation_eq_comp (e : ℂ → BoundedPolynomialMap) (b : ℝ) (hb : b ≠ 0) : matterPerturbation e = (b • equationMatterComponent) ∘ (evalPolynomial ∘ smulPolynomialProdMap e b⁻¹) := by
  funext p
  simp only [Function.comp_apply, evalPolynomial, smulPolynomialProdMap, eval_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply, map_smul,
    smul_smul, mul_inv_cancel₀ hb, inv_mul_cancel₀ hb, one_smul]
  rfl

def complexCoordFstL : RealFourSpace × MatterSpace →L[ℝ] ℂ := complexCoordL.comp (ContinuousLinearMap.fst ℝ RealFourSpace MatterSpace)

theorem complexCoordFstL_apply (p : RealFourSpace × MatterSpace) : complexCoordFstL p = planeComplexCoord p.1 := rfl

def complexCoordBallProd (z₀ : ℂ) : Set (RealFourSpace × MatterSpace) := (planeComplexCoord ⁻¹' ball z₀ 5) ×ˢ (Set.univ : Set MatterSpace)

theorem preimage_complexCoordFstL_ball (z₀ : ℂ) : complexCoordFstL ⁻¹' ball z₀ 5 = complexCoordBallProd z₀ := by
  ext p; simp [complexCoordFstL, complexCoordBallProd]

theorem isOpen_complexCoordBallProd (z₀ : ℂ) : IsOpen (complexCoordBallProd z₀) := by
  rw [← preimage_complexCoordFstL_ball]; exact isOpen_ball.preimage complexCoordFstL.continuous

theorem norm_complexCoordFstL_le_one : ‖complexCoordFstL‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul, complexCoordFstL_apply]; exact (norm_complexCoord_le _).trans (norm_fst_le p)

theorem norm_snd_le_one : ‖ContinuousLinearMap.snd ℝ RealFourSpace MatterSpace‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul]; exact norm_snd_le p

theorem norm_iteratedFDeriv_clm_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) (i : ℕ) (hi : 1 ≤ i) (x : E) :
    ‖iteratedFDeriv ℝ i L x‖ ≤ ‖L‖ := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have : fderiv ℝ L = fun _ => L := funext fun y => L.fderiv
  rw [this]
  rcases n with _ | n
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]; simp

theorem contDiff_evalPolynomial [Fact FrameChangeActionProperties] : ContDiff ℝ ∞ evalPolynomial := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hB, _, _, _⟩ :=
    (Fact.out : FrameChangeActionProperties)
  exact hB

theorem exists_norm_iteratedFDeriv_evalPolynomial_le [Fact FrameChangeActionProperties] (K : ℝ) : ∃ MB : ℝ, 0 ≤ MB ∧ ∀ i ≤ 6, ∀ (q : BoundedPolynomialMap) (v : MatterSpace),
    ‖q‖ ≤ 1 → ‖v‖ ≤ K → ‖iteratedFDeriv ℝ i evalPolynomial (q, v)‖ ≤ MB := by
  have hcont : Continuous fun p => ∑ i ∈ Finset.range 7, ‖iteratedFDeriv ℝ i evalPolynomial p‖ :=
    continuous_finsetSum _ fun i _ =>
      (contDiff_evalPolynomial.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : BoundedPolynomialMap × MatterSpace) (max 1 K)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun i hi q v hq hv => ?_⟩
  have hp : (q, v) ∈ closedBall (0 : BoundedPolynomialMap × MatterSpace) (max 1 K) := by
    rw [mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le_max hq hv
  have h1 := hM _ hp
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h1
  exact ((Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i evalPolynomial (q, v)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))).trans h1).trans (le_max_left _ _)

end PolynomialPerturbationJets
end MonopoleEquations
