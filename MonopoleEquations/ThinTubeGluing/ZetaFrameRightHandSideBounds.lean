import MonopoleEquations.ThinTubeGluing.SeedOrbitDistance
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace RotatedNonlinearity
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable [hA : Fact FrameChangeActionProperties] [hM : Fact BranchedCoverMetricProperties]

theorem contDiff_rhsFromZetaFrame {R₁ R₂ : ℝ} {N : ℂ → MatterSpace → EquationSpace} (hR : 0 < R₁) (hN : AnnularEquivariantPerturbation R₁ R₂ N) :
    ContDiff ℝ ∞ (fun p : RealFourSpace × MatterSpace => rhsFromZetaFrame N p.1 p.2) := by
  rw [rhsFromZetaFrame_uncurry_eq_comp]; exact (contDiff_uPlaneRightHandSide hR hN).comp complexCoordProdMap.contDiff

theorem rhsFromZetaFrame_ofCoords (N : ℂ → MatterSpace → EquationSpace) (x : RealFourSpace) (δ μ : ℝ) : rhsFromZetaFrame N (ofCoords (planeComplexCoord x) δ μ) = rhsFromZetaFrame N x := by
  funext v; rw [rhsFromZetaFrame_eq_rotatedNonlinearity, rhsFromZetaFrame_eq_rotatedNonlinearity, complexCoord_ofCoords]

theorem rhsFromZetaFrame_eq_zero_of_outside_support {R₁ R₂ : ℝ} {N : ℂ → MatterSpace → EquationSpace} (hN : AnnularEquivariantPerturbation R₁ R₂ N) (x : RealFourSpace) (v : MatterSpace)
    (h : threeHalvesRadius x ≤ R₁ ∨ R₂ ≤ threeHalvesRadius x ∨ 10 ≤ ‖v‖) : rhsFromZetaFrame N x v = 0 := by
  rw [rhsFromZetaFrame_eq_uPlaneRightHandSide]; exact uPlaneRightHandSide_eq_zero_of_norm hN _ _ h

theorem rhsFromZetaFrame_groupAction {R₁ R₂ : ℝ} {N : ℂ → MatterSpace → EquationSpace} (hN : AnnularEquivariantPerturbation R₁ R₂ N) (x : RealFourSpace) {g : GaugeAmbientAlgebra 2 2}
    (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    rhsFromZetaFrame N x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction ((1 : ℍ), (1 : ℍ), g) (rhsFromZetaFrame N x v) := by
  rw [rhsFromZetaFrame_eq_rotatedNonlinearity, rhsFromZetaFrame_eq_rotatedNonlinearity, rotatedNonlinearity_groupAction hN _ _ hg]

theorem rhsFromZetaFrame_translation (N : ℂ → MatterSpace → EquationSpace) (L : DeckLattice) (x : RealFourSpace) (v : MatterSpace) : rhsFromZetaFrame N (L.translation x) v = rhsFromZetaFrame N x v := by
  rw [rhsFromZetaFrame_eq_rotatedNonlinearity, rhsFromZetaFrame_eq_rotatedNonlinearity, complexCoord_translation]

theorem isTubeBackground_add_rhsFromZetaFrame {R₁ R₂ : ℝ} {N : ℂ → MatterSpace → EquationSpace} (hR : 1 ≤ R₁) (hN : AnnularEquivariantPerturbation R₁ R₂ N) {L : DeckLattice} {ρ : ℝ}
    {e : Frame} {N' : RealFourSpace → MatterSpace → EquationSpace} (hB : IsTubeBackground L ρ e N') : IsTubeBackground L ρ e (N' + rhsFromZetaFrame N) :=
  { hB with
    contDiffOn_rhs := by
      show ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N' p.1 p.2 + rhsFromZetaFrame N p.1 p.2) _
      exact hB.contDiffOn_rhs.add (contDiff_rhsFromZetaFrame (by linarith) hN).contDiffOn
    map_groupAction := fun x hx g hg v => by
      show N' x _ + rhsFromZetaFrame N x _ = equationSymmetryAction _ (N' x v + rhsFromZetaFrame N x v)
      rw [hB.map_groupAction x hx g hg v, rhsFromZetaFrame_groupAction hN x hg v, map_add]
    map_screwLift := fun x hx v => by
      show N' x _ + rhsFromZetaFrame N x _ = equationSymmetryAction _ (N' (L.screwMotion x) v + rhsFromZetaFrame N (L.screwMotion x) v)
      rw [hB.map_screwLift x hx v, rhsFromZetaFrame_screwMotion (by linarith) hN L x v, map_add]
    eq_comp_translation := fun x hx v => by
      show N' x v + rhsFromZetaFrame N x v = N' (L.translation x) v + rhsFromZetaFrame N (L.translation x) v
      rw [hB.eq_comp_translation x hx v, rhsFromZetaFrame_translation] }

theorem norm_rhsFromZetaFrame_le {N : ℂ → MatterSpace → EquationSpace} {om : ℂ → ℝ} (h : JetBoundedBy 0 om N) (x : RealFourSpace) (v : MatterSpace) :
    ‖rhsFromZetaFrame N x v‖ ≤ om (threeHalvesPow (planeComplexCoord x)) := by
  show ‖equationSymmetryAction (spinFrameChange (planeComplexCoord x)) (N (threeHalvesPow (planeComplexCoord x)) (bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange (planeComplexCoord x))) v))‖ ≤ _
  rw [norm_equationSymmetryAction (show spinFrameChange (planeComplexCoord x) ∈ unitary (SpinGaugeMonoid 2 2) from rotationLift_one_mem_unitary _)]
  have := h (threeHalvesPow (planeComplexCoord x)) (bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange (planeComplexCoord x))) v) 0 le_rfl
  rwa [norm_iteratedFDeriv_zero] at this

local instance instContinuousSMulEquationSpace : ContinuousSMul ℝ EquationSpace :=
  haveI : IsBoundedSMul ℝ EquationSpace := NormedSpace.toIsBoundedSMul; IsBoundedSMul.continuousSMul

theorem norm_fderiv_rhsFromZetaFrame_le {R₁ R₂ : ℝ} {N : ℂ → MatterSpace → EquationSpace} (hN : AnnularEquivariantPerturbation R₁ R₂ N) {om : ℂ → ℝ} (h : JetBoundedBy 1 om N)
    (x : RealFourSpace) (v : MatterSpace) : ‖fderiv ℝ (rhsFromZetaFrame N x) v‖ ≤ om (threeHalvesPow (planeComplexCoord x)) := by
  set k := spinFrameChange (planeComplexCoord x)
  set z := threeHalvesPow (planeComplexCoord x)
  set J := fun p : ℂ × MatterSpace => N p.1 p.2
  set w := bifundamentalDoubletFirstRep.positiveAction (star k) v
  have hJ : HasFDerivAt J (fderiv ℝ J (z, w)) (z, w) :=
    ((hN.contDiff.differentiable (by simp)).differentiableAt).hasFDerivAt
  have hin : HasFDerivAt (fun u : MatterSpace => (z, bifundamentalDoubletFirstRep.positiveAction (star k) u)) ((0 : MatterSpace →L[ℝ] ℂ).prod (bifundamentalDoubletFirstRep.positiveAction (star k))) v :=
    (hasFDerivAt_const z v).prodMk (bifundamentalDoubletFirstRep.positiveAction (star k)).hasFDerivAt
  have h2 : HasFDerivAt (J ∘ fun u : MatterSpace => (z, bifundamentalDoubletFirstRep.positiveAction (star k) u))
      ((fderiv ℝ J (z, w)).comp ((0 : MatterSpace →L[ℝ] ℂ).prod (bifundamentalDoubletFirstRep.positiveAction (star k)))) v := hJ.comp v hin
  have h3 := (equationSymmetryAction k).hasFDerivAt.comp v h2
  have hd : HasFDerivAt (rhsFromZetaFrame N x)
      ((equationSymmetryAction k).comp ((fderiv ℝ J (z, w)).comp ((0 : MatterSpace →L[ℝ] ℂ).prod (bifundamentalDoubletFirstRep.positiveAction (star k))))) v := h3
  rw [hd.fderiv]
  have hb : ‖fderiv ℝ J (z, w)‖ ≤ om z := by
    have := h z w 1 le_rfl
    rwa [norm_iteratedFDeriv_one] at this
  refine le_trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_) hb
  rw [ContinuousLinearMap.comp_apply, norm_equationSymmetryAction (show k ∈ unitary (SpinGaugeMonoid 2 2) from rotationLift_one_mem_unitary _), ContinuousLinearMap.comp_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (le_of_eq ?_)
  congr 1
  rw [ContinuousLinearMap.prod_apply, zero_apply, Prod.norm_def, norm_zero,
    max_eq_right (norm_nonneg _)]
  exact norm_positiveAction_of_mem_unitary (Unitary.star_mem (show spinFrameChange (planeComplexCoord x) ∈ unitary (SpinGaugeMonoid 2 2) from rotationLift_one_mem_unitary _)) u

theorem exists_bound_iteratedFDeriv_rhsFromZetaFrame {R₁ R₂ : ℝ} {N : ℂ → MatterSpace → EquationSpace} (hR : 0 < R₁) (hN : AnnularEquivariantPerturbation R₁ R₂ N) (k : ℕ) :
    ∃ C, JetBoundedBy k (fun _ => C) N ∧ ∀ p, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (fun p : RealFourSpace × MatterSpace => rhsFromZetaFrame N p.1 p.2) p‖ ≤ C := by
  obtain ⟨C1, -, h1⟩ := exists_bound_iteratedFDeriv_of_hasCompactSupport hN.contDiff (hasCompactSupport_uncurry_of_admissiblePerturbation hN) k
  obtain ⟨C2, h20, h2⟩ := exists_bound_iteratedFDeriv_of_hasCompactSupport (contDiff_uPlaneRightHandSide hR hN) (hasCompactSupport_uPlaneRightHandSide hN) k
  refine ⟨max C1 (C2 * (1 + ‖complexCoordProdMap‖) ^ k), fun z v j hj => (h1 (z, v) j hj).trans (le_max_left _ _),
    fun p j hj => ?_⟩
  rw [rhsFromZetaFrame_uncurry_eq_comp]
  refine ((norm_iteratedFDeriv_comp_complexCoordProdMap_le (contDiff_uPlaneRightHandSide hR hN) j p).trans ?_).trans (le_max_right _ _)
  have hL := norm_nonneg complexCoordProdMap
  have e1 : ‖complexCoordProdMap‖ ^ j ≤ (1 + ‖complexCoordProdMap‖) ^ k :=
    (pow_le_pow_left₀ hL (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj)
  exact mul_le_mul (h2 _ j hj) e1 (pow_nonneg hL _) h20
end

end RotatedNonlinearity
end MonopoleEquations
