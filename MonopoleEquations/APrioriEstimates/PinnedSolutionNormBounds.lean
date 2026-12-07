import MonopoleEquations.APrioriEstimates.APrioriHypotheses
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations.PinnedSolutionSupremumBound

theorem norm_groupAction_of_mem_unitary (g : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : RepresentationSpace) : ‖bifundamentalDoubletFirstRep.groupAction g v‖ = ‖v‖ := by
  have hv : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  have h1 : ⟪bifundamentalDoubletFirstRep.groupAction g v, bifundamentalDoubletFirstRep.groupAction g v⟫ = ⟪v, v⟫ := by
    rw [hv.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hv.groupAction_mul, Unitary.star_mul_self_of_mem hg,
      hv.groupAction_one]
    rfl
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

theorem norm_le_of_distSeedOrbit_lt_one (v : RepresentationSpace) (h : distSeedOrbit v < 1) : ‖v‖ ≤ ‖firstRepBasePointAtOne‖ + 1 := by
  have hv : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  have hne : seedOrbit.Nonempty := ⟨firstRepBasePointAtOne, 1, one_mem _, by rw [hv.groupAction_one]; rfl⟩
  obtain ⟨y, ⟨g, hg, rfl⟩, hy⟩ := (infDist_lt_iff hne).mp h
  rw [dist_eq_norm] at hy
  have := norm_le_insert' v (bifundamentalDoubletFirstRep.groupAction g firstRepBasePointAtOne)
  rw [norm_groupAction_of_mem_unitary g hg] at this
  linarith

theorem iteratedFDerivBoundedOn_const_mul {g : RealFourSpace → ℝ} {S : Set RealFourSpace} {k : ℕ} {K σ : ℝ} (hg : IteratedFDerivBoundedOn g S k K) (hS : IsOpen S)
    (hsm : ContDiffOn ℝ ∞ g S) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : IteratedFDerivBoundedOn (fun y => σ * g y) S k K := by
  intro x hx j hj
  have hca : ContDiffAt ℝ j g x := (hsm.contDiffAt (hS.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have : (fun y => σ * g y) = σ • g := by funext y; simp [smul_eq_mul]
  rw [this, iteratedFDeriv_const_smul_apply hca, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
  have := hg x hx j hj
  nlinarith [norm_nonneg (iteratedFDeriv ℝ j g x)]

theorem isPinnedSolution_one_of_eq_one {D : LocalConfiguration 2 2 RepresentationSpace} {n : RepresentationSpace → RankTwoGaugeAlgebra} {f ρ lam : RealFourSpace → ℝ} (h : D.IsPinnedSolution n f ρ lam)
    (hl : ∀ x ∈ D.domain, lam x = 1) : D.IsPinnedSolution n f ρ (fun _ => 1) where
  isSmooth := h.isSmooth
  contDiffOn_f := h.contDiffOn_f
  contDiffOn_rho := h.contDiffOn_rho
  contDiffOn_lam := contDiffOn_const
  curvatureResidual_eq a x hx := by
    rw [h.curvatureResidual_eq a x hx]
    simp only [curvatureEquationRhs, hl x hx]
  chiralOperator_eq := h.chiralOperator_eq

theorem selfDualTensor_norm_le_sum_norm {W : Type} [NormedAddCommGroup W] (x : SelfDualTensor W) : ‖x‖ ≤ ∑ b, ‖x b‖ := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => W) x
  rw [Fin.sum_univ_three] at h ⊢
  have h0 := norm_nonneg (x 0); have h1 := norm_nonneg (x 1); have h2 := norm_nonneg (x 2)
  nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - (‖x 0‖ + ‖x 1‖ + ‖x 2‖))]

theorem norm_scaledMomentMap_self_le (v : RepresentationSpace) : ‖bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v‖ ≤
    (∑ b : Fin 3, ‖InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings‖ * ‖bifundamentalDoubletFirstRep.polarizedMomentMap b‖) * ‖v‖ ^ 2 := by
  refine (selfDualTensor_norm_le_sum_norm _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  show ‖InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap b v v)‖ ≤ _
  calc ‖InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap b v v)‖ ≤ ‖InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings‖ * ‖bifundamentalDoubletFirstRep.polarizedMomentMap b v v‖ :=
        (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings).le_opNorm _
    _ ≤ ‖InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings‖ * (‖bifundamentalDoubletFirstRep.polarizedMomentMap b‖ * ‖v‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((bifundamentalDoubletFirstRep.polarizedMomentMap b).le_opNorm₂ v v) (norm_nonneg _)
    _ = _ := by ring

end MonopoleEquations.PinnedSolutionSupremumBound
