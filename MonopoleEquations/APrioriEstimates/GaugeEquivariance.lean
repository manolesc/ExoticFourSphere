import MonopoleEquations.APrioriEstimates.LocalSliceGauge
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace LocalUnitaryGauge

theorem covariantDerivAlong_groupAction {A A' : GaugePotential 2 2} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} {e : Frame} (hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary)
    {Γ Γ' : Connection RepresentationSpace} {u : RealFourSpace → RepresentationSpace} {x : RealFourSpace} (i : Fin 4) (κ : RepresentationSpace →L[ℝ] RepresentationSpace)
    (hκ : bifundamentalDoubletFirstRep.groupAction (g x) * κ = κ * bifundamentalDoubletFirstRep.groupAction (g x))
    (hΓ : Γ x i = κ + bifundamentalDoubletFirstRep.infinitesimalAction (A x i)) (hΓ' : Γ' x i = κ + bifundamentalDoubletFirstRep.infinitesimalAction (A' x i))
    (hgd : e.directionalDeriv i g x = g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (A' x i) * g x)
    (hg : DifferentiableAt ℝ g x) (hu : DifferentiableAt ℝ u x) :
    covariantDerivAlong e Γ' i (fun y => bifundamentalDoubletFirstRep.groupAction (g y) (u y)) x = bifundamentalDoubletFirstRep.groupAction (g x) (covariantDerivAlong e Γ i u x) := by
  have hact : DifferentiableAt ℝ bifundamentalDoubletFirstRep.groupAction (g x) :=
    (hP.contDiff_groupAction.differentiable (by simp)) _
  have hL : DifferentiableAt ℝ (fun y => bifundamentalDoubletFirstRep.groupAction (g y)) x := hact.comp x hg
  have h1 : e.directionalDeriv i (fun y => bifundamentalDoubletFirstRep.groupAction (g y) (u y)) x =
      e.directionalDeriv i (fun y => bifundamentalDoubletFirstRep.groupAction (g y)) x (u x) + bifundamentalDoubletFirstRep.groupAction (g x) (e.directionalDeriv i u x) :=
    Frame.directionalDeriv_clm_apply hL hu i
  have h2 : e.directionalDeriv i (fun y => bifundamentalDoubletFirstRep.groupAction (g y)) x = fderiv ℝ bifundamentalDoubletFirstRep.groupAction (g x) (e.directionalDeriv i g x) :=
    Frame.directionalDeriv_comp hact hg i
  have h3 : fderiv ℝ bifundamentalDoubletFirstRep.groupAction (g x) (e.directionalDeriv i g x) =
      bifundamentalDoubletFirstRep.groupAction (g x) * bifundamentalDoubletFirstRep.infinitesimalAction (A x i) - bifundamentalDoubletFirstRep.infinitesimalAction (A' x i) * bifundamentalDoubletFirstRep.groupAction (g x) := by
    rw [hgd, map_sub, hP.fderiv_groupAction_right_mul, hP.fderiv_groupAction_left_mul]
  have hk : κ (bifundamentalDoubletFirstRep.groupAction (g x) (u x)) = bifundamentalDoubletFirstRep.groupAction (g x) (κ (u x)) := by
    have := congrArg (fun L => L (u x)) hκ; simpa using this.symm
  simp only [covariantDerivAlong, h1, h2, h3, hΓ, hΓ', ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.mul_apply, map_add, hk]
  abel

theorem norm_cotangentTensor_map_of_isometry {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (L : W → W)
    (hL : ∀ v, ‖L v‖ = ‖v‖) (w : CotangentTensor W) : ‖(WithLp.toLp 2 fun i => L (w i) : CotangentTensor W)‖ = ‖w‖ := by
  simp [PiLp.norm_eq_of_L2, hL]

theorem norm_selfDualTensor_map_of_isometry {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (L : W → W)
    (hL : ∀ v, ‖L v‖ = ‖v‖) (w w' : SelfDualTensor W) (h : ∀ a, w' a = L (w a)) : ‖w'‖ = ‖w‖ := by
  simp [PiLp.norm_eq_of_L2, h, hL]

theorem selfDualPart_adjointAction (g : GaugeAmbientAlgebra 2 2) {F F' : CotangentTensor (CotangentTensor RankTwoGaugeAlgebra)} (h : ∀ i j, F' i j = InfinitesimalGaugeAlgebra.adjointAction g (F i j)) (a : Fin 3) :
    selfDualComponents RankTwoGaugeAlgebra F' a = InfinitesimalGaugeAlgebra.adjointAction g (selfDualComponents RankTwoGaugeAlgebra F a) := by
  fin_cases a <;> simp [selfDualComponents, h, map_add]

theorem antiSelfDualPart_adjointAction (g : GaugeAmbientAlgebra 2 2) {F F' : CotangentTensor (CotangentTensor RankTwoGaugeAlgebra)} (h : ∀ i j, F' i j = InfinitesimalGaugeAlgebra.adjointAction g (F i j)) (a : Fin 3) :
    antiSelfDualComponents RankTwoGaugeAlgebra F' a = InfinitesimalGaugeAlgebra.adjointAction g (antiSelfDualComponents RankTwoGaugeAlgebra F a) := by
  fin_cases a <;> simp [antiSelfDualComponents, h, map_sub]

theorem scaledMomentMap_groupAction (hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (τ : GaugeFactor 2 2 → ℝ)
    (v : RepresentationSpace) (a : Fin 3) :
    bifundamentalDoubletFirstRep.scaledMomentMap τ (bifundamentalDoubletFirstRep.groupAction g v) (bifundamentalDoubletFirstRep.groupAction g v) a = InfinitesimalGaugeAlgebra.adjointAction g (bifundamentalDoubletFirstRep.scaledMomentMap τ v v a) := by
  simp [QuaternionicRepresentation.scaledMomentMap, hP.polarizedMomentMap_groupAction hg, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]

theorem adjointAction_fieldEquationRhs (hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) {g : GaugeAmbientAlgebra 2 2}
    (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (e : Frame) (f ρ lam : RealFourSpace → ℝ) (a : Fin 3) (x : RealFourSpace) (v : RepresentationSpace) :
    InfinitesimalGaugeAlgebra.adjointAction g (curvatureEquationRhs n e f ρ lam a (x, v)) = curvatureEquationRhs n e f ρ lam a (x, bifundamentalDoubletFirstRep.groupAction g v) := by
  simp only [curvatureEquationRhs, map_add, map_smul, scaledMomentMap_groupAction hP hg, hT.apply_groupAction g hg v]

theorem groupAction_quaternionMul_apply (hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra 2 2) (p : ℍ) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul p v) = bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g v) := by
  have := congrArg (fun L => L v) (hP.groupAction_commute_quaternionMul g p); simpa using this

theorem groupAction_chiralEquationRhs (hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra 2 2) (e : Frame) (f ρ : RealFourSpace → ℝ) (x : RealFourSpace) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.groupAction g (chiralEquationRhs e f ρ (x, v)) = chiralEquationRhs e f ρ (x, bifundamentalDoubletFirstRep.groupAction g v) := by
  simp only [chiralEquationRhs, map_add, map_smul, map_sum, QuaternionicRepresentation.symbol, groupAction_quaternionMul_apply hP]

end LocalUnitaryGauge
end MonopoleEquations
