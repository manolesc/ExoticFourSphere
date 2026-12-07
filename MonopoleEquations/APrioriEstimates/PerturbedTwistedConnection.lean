import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
import MonopoleEquations.ConnectionsAndCurvature.ProductRuleIdentities
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace PerturbedConnectionInequality

abbrev perturbedTwistedConnection (e : Frame) (f : RealFourSpace → ℝ) (a : GaugePotential 2 2) : Connection RepresentationSpace :=
  bifundamentalDoubletFirstRep.twistedConnection e (fun y => seedPotential e f y + a y) (quarterComplexGradient e f)

abbrev seedTwistedConnection (e : Frame) (f : RealFourSpace → ℝ) : Connection RepresentationSpace := bifundamentalDoubletFirstRep.twistedConnection e (seedPotential e f) (quarterComplexGradient e f)

variable {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} {a : GaugePotential 2 2} {φ : RealFourSpace → RepresentationSpace} {x : RealFourSpace}

theorem perturbedTwistedConnection_apply (y : RealFourSpace) (i : Fin 4) : perturbedTwistedConnection e f a y i = seedTwistedConnection e f y i + bifundamentalDoubletFirstRep.infinitesimalAction (a y i) := by
  simp only [perturbedTwistedConnection, seedTwistedConnection, QuaternionicRepresentation.twistedConnection, PiLp.add_apply, map_add]; abel

theorem covariantDeriv_perturbedTwistedConnection (i : Fin 4) :
    covariantDeriv e (perturbedTwistedConnection e f a) φ x i = seedCovariantDeriv e f φ x i + bifundamentalDoubletFirstRep.infinitesimalAction (a x i) (φ x) := by
  show e.directionalDeriv i φ x + perturbedTwistedConnection e f a x i (φ x) = e.directionalDeriv i φ x + seedTwistedConnection e f x i (φ x) + bifundamentalDoubletFirstRep.infinitesimalAction (a x i) (φ x)
  rw [perturbedTwistedConnection_apply, ContinuousLinearMap.add_apply, add_assoc]

theorem isMetricOn_perturbed_and_seed (hW : SelfDualCurrentIdentities) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hSB : SeedAndUnitaryGaugeReduction) (hug : IsUnitaryGauge e U f a φ) :
    (perturbedTwistedConnection e f a).IsMetricOn U ∧ (seedTwistedConnection e f).IsMetricOn U := by
  obtain ⟨hth, -, -, hsA, -⟩ := hSB e U f hug.frame_isSmoothOn hug.contDiffOn_f
  exact ⟨(hW.twistedConnection_isMetricOn_and_curvature hV hug.frame_isSmoothOn (hsA.add hug.contDiffOn_potential) hth).1, (hW.twistedConnection_isMetricOn_and_curvature hV hug.frame_isSmoothOn hsA hth).1⟩

theorem inner_infinitesimalAction_eq_zero_of_mem_normalSlice (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {v : RepresentationSpace} (hv : v ∈ normalSlice) (ξ : RankTwoGaugeAlgebra) :
    ⟪v, bifundamentalDoubletFirstRep.infinitesimalAction ξ (firstRepBasePointAtOne + v)⟫ = 0 := by
  rw [map_add, inner_add_right, real_inner_comm, hv ξ]
  have := hV.inner_infinitesimalAction_eq_neg ξ v v
  rw [real_inner_comm] at this
  linarith

theorem divCovariantDeriv_norm_sq_eq (hsc : ScalarIdentities) (hW : SelfDualCurrentIdentities) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hSB : SeedAndUnitaryGaugeReduction)
    (hug : IsUnitaryGauge e U f a φ) (hx : x ∈ U) :
    divCovariantDeriv e (0 : Connection ℝ) (fun y => ‖φ y‖ ^ 2) x =
      2 * ⟪covariantDeriv e (perturbedTwistedConnection e f a) φ x, covariantDeriv e (perturbedTwistedConnection e f a) (fun y => firstRepBasePointAtOne + φ y) x⟫ +
      2 * ⟪φ x, divCovariantDeriv e (perturbedTwistedConnection e f a) (fun y => firstRepBasePointAtOne + φ y) x⟫ := by
  obtain ⟨hM1, hM0⟩ := isMetricOn_perturbed_and_seed hW hV hSB hug
  obtain ⟨-, -, -, -, -, hsl, -⟩ := hSB e U f hug.frame_isSmoothOn hug.contDiffOn_f
  have hn : U ∈ 𝓝 x := hug.frame_isSmoothOn.isOpen.mem_nhds hx
  have dφ : DifferentiableAt ℝ φ x := (hug.contDiffOn_spinor.contDiffAt hn).differentiableAt (by simp)
  have hΨ : ContDiffOn ℝ ∞ (fun y => firstRepBasePointAtOne + φ y) U := contDiffOn_const.add hug.contDiffOn_spinor
  have d0 : DifferentiableAt ℝ (covariantDeriv e (seedTwistedConnection e f) φ) x :=
    ((contDiffOn_covariantDeriv hug.frame_isSmoothOn hM0.contDiffOn hug.contDiffOn_spinor).contDiffAt hn).differentiableAt (by simp)
  have d1 : DifferentiableAt ℝ (covariantDeriv e (perturbedTwistedConnection e f a) (fun y => firstRepBasePointAtOne + φ y)) x :=
    ((contDiffOn_covariantDeriv hug.frame_isSmoothOn hM1.contDiffOn hΨ).contDiffAt hn).differentiableAt (by simp)
  have h1 := hsc.traceSecondCovariantDeriv_normSq hug.frame_isSmoothOn hM0 hug.contDiffOn_spinor x hx
  have h2 := hsc.divergence_inner (e := e) hM0 x hx dφ d0
  have h3 := hsc.divergence_inner (e := e) hM1 x hx dφ d1
  have h5 : divergence e (0 : Connection ℝ) (fun y => WithLp.toLp 2 fun i =>
        ⟪φ y, covariantDeriv e (perturbedTwistedConnection e f a) (fun y => firstRepBasePointAtOne + φ y) y i⟫) x =
      divergence e (0 : Connection ℝ) (fun y => WithLp.toLp 2 fun i => ⟪φ y, covariantDeriv e (seedTwistedConnection e f) φ y i⟫) x := by
    refine (CovariantDerivCongr.divergence_eventuallyEq ?_).eq_of_nhds
    filter_upwards [hn] with y hy
    congr 1
    funext i
    have hc : covariantDeriv e (perturbedTwistedConnection e f a) (fun y => firstRepBasePointAtOne + φ y) y i =
        covariantDeriv e (seedTwistedConnection e f) φ y i + bifundamentalDoubletFirstRep.infinitesimalAction (a y i) (firstRepBasePointAtOne + φ y) := (hsl a φ hug y hy).2 i
    rw [hc, inner_add_right, inner_infinitesimalAction_eq_zero_of_mem_normalSlice hV (hug.mem_normalSlice y hy), add_zero]
  have e1 : divCovariantDeriv e (seedTwistedConnection e f) φ x = divergence e (seedTwistedConnection e f) (covariantDeriv e (seedTwistedConnection e f) φ) x := rfl
  have e2 : divCovariantDeriv e (perturbedTwistedConnection e f a) (fun y => firstRepBasePointAtOne + φ y) x =
      divergence e (perturbedTwistedConnection e f a) (covariantDeriv e (perturbedTwistedConnection e f a) (fun y => firstRepBasePointAtOne + φ y)) x := rfl
  rw [real_inner_self_eq_norm_sq] at h2
  rw [e1, real_inner_comm] at h1
  rw [e2]
  linarith

end PerturbedConnectionInequality
end MonopoleEquations
