import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace FirstRepGaugeStabilizer

theorem groupAction_mul (g h : GaugeAmbientAlgebra 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction (g * h) v = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction h v) := by
  rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_mul]; rfl

theorem groupAction_one (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction 1 v = v := by
  rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_one]; rfl

theorem groupAction_quaternionMul_comm (g : GaugeAmbientAlgebra 2 2) (a : ℍ) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul a v) = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.groupAction g v) := by
  have := congrArg (fun T : MatterSpace →L[ℝ] MatterSpace => T v) (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_commute_quaternionMul g a)
  simpa using this

theorem toZetaFrame_groupAction (x : RealFourSpace) (g : GaugeAmbientAlgebra 2 2) (v : MatterSpace) : toZetaFrame x (bifundamentalDoubletFirstRep.groupAction g v) = bifundamentalDoubletFirstRep.groupAction g (toZetaFrame x v) := by
  have h1 : (star (spinFrameChange (planeComplexCoord x))).2.2 = 1 := by simp [spinFrameChange, rotationLift]
  simp only [DeckPeriodicTubeSolutions.toZetaFrame, QuaternionicRepresentation.positiveAction, h1]
  change bifundamentalDoubletFirstRep.quaternionMul _ (bifundamentalDoubletFirstRep.groupAction 1 (bifundamentalDoubletFirstRep.groupAction g v)) = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul _ (bifundamentalDoubletFirstRep.groupAction 1 v))
  rw [groupAction_one, groupAction_one, groupAction_quaternionMul_comm]

theorem mem_ineffectiveKernel_and_central_of_groupAction_eq_self {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (T : OrbitTubularNeighborhood δ₀ n) (g : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2))
    (v : MatterSpace) (hv : distSeedOrbit v < δ₀) (hfix : bifundamentalDoubletFirstRep.groupAction g v = v) : g ∈ ineffectiveKernel ∧ ∀ k, g * k = k * g := by
  obtain ⟨W, γf, -, hvW, -, hγ⟩ := T.exists_smooth_local_slice_gauge v hv
  obtain ⟨hu, hsl, hlt⟩ := hγ v hvW
  set k := γf v
  set φ := bifundamentalDoubletFirstRep.groupAction k v - firstRepBasePointAtOne
  have hk : star k * k = 1 := Unitary.star_mul_self_of_mem hu
  set h := k * g * star k
  have hh : h ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hu hg) (Unitary.star_mem hu)
  have hfix' : bifundamentalDoubletFirstRep.groupAction h (firstRepBasePointAtOne + φ) = firstRepBasePointAtOne + φ := by
    have e1 : firstRepBasePointAtOne + φ = bifundamentalDoubletFirstRep.groupAction k v := by simp [φ]
    rw [e1, groupAction_mul, groupAction_mul, ← groupAction_mul (star k) k, hk, groupAction_one, hfix]
  obtain ⟨-, hact, -, hcen⟩ := T.eq_of_groupAction_seed_add_eq h hh φ hsl φ hsl hlt hlt hfix'
  have hgh : g = h := by
    have : star k * h * k = g := by
      show star k * (k * g * star k) * k = g
      calc _ = (star k * k) * g * (star k * k) := by simp only [mul_assoc]
        _ = g := by rw [hk, one_mul, mul_one]
    rw [← this, mul_assoc, hcen k, ← mul_assoc, hk, one_mul]
  exact ⟨⟨hg, hgh ▸ hact⟩, hgh ▸ hcen⟩

theorem eventually_eq_central_of_fieldGaugeTransform_eqOn [Fact AlmostStabilizingGaugeEstimate] (hcov : CoverCoordinateDeckProperties) {U : Set RealFourSpace} {c : RealFourSpace → FieldSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2}
    {γ : GaugeAmbientAlgebra 2 2} {x₁ : RealFourSpace} (hU : IsOpen U) (hc : ContDiffOn ℝ ∞ c U) (hg : IsSmoothUnitaryOn g U)
    (hE : EqOn (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c) c U) (hγ : ∀ h, γ * h = h * γ) (hx₁ : x₁ ∈ U) (h1 : g x₁ = γ) :
    ∀ᶠ y in 𝓝 x₁, g y = γ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₁ hx₁
  have hKU : closedBall x₁ (ε / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
  have he : branchedCoverMetric.orthonormalFrame.IsSmoothOn U :=
    ⟨hU, hcov.1.contDiffOn.mono (subset_univ _), fun x _ => hcov.1.isInvertible x (mem_univ _)⟩
  have hA : ContDiffOn ℝ ∞ (potentialPart c) U := (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace).contDiff.comp_contDiffOn hc
  obtain ⟨C, -, hCg⟩ := (Fact.out : AlmostStabilizingGaugeEstimate) 2 2 (closedBall x₁ (ε / 2)) U 0 branchedCoverMetric.orthonormalFrame (potentialPart c)
    (isCompact_closedBall _ _) (convex_closedBall _ _) hKU he hA
  have hzero : ∀ x ∈ closedBall x₁ (ε / 2), ∀ j ≤ 0,
      ‖iteratedFDeriv ℝ j (fun y => gaugeTransform branchedCoverMetric.orthonormalFrame g (potentialPart c) y - potentialPart c y) x‖ ≤ 0 := by
    intro x hx j hj
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    rw [norm_iteratedFDeriv_zero]
    have := congrArg (fun w : FieldSpace => w.fst) (hE (hKU hx))
    have h0 : gaugeTransform branchedCoverMetric.orthonormalFrame g (potentialPart c) x - potentialPart c x = 0 := sub_eq_zero.2 this
    rw [h0, norm_zero]
  have key := hCg U g γ x₁ 0 hU hKU subset_rfl hg hγ (mem_closedBall_self (by linarith))
    (by simp [h1]) zero_le_one hzero
  filter_upwards [ball_mem_nhds x₁ (by linarith : (0 : ℝ) < ε / 2)] with y hy
  have := key y (ball_subset_closedBall hy) 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end FirstRepGaugeStabilizer
open FirstRepGaugeStabilizer

theorem stabilizerInIneffectiveKernel [Fact ExistsOrbitTubularNeighborhood] [Fact AlmostStabilizingGaugeEstimate] [Fact CoverCoordinateDeckProperties] : StabilizerInIneffectiveKernel := by
  obtain ⟨δ₀, n, -, T⟩ := (Fact.out : ExistsOrbitTubularNeighborhood) 1 one_pos
  refine ⟨δ₀ / 2, by linarith [T.radius_pos_and_le.1], ?_⟩
  intro U c g x₀ hU hpc hc hg hx₀ hd hE
  have hcov : CoverCoordinateDeckProperties := Fact.out
  have hfix : bifundamentalDoubletFirstRep.groupAction (g x₀) (c x₀).snd = (c x₀).snd := congrArg (fun w : FieldSpace => w.snd) (hE hx₀)
  have hd' : distSeedOrbit (DeckPeriodicTubeSolutions.toZetaFrame x₀ (c x₀).snd) < δ₀ := by
    have : DeckPeriodicTubeSolutions.framedDistSeedOrbit x₀ (c x₀).snd ≤ δ₀ / 2 := hd
    unfold DeckPeriodicTubeSolutions.framedDistSeedOrbit at this; linarith [T.radius_pos_and_le.1]
  obtain ⟨hγ, hcen⟩ := mem_ineffectiveKernel_and_central_of_groupAction_eq_self T (g x₀) (hg.mem_unitary x₀ hx₀) _ hd' (by rw [← toZetaFrame_groupAction, hfix])
  refine ⟨g x₀, hγ, ?_⟩
  classical
  let f : RealFourSpace → Bool := fun x => decide (g x = g x₀)
  have hf : ContinuousOn f U := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    have hev : f =ᶠ[𝓝 x] fun _ => f x := by
      by_cases hx1 : g x = g x₀
      · filter_upwards [eventually_eq_central_of_fieldGaugeTransform_eqOn hcov hU hc hg hE hcen hx hx1] with y hy
        simp [f, hy, hx1]
      · have hca : ContinuousAt g x := hg.contDiffOn.continuousOn.continuousAt (hU.mem_nhds hx)
        filter_upwards [hca.eventually_ne hx1] with y hy
        simp [f, hy, hx1]
    exact continuousAt_const.congr hev.symm
  intro x hx
  have := hpc.constant hf hx hx₀
  simpa [f] using this

instance instFactGaugeStabilizerProperties [Fact ExistsOrbitTubularNeighborhood] [Fact AlmostStabilizingGaugeEstimate] [Fact CoverCoordinateDeckProperties] :
    Fact StabilizerInIneffectiveKernel := ⟨stabilizerInIneffectiveKernel⟩

end MonopoleEquations
