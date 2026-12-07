import MonopoleEquations.ThinTubeGluing.FibreCutoffPolynomialPerturbation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace RotatedNonlinearity
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem complexCoord_ofCoords (u : ℂ) (δ μ : ℝ) : planeComplexCoord (ofCoords u δ μ) = u := by
  apply Complex.ext <;> simp [planeComplexCoord, ofCoords]

theorem complexCoord_screwMotion (L : DeckLattice) (x : RealFourSpace) : planeComplexCoord (L.screwMotion x) = cubeRootOfUnity * planeComplexCoord x := by
  simp [DeckLattice.screwMotion, DeckLattice.deckTransform, complexCoord_ofCoords]

theorem complexCoord_translation (L : DeckLattice) (x : RealFourSpace) : planeComplexCoord (L.translation x) = planeComplexCoord x := by
  simp [DeckLattice.translation, DeckLattice.deckTransform, complexCoord_ofCoords]

theorem norm_cubeRootOfUnity : ‖cubeRootOfUnity‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem exists_arg_cubeRootOfUnity_mul {u : ℂ} (hu : u ≠ 0) : ∃ n : ℤ, Complex.arg (cubeRootOfUnity * u) = Complex.arg u + (2 * Real.pi / 3 - 2 * Real.pi * n) := by
  have hw : cubeRootOfUnity * u ≠ 0 := mul_ne_zero (by rw [cubeRootOfUnity]; exact Complex.exp_ne_zero _) hu
  obtain ⟨n, hn⟩ := exists_int_eq_arg_add_two_pi_mul_of_norm_mul_exp_eq hw (Complex.arg u + 2 * Real.pi / 3) (by
    rw [norm_mul, norm_cubeRootOfUnity, one_mul]
    have h2 := Complex.norm_mul_exp_arg_mul_I u
    rw [show ((Complex.arg u + 2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I =
      Complex.arg u * Complex.I + ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, ← mul_assoc, h2, cubeRootOfUnity, mul_comm])
  exact ⟨n, by linarith⟩

theorem exp_threeHalves_mul_deckAngle (n : ℤ) :
    Complex.exp ((3 / 2 * (2 * Real.pi / 3 - 2 * Real.pi * n) : ℝ) * Complex.I) = (-1 : ℂ) ^ (1 - n) := by
  have : ((3 / 2 * (2 * Real.pi / 3 - 2 * Real.pi * n) : ℝ) : ℂ) * Complex.I =
      ((3 / 2 * (2 * Real.pi * ((1 - n : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I + -(2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, exp_three_pi_int_mul_I_eq_neg_one_zpow, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]

theorem threeHalvesPow_cubeRootOfUnity_mul {u : ℂ} (hu : u ≠ 0) (n : ℤ)
    (hn : Complex.arg (cubeRootOfUnity * u) = Complex.arg u + (2 * Real.pi / 3 - 2 * Real.pi * n)) :
    threeHalvesPow (cubeRootOfUnity * u) = (-1 : ℂ) ^ (1 - n) * threeHalvesPow u := by
  have hw : cubeRootOfUnity * u ≠ 0 := mul_ne_zero (by rw [cubeRootOfUnity]; exact Complex.exp_ne_zero _) hu
  rw [threeHalvesPow_eq_exp_log_mul hw, norm_mul, norm_cubeRootOfUnity, one_mul, hn, exp_arg_add_mul_threeHalves_eq_mul_threeHalvesPow hu, exp_threeHalves_mul_deckAngle]

theorem normalizesImagI_quaternionExpJ (n : ℤ) : NormalizesImagI (quaternionExpJ (-(Real.pi * n) / 2)) := by
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · left
    refine ⟨?_, rfl⟩
    show Real.sin _ = 0
    have : -(Real.pi * ((2 * k : ℤ) : ℝ)) / 2 = ((-k : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_int_mul_pi]
  · right
    refine ⟨?_, rfl⟩
    show Real.cos _ = 0
    rw [Real.cos_eq_zero_iff]
    exact ⟨-k - 1, by push_cast; ring⟩

section
variable [hA : Fact FrameChangeActionProperties]

theorem toZetaFrame_eq (x : RealFourSpace) (v : MatterSpace) : toZetaFrame x v = bifundamentalDoubletFirstRep.positiveAction (rotationLift (-(Complex.arg (planeComplexCoord x) / 2)) 1) v := by
  simp only [DeckPeriodicTubeSolutions.toZetaFrame, DeckPeriodicTubeSolutions.spinFrameChange, star_rotationLift_one]

theorem framedDistSeedOrbit_eq (x : RealFourSpace) (v : MatterSpace) : framedDistSeedOrbit x v = distSeedOrbit (bifundamentalDoubletFirstRep.positiveAction (rotationLift (-(Complex.arg (planeComplexCoord x) / 2)) 1) v) := by
  rw [DeckPeriodicTubeSolutions.framedDistSeedOrbit, toZetaFrame_eq]

theorem equationSymmetryAction_rotatedNonlinearity (N : ℂ → MatterSpace → EquationSpace) (β γ : ℝ) (z : ℂ) (v : MatterSpace) :
    equationSymmetryAction (rotationLift β 1) (rotatedNonlinearity N γ z v) = rotatedNonlinearity N (β + γ) z (bifundamentalDoubletFirstRep.positiveAction (rotationLift β 1) v) := by
  unfold rotatedNonlinearity
  rw [← equationSymmetryAction_mul (rotationLift_one_mem_unitary _) (rotationLift_one_mem_unitary _), ← rotationLift_one_add, ← positiveAction_mul_apply, ← rotationLift_one_add]
  congr 4; ring

theorem rotatedNonlinearity_groupAction {R₁ R₂ : ℝ} {N : ℂ → MatterSpace → EquationSpace} (hN : AnnularEquivariantPerturbation R₁ R₂ N) (α : ℝ) (z : ℂ) {g : GaugeAmbientAlgebra 2 2}
    (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    rotatedNonlinearity N α z (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction ((1 : ℍ), (1 : ℍ), g) (rotatedNonlinearity N α z v) := by
  unfold rotatedNonlinearity
  rw [← groupAction_positiveAction_rotationLift_comm, hN.map_groupAction z g hg, ← equationSymmetryAction_mul (rotationLift_one_mem_unitary _) (mk_one_one_mem_unitary hg), ← equationSymmetryAction_mul (mk_one_one_mem_unitary hg) (rotationLift_one_mem_unitary _)]
  congr 1
  rw [← rotationLift_zero, ← rotationLift_add_mul, ← rotationLift_add_mul, add_zero, zero_add, one_mul, mul_one]

theorem rhsFromZetaFrame_screwMotion {R₁ R₂ : ℝ} {N : ℂ → MatterSpace → EquationSpace} (hR : 0 ≤ R₁) (hN : AnnularEquivariantPerturbation R₁ R₂ N) (L : DeckLattice) (x : RealFourSpace) (v : MatterSpace) :
    rhsFromZetaFrame N x (bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle 1) v) = equationSymmetryAction (rotationLift thirdTurnAngle 1) (rhsFromZetaFrame N (L.screwMotion x) v) := by
  rw [rhsFromZetaFrame_eq_rotatedNonlinearity, rhsFromZetaFrame_eq_rotatedNonlinearity, complexCoord_screwMotion, equationSymmetryAction_rotatedNonlinearity]
  by_cases hu : planeComplexCoord x = 0
  · have hz : ‖threeHalvesPow (planeComplexCoord x)‖ ≤ R₁ := by rw [hu, threeHalvesPow, Complex.zero_cpow (by norm_num), norm_zero]; exact hR
    rw [hu, mul_zero] at *
    rw [rotatedNonlinearity_eq_zero_of_norm hN _ _ _ (Or.inl hz), rotatedNonlinearity_eq_zero_of_norm hN _ _ _ (Or.inl hz)]
  · obtain ⟨n, hn⟩ := exists_arg_cubeRootOfUnity_mul hu
    rw [threeHalvesPow_cubeRootOfUnity_mul hu n hn, hn, ← rotatedNonlinearity_add_int_mul_pi hN (1 - n) (Complex.arg (planeComplexCoord x) / 2)]
    congr 1
    rw [thirdTurnAngle]; push_cast; ring

variable [hT : Fact ExistsOrbitTubularNeighborhood]

theorem exists_orbitTubularNeighborhood : ∃ δ₀ n, OrbitTubularNeighborhood δ₀ n := by
  obtain ⟨δ₀, n, -, h⟩ := hT.out 1 one_pos; exact ⟨δ₀, n, h⟩

theorem distSeedOrbit_groupAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (w : MatterSpace) : distSeedOrbit (bifundamentalDoubletFirstRep.groupAction g w) = distSeedOrbit w := by
  obtain ⟨δ₀, n, h⟩ := exists_orbitTubularNeighborhood; exact (h.distSeedOrbit_invariant w).1 g hg

theorem distSeedOrbit_rotationLift_pi_mul_int (n : ℤ) (w : MatterSpace) : distSeedOrbit (bifundamentalDoubletFirstRep.positiveAction (rotationLift (Real.pi * n) 1) w) = distSeedOrbit w := by
  obtain ⟨δ₀, m, h⟩ := exists_orbitTubularNeighborhood
  rw [positiveAction_rotationLift_one_apply]
  exact (h.distSeedOrbit_invariant w).2.2 _ (norm_quaternionExpJ _) (normalizesImagI_quaternionExpJ n)

theorem framedDistSeedOrbit_groupAction (x : RealFourSpace) (v : MatterSpace) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : framedDistSeedOrbit x (bifundamentalDoubletFirstRep.groupAction g v) = framedDistSeedOrbit x v := by
  rw [framedDistSeedOrbit_eq, framedDistSeedOrbit_eq, ← groupAction_positiveAction_rotationLift_comm, distSeedOrbit_groupAction hg]

theorem abs_distSeedOrbit_sub_le (a b : MatterSpace) : |distSeedOrbit a - distSeedOrbit b| ≤ ‖a - b‖ := by
  unfold distSeedOrbit
  rw [abs_sub_le_iff, ← dist_eq_norm]
  exact ⟨by linarith [infDist_le_infDist_add_dist (x := a) (y := b) (s := seedOrbit)],
    by linarith [infDist_le_infDist_add_dist (x := b) (y := a) (s := seedOrbit), dist_comm a b]⟩

theorem abs_framedDistSeedOrbit_sub_le (x : RealFourSpace) (v w : MatterSpace) : |framedDistSeedOrbit x v - framedDistSeedOrbit x w| ≤ ‖v - w‖ := by
  rw [framedDistSeedOrbit_eq, framedDistSeedOrbit_eq]
  refine (abs_distSeedOrbit_sub_le _ _).trans (le_of_eq ?_)
  rw [← map_sub, norm_positiveAction_rotationLift]

theorem framedDistSeedOrbit_screwMotion (L : DeckLattice) (x : RealFourSpace) (v : MatterSpace) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hx : planeComplexCoord x ≠ 0) :
    framedDistSeedOrbit x (bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle h) v) = framedDistSeedOrbit (L.screwMotion x) v := by
  rw [framedDistSeedOrbit_eq, framedDistSeedOrbit_eq, complexCoord_screwMotion]
  obtain ⟨n, hn⟩ := exists_arg_cubeRootOfUnity_mul hx
  have e1 : rotationLift thirdTurnAngle h = rotationLift thirdTurnAngle 1 * rotationLift 0 h := by rw [← rotationLift_add_mul, add_zero, one_mul]
  rw [e1, positiveAction_mul_apply, rotationLift_zero, positiveAction_mk_one_one_eq_groupAction, ← positiveAction_mul_apply, ← rotationLift_one_add, ← groupAction_positiveAction_rotationLift_comm, distSeedOrbit_groupAction hh, hn]
  have e2 : -(Complex.arg (planeComplexCoord x) / 2) + thirdTurnAngle =
      Real.pi * ((1 - n : ℤ) : ℝ) + -((Complex.arg (planeComplexCoord x) + (2 * Real.pi / 3 - 2 * Real.pi * n)) / 2) := by
    rw [thirdTurnAngle]; push_cast; ring
  rw [e2, rotationLift_one_add, positiveAction_mul_apply, distSeedOrbit_rotationLift_pi_mul_int]

theorem framedDistSeedOrbit_translation (L : DeckLattice) (x : RealFourSpace) (v : MatterSpace) : framedDistSeedOrbit (L.translation x) v = framedDistSeedOrbit x v := by
  rw [framedDistSeedOrbit_eq, framedDistSeedOrbit_eq, complexCoord_translation]

theorem seedOrbit_nonempty : seedOrbit.Nonempty := ⟨firstRepBasePointAtOne, 1, one_mem _, by rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]; rfl⟩

theorem framedDistSeedOrbit_lt_iff (x : RealFourSpace) (v : MatterSpace) (δ : ℝ) : framedDistSeedOrbit x v < δ ↔ NearBasePointOrbit δ (toZetaFrame x v) := by
  rw [DeckPeriodicTubeSolutions.framedDistSeedOrbit, distSeedOrbit, infDist_lt_iff seedOrbit_nonempty]
  constructor
  · rintro ⟨y, ⟨g, hg, rfl⟩, hd⟩; exact ⟨g, hg, by rwa [dist_eq_norm] at hd⟩
  · rintro ⟨g, hg, hd⟩; exact ⟨_, ⟨g, hg, rfl⟩, by rwa [dist_eq_norm]⟩

theorem norm_firstRepBasePointAtOne_le : ‖firstRepBasePointAtOne‖ ≤ 7 / 4 := by
  have h3 : ‖firstRepBasePointAtOne‖ ^ 2 = 3 := (QuaternionicRepresentationFacts.firstRepBasePointMomentProperties 1 (Or.inl rfl)).1
  nlinarith [norm_nonneg firstRepBasePointAtOne]

theorem norm_le_add_framedDistSeedOrbit (x : RealFourSpace) (v : MatterSpace) : ‖v‖ ≤ 7 / 4 + framedDistSeedOrbit x v := by
  rw [framedDistSeedOrbit_eq]
  set w := bifundamentalDoubletFirstRep.positiveAction (rotationLift (-(Complex.arg (planeComplexCoord x) / 2)) 1) v
  have hw : ‖w‖ = ‖v‖ := norm_positiveAction_rotationLift _ _
  have : ‖w‖ - 7 / 4 ≤ distSeedOrbit w := by
    unfold distSeedOrbit
    refine (le_infDist seedOrbit_nonempty).2 fun y hy => ?_
    obtain ⟨g, hg, rfl⟩ := hy
    rw [dist_eq_norm]
    have h1 : ‖bifundamentalDoubletFirstRep.groupAction g firstRepBasePointAtOne‖ ≤ 7 / 4 := by rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction hg]; exact norm_firstRepBasePointAtOne_le
    have h2 := norm_sub_norm_le w (bifundamentalDoubletFirstRep.groupAction g firstRepBasePointAtOne)
    linarith
  linarith

theorem framedDistSeedOrbit_branchedFrameChange (y : Fin 4 → ℝ) (x : RealFourSpace) (v : MatterSpace) : framedDistSeedOrbit x (bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y (planeComplexCoord x)) v) = distSeedOrbit v := by
  rw [framedDistSeedOrbit_eq]
  have e1 : branchedFrameChange y (planeComplexCoord x) = rotationLift (Complex.arg (planeComplexCoord x) / 2) 1 * rotationLift 0 (torusExp (-(3 / 2 : ℝ) • y) (Complex.arg (planeComplexCoord x))) := by
    rw [← rotationLift_add_mul, add_zero, one_mul]; rfl
  rw [e1, positiveAction_mul_apply, ← positiveAction_mul_apply, ← rotationLift_one_add, neg_add_cancel, rotationLift_zero_one, positiveAction_one_apply, rotationLift_zero, positiveAction_mk_one_one_eq_groupAction,
    distSeedOrbit_groupAction (torusExp_mem_unitary _ _)]

variable [hM : Fact BranchedCoverMetricProperties]

theorem continuousOn_framedDistSeedOrbit : ContinuousOn (fun p : RealFourSpace × MatterSpace => framedDistSeedOrbit p.1 p.2) {p | planeComplexCoord p.1 ≠ 0} := by
  intro p₀ hp₀
  refine ContinuousAt.continuousWithinAt ?_
  set β := Complex.arg (planeComplexCoord p₀.1)
  have hC := hM.out.2.2.2 β
  set U := {u : ℂ | u * Complex.exp (-β * Complex.I) ∈ Complex.slitPlane}
  have hU : IsOpen U := Complex.isOpen_slitPlane.preimage (continuous_id.mul continuous_const)
  have hu : planeComplexCoord p₀.1 ∈ U := by
    show planeComplexCoord p₀.1 * Complex.exp (-β * Complex.I) ∈ Complex.slitPlane
    have h2 := Complex.norm_mul_exp_arg_mul_I (planeComplexCoord p₀.1)
    have : planeComplexCoord p₀.1 * Complex.exp (-β * Complex.I) = (‖planeComplexCoord p₀.1‖ : ℂ) := by
      conv_lhs => rw [← h2]
      rw [mul_assoc, ← Complex.exp_add]; simp [β]
    rw [this]; exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 hp₀)
  have hpz : Continuous (fun p : RealFourSpace × MatterSpace => planeComplexCoord p.1) := complexCoordCLM.continuous.comp continuous_fst
  set W := {p : RealFourSpace × MatterSpace | planeComplexCoord p.1 ∈ U}
  have hW : IsOpen W := hU.preimage hpz
  set a := fun u : ℂ => (β + Complex.arg (u * Complex.exp (-β * Complex.I))) / 2
  have hg : ContinuousOn (fun p : RealFourSpace × MatterSpace => distSeedOrbit (bifundamentalDoubletFirstRep.positiveAction (rotationLift (-a (planeComplexCoord p.1)) 1) p.2)) W := by
    have h1 : ContinuousOn (fun p : RealFourSpace × MatterSpace => a (planeComplexCoord p.1)) W :=
      hC.contDiffOn_arg.continuousOn.comp hpz.continuousOn (fun p hp => hp)
    have h2 : ContinuousOn (fun p : RealFourSpace × MatterSpace => bifundamentalDoubletFirstRep.positiveAction (rotationLift (-a (planeComplexCoord p.1)) 1)) W :=
      contDiff_positiveAction.continuous.comp_continuousOn (contDiff_rotationLift.continuous.comp_continuousOn h1.neg)
    exact (continuous_infDist_pt _).comp_continuousOn (h2.clm_apply continuousOn_snd)
  refine (hg.continuousAt (hW.mem_nhds hu)).congr ?_
  filter_upwards [hW.mem_nhds hu] with p hp
  obtain ⟨-, n, hα, -⟩ := exists_threeHalvesPow_rotate_eq_neg_one_zpow_mul β hp
  show distSeedOrbit _ = framedDistSeedOrbit p.1 p.2
  rw [framedDistSeedOrbit_eq]
  simp only [a] at hα ⊢
  rw [hα]
  have e : -(Complex.arg (planeComplexCoord p.1) / 2) = Real.pi * n + -(Complex.arg (planeComplexCoord p.1) / 2 + Real.pi * n) := by ring
  rw [e, rotationLift_one_add, positiveAction_mul_apply, distSeedOrbit_rotationLift_pi_mul_int]
end

end RotatedNonlinearity
end MonopoleEquations
