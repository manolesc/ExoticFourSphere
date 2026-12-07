import MonopoleEquations.ThinTubeGluing.PotentialSpinorPartJetNorms
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TruncatedGaugeCorrection

def shiftedRadialCutoff (R : ℝ) (x : RealFourSpace) : ℝ := Real.smoothTransition (threeHalvesRadius x - R - 1 / 2)

def spinorCorrection (Ze : RealFourSpace × MatterSpace → GaugeAlgebra) (y : Fin 4 → ℝ) (R : ℝ) (Ψ : RealFourSpace → MatterSpace) (x : RealFourSpace) : GaugeAlgebra :=
  if R < threeHalvesRadius x then shiftedRadialCutoff R x • Ze (x, Ψ x - rotatingSeedOfType y x) else 0

theorem isExactZeroNearModel_mono {y δ R θ θ' z N₀ L ρ e N c} (h : IsExactZeroNearModel y δ R θ z N₀ L ρ e N c) (hθ : θ ≤ θ') :
    IsExactZeroNearModel y δ R θ' z N₀ L ρ e N c :=
  ⟨h.isTubeBackground, h.frame_isSmoothOn, h.add_six_lt_radius, ⟨h.isCloseToModel.mesh_le.trans hθ, fun x hx j hj => (h.isCloseToModel.norm_iteratedFDeriv_frame_sub_le x hx j hj).trans hθ,
    fun x hx v j hj => (h.isCloseToModel.norm_iteratedFDeriv_rhs_sub_le x hx v j hj).trans hθ⟩, h.solvesOn, h.isDeckEquivariantField,
    fun x hx j hj => (h.jetNormLeOn_sub_pullback x hx j hj).trans hθ, h.isUnitaryGauge⟩

theorem inner_positiveAction_of_mem_unitary [Fact FrameChangeActionProperties] {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (a b : MatterSpace) :
    ⟪bifundamentalDoubletFirstRep.positiveAction k a, bifundamentalDoubletFirstRep.positiveAction k b⟫ = ⟪a, b⟫ :=
  let T : MatterSpace →ₗᵢ[ℝ] MatterSpace := ⟨(bifundamentalDoubletFirstRep.positiveAction k).toLinearMap, norm_positiveAction_of_mem_unitary hk⟩
  T.inner_map_map a b

theorem groupAction_mul_apply [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (g g' : GaugeAmbientAlgebra 2 2) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (g * g') v = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction g' v) := by
  rw [(Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary).groupAction_mul]; rfl

theorem groupAction_quaternionMul_apply [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (g : GaugeAmbientAlgebra 2 2) (a : ℍ) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul a v) = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.groupAction g v) := by
  have := congrArg (fun T : MatterSpace →L[ℝ] MatterSpace => T v) ((Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary).groupAction_commute_quaternionMul g a); exact this

theorem positiveAction_rotationLift_apply (α : ℝ) (h : GaugeAmbientAlgebra 2 2) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.positiveAction (rotationLift α h) v = bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-α / 2)) (bifundamentalDoubletFirstRep.groupAction h v) := rfl

theorem gaugeAction_positiveAction_rotationLift [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (α : ℝ) (ζ : GaugeAlgebra) (s : MatterSpace) :
    infinitesimalRepresentation ζ (bifundamentalDoubletFirstRep.positiveAction (rotationLift α h) s) = bifundamentalDoubletFirstRep.positiveAction (rotationLift α h) (infinitesimalRepresentation (InfinitesimalGaugeAlgebra.adjointAction (star h) ζ) s) := by
  have hV := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  rw [positiveAction_rotationLift_apply, positiveAction_rotationLift_apply]
  have h1 := congrArg (fun T : MatterSpace →L[ℝ] MatterSpace => T (bifundamentalDoubletFirstRep.groupAction h s)) (hV.infinitesimalAction_mul_quaternionMul_comm ζ (quaternionExpJ (-α / 2)))
  simp only [ContinuousLinearMap.mul_apply] at h1
  rw [h1]
  congr 1
  have h2 := congrArg (fun T : MatterSpace →L[ℝ] MatterSpace => T s) (hV.groupAction_mul_infinitesimalAction hh (InfinitesimalGaugeAlgebra.adjointAction (star h) ζ))
  simp only [ContinuousLinearMap.mul_apply] at h2
  rw [h2]
  have h3 : InfinitesimalGaugeAlgebra.adjointAction h (InfinitesimalGaugeAlgebra.adjointAction (star h) ζ) = ζ := by
    rw [← ContinuousLinearMap.mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.mul_star_self_of_mem hh, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
  rw [h3]

theorem groupAction_normalizedOneAdd_adjointAction_comm [Fact NormalizedOneAddIsGaugeChart] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (α : ℝ) (a : GaugeAlgebra)
    (Ψ : MatterSpace) : bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (InfinitesimalGaugeAlgebra.adjointAction h a)) (bifundamentalDoubletFirstRep.positiveAction (rotationLift α h) Ψ) =
      bifundamentalDoubletFirstRep.positiveAction (rotationLift α h) (bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd a) Ψ) := by
  obtain ⟨-, -, -, -, hNAd⟩ := (Fact.out : NormalizedOneAddIsGaugeChart)
  rw [hNAd h hh, positiveAction_rotationLift_apply, positiveAction_rotationLift_apply, groupAction_mul_apply, groupAction_mul_apply, groupAction_quaternionMul_apply, groupAction_quaternionMul_apply,
    ← groupAction_mul_apply (star h) h, Unitary.star_mul_self_of_mem hh, (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary).groupAction_one, groupAction_quaternionMul_apply]
  rfl

theorem inner_gaugeAction_positiveAction_eq_zero [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FrameChangeActionProperties] {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {s u : MatterSpace}
    (hu : ∀ ζ : GaugeAlgebra, ⟪infinitesimalRepresentation ζ s, u⟫ = 0) (ζ : GaugeAlgebra) :
    ⟪infinitesimalRepresentation ζ (bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle h) s), bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle h) u⟫ = 0 := by
  rw [gaugeAction_positiveAction_rotationLift hh, inner_positiveAction_of_mem_unitary (rotationLift_mem_unitary hh thirdTurnAngle)]; exact hu _

theorem radialCutoff_eq_zero_of_le {R : ℝ} {x : RealFourSpace} (h : threeHalvesRadius x ≤ R + 1 / 2) : shiftedRadialCutoff R x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem spinorCorrection_eq_zero_of_le {Ze : RealFourSpace × MatterSpace → GaugeAlgebra} {y : Fin 4 → ℝ} {R : ℝ} {Ψ : RealFourSpace → MatterSpace} {x : RealFourSpace} (h : threeHalvesRadius x ≤ R + 1 / 2) :
    spinorCorrection Ze y R Ψ x = 0 := by
  unfold spinorCorrection; split_ifs
  · rw [radialCutoff_eq_zero_of_le h, zero_smul]
  · rfl

theorem contDiffOn_spinorCorrection [Fact CoverCoordinateDeckProperties] {y : Fin 4 → ℝ} {δ₁ K : ℝ} {Ze : RealFourSpace × MatterSpace → GaugeAlgebra} (hA : SeedSliceProperties y δ₁ K Ze)
    {R : ℝ} (hR : 0 ≤ R) {V : Set RealFourSpace} {Ψ : RealFourSpace → MatterSpace} (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hdom : ∀ x ∈ V, R < threeHalvesRadius x → ‖Ψ x - rotatingSeedOfType y x‖ < δ₁) : ContDiffOn ℝ ∞ (spinorCorrection Ze y R Ψ) V := by
  obtain ⟨-, -, -, hsc, hss, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  by_cases hx1 : threeHalvesRadius x < R + 1 / 2
  · refine ⟨{x | threeHalvesRadius x < R + 1 / 2}, isOpen_lt hsc continuous_const, hx1, ?_⟩
    refine (contDiffOn_const (c := (0 : GaugeAlgebra))).congr fun x' hx' => spinorCorrection_eq_zero_of_le (le_of_lt hx'.2)
  · refine ⟨{x | R < threeHalvesRadius x}, isOpen_lt continuous_const hsc, show R < threeHalvesRadius x by linarith, ?_⟩
    have hpz : ∀ x' ∈ V ∩ {x | R < threeHalvesRadius x}, planeComplexCoord x' ≠ 0 := fun x' hx' =>
      complexCoord_ne_zero (lt_of_le_of_lt hR hx'.2)
    have hsub : V ∩ {x | R < threeHalvesRadius x} ⊆ {x | planeComplexCoord x ≠ 0} := hpz
    have hze : ContDiffOn ℝ ∞ (shiftedRadialCutoff R) (V ∩ {x | R < threeHalvesRadius x}) :=
      Real.smoothTransition.contDiff.comp_contDiffOn (((hss.mono hsub).sub contDiffOn_const).sub contDiffOn_const)
    have hZ : ContDiffOn ℝ ∞ (fun x' => Ze (x', Ψ x' - rotatingSeedOfType y x')) (V ∩ {x | R < threeHalvesRadius x}) := by
      refine hA.contDiffOn_sliceCorrection.comp (contDiffOn_id.prodMk ((hΨ.mono inter_subset_left).sub (hA.contDiffOn_rotatingSeed.mono hsub)))
        fun x' hx' => ⟨hpz x' hx', mem_ball_zero_iff.2 (hdom x' hx'.1 hx'.2)⟩
    refine (hze.smul hZ).congr fun x' hx' => ?_
    simp only [spinorCorrection, if_pos (show R < threeHalvesRadius x' from hx'.2)]
    rfl

theorem seedSlice_congr {y : Fin 4 → ℝ} {x x' : RealFourSpace} (h : rotatingSeedOfType y x = rotatingSeedOfType y x') : seedSlice y x = seedSlice y x' := by
  unfold seedSlice; rw [h]

theorem isDeckEquivariantGaugeAlgebra_spinorCorrection [Fact NormalizedOneAddIsGaugeChart] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FrameChangeActionProperties] [Fact CoverCoordinateDeckProperties] {y : Fin 4 → ℝ} {δ₁ K : ℝ}
    {Ze : RealFourSpace × MatterSpace → GaugeAlgebra} (hA : SeedSliceProperties y δ₁ K Ze) (hK : 0 < K) {R : ℝ} (hR : 0 ≤ R) {L : DeckLattice} {ρ' : ℝ}
    {Ψ : RealFourSpace → MatterSpace} (hΨ : ∀ x ∈ tube ρ', Ψ x = bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle (typeIsotropy y)) (Ψ (L.screwMotion x)) ∧ Ψ x = Ψ (L.translation x))
    (hdom : ∀ x ∈ tube ρ', R < threeHalvesRadius x → ‖Ψ x - rotatingSeedOfType y x‖ < δ₁) : IsDeckEquivariantGaugeAlgebra L ρ' (typeIsotropy y) (spinorCorrection Ze y R Ψ) := by
  intro x hx
  have hdk := (deckLattice_area_pos_mesh_pos_deckTransform L).2.2.2.2
  have hz : threeHalvesRadius (L.screwMotion x) = threeHalvesRadius x := (hdk 1 0 x).1
  have hm : threeHalvesRadius (L.translation x) = threeHalvesRadius x := (hdk 0 1 x).1
  have hxz : L.screwMotion x ∈ tube ρ' := by show threeHalvesRadius _ < ρ'; rw [hz]; exact hx
  have hxm : L.translation x ∈ tube ρ' := by show threeHalvesRadius _ < ρ'; rw [hm]; exact hx
  by_cases hs : R < threeHalvesRadius x
  · have hsz : R < threeHalvesRadius (L.screwMotion x) := by rw [hz]; exact hs
    have hsm : R < threeHalvesRadius (L.translation x) := by rw [hm]; exact hs
    have hpz : planeComplexCoord x ≠ 0 := complexCoord_ne_zero (by linarith)
    have hpzz : planeComplexCoord (L.screwMotion x) ≠ 0 := complexCoord_ne_zero (by linarith)
    have hpzm : planeComplexCoord (L.translation x) ≠ 0 := complexCoord_ne_zero (by linarith)
    have hw := hdom x hx hs
    have hwz := hdom _ hxz hsz
    have hwm := hdom _ hxm hsm
    obtain ⟨hsdz, hsdm⟩ := hA.rotatingSeed_eq_deck_transform L x hpz
    obtain ⟨hΨz, hΨm⟩ := hΨ x hx
    have hze_z : shiftedRadialCutoff R (L.screwMotion x) = shiftedRadialCutoff R x := by unfold shiftedRadialCutoff; rw [hz]
    have hze_m : shiftedRadialCutoff R (L.translation x) = shiftedRadialCutoff R x := by unfold shiftedRadialCutoff; rw [hm]
    simp only [spinorCorrection, if_pos hs, if_pos hsz, if_pos hsm, hze_z, hze_m]
    refine ⟨?_, ?_⟩
    · set w' := Ψ (L.screwMotion x) - rotatingSeedOfType y (L.screwMotion x)
      obtain ⟨hs', -, hn', -⟩ := hA.sliceCorrection_mem_seedSlice_unique _ w' hpzz hwz
      have hE : InfinitesimalGaugeAlgebra.adjointAction (typeIsotropy y) (Ze (L.screwMotion x, w')) = Ze (x, Ψ x - rotatingSeedOfType y x) := by
        refine (hA.sliceCorrection_mem_seedSlice_unique x _ hpz hw).2.2.2 _ ?_ ?_
        · rw [InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hA.typeIsotropy_mem_unitary]; exact hn'.trans (mul_le_mul_of_nonneg_left hwz.le hK.le)
        · have e1 : rotatingSeedOfType y x + (Ψ x - rotatingSeedOfType y x) = bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle (typeIsotropy y)) (rotatingSeedOfType y (L.screwMotion x) + w') := by
            rw [add_sub_cancel, hΨz]; congr 1; simp [w']
          rw [e1, groupAction_normalizedOneAdd_adjointAction_comm hA.typeIsotropy_mem_unitary, hsdz, ← map_sub]
          intro ζ
          show ⟪infinitesimalRepresentation ζ (rotatingSeedOfType y x), _⟫ = 0
          rw [hsdz]
          exact inner_gaugeAction_positiveAction_eq_zero hA.typeIsotropy_mem_unitary hs' ζ
      rw [← hE, map_smul]
    · have hw_eq : Ψ (L.translation x) - rotatingSeedOfType y (L.translation x) = Ψ x - rotatingSeedOfType y x := by rw [← hΨm, ← hsdm]
      rw [hw_eq]
      congr 1
      refine ((hA.sliceCorrection_mem_seedSlice_unique x _ hpz hw).2.2.2 _ ?_ ?_).symm
      · exact ((hA.sliceCorrection_mem_seedSlice_unique _ _ hpzm (hw_eq ▸ hwm)).2.2.1).trans (mul_le_mul_of_nonneg_left hw.le hK.le)
      · have := (hA.sliceCorrection_mem_seedSlice_unique _ _ hpzm (hw_eq ▸ hwm)).1
        rw [← hsdm, ← seedSlice_congr hsdm] at this
        exact this
  · have hsz : ¬ R < threeHalvesRadius (L.screwMotion x) := by rw [hz]; exact hs
    have hsm : ¬ R < threeHalvesRadius (L.translation x) := by rw [hm]; exact hs
    simp only [spinorCorrection, if_neg hs, if_neg hsz, if_neg hsm, map_zero, and_self]

end TruncatedGaugeCorrection
end MonopoleEquations
