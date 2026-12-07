import MonopoleEquations.ThinTubeGluing.UnitarizingGaugeSmoothness
import MonopoleEquations.ThinTubeGluing.GlobalGaugeFromKernelCocycle
import MonopoleEquations.ThinTubeGluing.DeckTransformTube
import MonopoleEquations.ThinTubeGluing.NormalizedModelSolutions
import MonopoleEquations.ThinTubeGluing.ContDiffUniformEstimates
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace UnitarizingGaugeMap
open PlanarFieldEquations DeckPeriodicTubeSolutions UnitaryDeviationRemoval FrameJetLinearization

set_option maxHeartbeats 1600000 in
theorem exists_deckGauge_to_seed_with_jet_bound [Fact RotatingSeedSliceProperties] [Fact NormalizedOneAddIsGaugeChart] [Fact LocallyConstantCocycleIsCoboundary] [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] [Fact RotatingSeedProperties]
    [Fact EquivariantJetBoxComparison] {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) :
    ∃ δ₅ > 0, δ₅ ≤ δ₀ ∧ ∀ R₁ R₂ e y δ R zU, δ ≤ δ₅ → IsNormalizedModelSolution R₁ R₂ e y δ R zU →
    ∀ (k : ℕ) (J θ' : ℝ), R + 2 ≤ J → 0 < θ' → ∃ θ > 0, ∀ (L : DeckLattice) (ρ : ℝ) (P P0 : RealFourSpace → FieldSpace)
      (G : RealFourSpace → GaugeAmbientAlgebra 2 2), J < ρ → L.mesh ≤ 1 → ContDiffOn ℝ ∞ P (tube ρ) → IsDeckEquivariantField L ρ screwMotionLift P →
      (∀ x ∈ tube ρ, R - 2 < threeHalvesRadius x → framedDistSeedOrbit x (P x).snd < δ₅) →
      (∀ x ∈ tube ρ, R - 2 < threeHalvesRadius x → (P0 x).snd = orbitProjectionInFrame δ₀ x (P x).snd) →
      (∀ x ∈ tube ρ, R - 2 < threeHalvesRadius x → P0 x = fieldSymmetryAction (rotationLift thirdTurnAngle screwMotionLift) (P0 (L.screwMotion x)) ∧ P0 x = P0 (L.translation x)) →
      (∀ p ∈ tube ρ, R - 2 < threeHalvesRadius p → ∃ (W : Set RealFourSpace) (u : RealFourSpace → GaugeAmbientAlgebra 2 2), IsOpen W ∧ p ∈ W ∧ W ⊆ tube ρ ∧
        IsSmoothUnitaryOn u W ∧ ∀ z ∈ W, fieldGaugeTransform branchedCoverMetric.orthonormalFrame u P0 z = pullback (toBranchedFrame y hyperbolicProductSeed) z) →
      IsDeckGaugeIntertwiner L J screwMotionLift (typeIsotropy y) G → JetNormLeOn (box 4 (J - 1)) (k + 1) θ (fieldGaugeTransform branchedCoverMetric.orthonormalFrame G P - pullback zU) →
      ∃ H : RealFourSpace → GaugeAmbientAlgebra 2 2, IsDeckGaugeIntertwiner L ρ (typeIsotropy y) screwMotionLift H ∧
        (∀ x ∈ tube ρ, R - 1 < threeHalvesRadius x → P0 x = fieldGaugeTransform branchedCoverMetric.orthonormalFrame H (pullback (toBranchedFrame y hyperbolicProductSeed)) x) ∧
        JetNormLeOn (box 4 (J - 1)) k θ' (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) P - pullback zU) := by
  obtain ⟨δ₁, hδ₁, K, hK, hU⟩ := (Fact.out : RotatingSeedSliceProperties)
  have hδ₀ : 0 < δ₀ := hT.radius_pos_and_le.1
  obtain ⟨δ₂, hδ₂d⟩ : ∃ δ₂ : ℝ, δ₂ = min δ₁ (δ₀ / (2 * K)) := ⟨_, rfl⟩
  have hδ₂ : 0 < δ₂ := by rw [hδ₂d]; exact lt_min hδ₁ (by positivity)
  have hδ₂₁ : δ₂ ≤ δ₁ := by rw [hδ₂d]; exact min_le_left _ _
  have hKδ₂ : K * δ₂ < δ₀ := by
    have h1 : δ₂ ≤ δ₀ / (2 * K) := by rw [hδ₂d]; exact min_le_right _ _
    have h2 : K * (δ₀ / (2 * K)) = δ₀ / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hK.le]
  refine ⟨min δ₀ (δ₂ / 4), lt_min hδ₀ (by positivity), min_le_left _ _, ?_⟩
  intro R₁ R₂ e y δ R zU hδ hM k J θ' hJ hθ'
  have hR : 6 ≤ R := by linarith [hM.radius_bounds.1, hM.radius_bounds.2.1, hM.radius_bounds.2.2]
  have hR3 : (3 : ℝ) ≤ R := by linarith
  have hδδ : δ ≤ δ₂ / 4 := hδ.trans (min_le_right _ _)
  obtain ⟨hsd, hhY, huni, hsdq, hgam, -, Xi, Ze, -, hZe, hZ0⟩ := hU y hM.type_mem_typical
  have hZ := fun x w hx hw => (hZ0 x w hx hw).2
  have hSY := (Fact.out : RotatingSeedProperties) y hM.type_mem_typical
  have hz : ContDiff ℝ ∞ (pullback zU) := hM.isEquivariantFiniteDefectSolution.contDiff.comp contDiff_complexCoord
  have hzU : ∀ x, R - 2 ≤ threeHalvesRadius x → (pullback zU x).snd - rotatingSeedOfType y x ∈ seedSlice y x ∧ ‖(pullback zU x).snd - rotatingSeedOfType y x‖ < δ :=
    fun x hx => (huni δ x _).1 (hM.isUnitaryGauge_far x hx).1
  have hzD : ∀ x, (x, (pullback zU x).snd) ∈ unitarizingDomain R δ₂ y := by
    intro x
    by_cases hs : threeHalvesRadius x < R - 2
    · exact Or.inl hs
    · exact Or.inr ⟨by linarith, (hzU x (by linarith)).2.trans_le (by linarith)⟩
  have hz0 : ∀ x, unitarizingGroupMap R y Ze (x, (pullback zU x).snd) = 1 := by
    intro x
    have hP : unitarizingMap R y Ze (x, (pullback zU x).snd) = 0 := by
      by_cases hs : threeHalvesRadius x ≤ R - 2
      · exact unitarizingMap_eq_zero_of_le hs
      · have hpz : planeComplexCoord x ≠ 0 := complexCoord_ne_zero_of_threeHalvesRadius_pos (by linarith)
        have hw := hzU x (by linarith)
        have hw1 : ‖(pullback zU x).snd - rotatingSeedOfType y x‖ < δ₁ := hw.2.trans_le (by linarith)
        have e0 := (hZ x _ hpz hw1).2.2.2 0 (by rw [norm_zero]; positivity) (by
          rw [(Fact.out : NormalizedOneAddIsGaugeChart).2.1, bifundamentalDoubletFirstRep_groupAction_one, add_sub_cancel_left]; exact hw.1)
        show radialCutoff R x • Ze (x, (pullback zU x).snd - rotatingSeedOfType y x) = 0
        rw [← e0, smul_zero]
    show normalizedOneAdd (unitarizingMap R y Ze (x, (pullback zU x).snd)) = 1
    rw [hP, (Fact.out : NormalizedOneAddIsGaugeChart).2.1]
  obtain ⟨θj, hθj, hjets⟩ := exists_iteratedFDerivNormLe_fieldGaugeTransform_sub hR3 hδ₂₁ hsd hZe hz hz0 hzD k (J - 1) θ' hθ'
  refine ⟨min θj (δ₂ / 4), lt_min hθj (by positivity), ?_⟩
  intro L ρ P P0 G hJρ hmesh hP hPX hdS hP0 hP0X hloc hG hjG
  have hTTJ : tube J ⊆ tube ρ := fun x hx => show threeHalvesRadius x < ρ from lt_trans hx hJρ
  have hGU := hG.isSmoothUnitaryOn
  obtain ⟨γz, hγz, γm, hγm, hGeq⟩ := hG.exists_kernel_intertwining
  obtain ⟨c, hcd⟩ : ∃ c : RealFourSpace → FieldSpace, c = fieldGaugeTransform branchedCoverMetric.orthonormalFrame G P := ⟨_, rfl⟩
  have hc : ContDiffOn ℝ ∞ c (tube J) := by rw [hcd]; exact contDiffOn_fieldGaugeTransform (isOpen_tube J) hGU (hP.mono hTTJ)
  have hcs : ∀ x, (c x).snd = bifundamentalDoubletFirstRep.groupAction (G x) (P x).snd := fun x => by rw [hcd]; rfl
  have hwz : ∀ x ∈ tube J, planeComplexCoord x ≠ 0 → (c x).snd - rotatingSeedOfType y x =
      bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle (typeIsotropy y)) ((c (L.screwMotion x)).snd - rotatingSeedOfType y (L.screwMotion x)) := by
    intro x hx hpz
    rw [map_sub, ← (hsdq L x hpz).1, hcs, hcs]
    congr 1
    exact groupAction_snd_eq_positiveAction_rotationLift hγz (hGeq x hx).1 (hPX x (hTTJ hx)).1
  have hwm : ∀ x ∈ tube J, (c x).snd = (c (L.translation x)).snd := fun x hx => by
    rw [hcs, hcs]; exact groupAction_snd_eq_of_mem_ineffectiveKernel hγm (hGeq x hx).2 (hPX x (hTTJ hx)).2
  have hdzJ : ∀ x ∈ tube J, L.screwMotion x ∈ tube J := fun x hx => show threeHalvesRadius (L.screwMotion x) < J by rw [threeHalvesRadius_screwMotion]; exact hx
  have hdmJ : ∀ x ∈ tube J, L.translation x ∈ tube J := fun x hx => show threeHalvesRadius (L.translation x) < J by rw [threeHalvesRadius_translation]; exact hx
  have hdzρ : ∀ x ∈ tube ρ, L.screwMotion x ∈ tube ρ := fun x hx => show threeHalvesRadius (L.screwMotion x) < ρ by rw [threeHalvesRadius_screwMotion]; exact hx
  have hdmρ : ∀ x ∈ tube ρ, L.translation x ∈ tube ρ := fun x hx => show threeHalvesRadius (L.translation x) < ρ by rw [threeHalvesRadius_translation]; exact hx
  have hnear : ∀ x ∈ tube J, R - 2 ≤ threeHalvesRadius x → threeHalvesRadius x ≤ J - 1 → ‖(c x).snd - rotatingSeedOfType y x‖ < δ₂ := by
    have hu : IsDeckInvariant L J (fun x => if R - 2 ≤ threeHalvesRadius x then ‖(c x).snd - rotatingSeedOfType y x‖ else 0) := by
      intro x hx
      refine ⟨?_, ?_⟩
      · simp only [threeHalvesRadius_screwMotion]
        split_ifs with hs
        · rw [hwz x hx (complexCoord_ne_zero_of_threeHalvesRadius_pos (by linarith)), norm_positiveAction_rotationLift hhY]
        · rfl
      · simp only [threeHalvesRadius_translation]
        split_ifs with hs
        · rw [← hwm x hx, ← (hsdq L x (complexCoord_ne_zero_of_threeHalvesRadius_pos (by linarith))).2]
        · rfl
    have hb : ∀ x ∈ box 4 (J - 1), (if R - 2 ≤ threeHalvesRadius x then ‖(c x).snd - rotatingSeedOfType y x‖ else 0) < δ₂ := by
      intro x hx
      split_ifs with hs
      · have h1 : ‖c x - pullback zU x‖ ≤ min θj (δ₂ / 4) := by
          have := hjG x hx 0 (Nat.zero_le _)
          rw [norm_iteratedFDeriv_zero, ← hcd] at this
          exact this
        have h2 : ‖(c x).snd - (pullback zU x).snd‖ ≤ ‖c x - pullback zU x‖ := by
          have : (c x).snd - (pullback zU x).snd = (c x - pullback zU x).snd := rfl
          rw [this]; apply WithLp.norm_snd_le
        have h3 := (hzU x hs).2
        have h4 : ‖(c x).snd - rotatingSeedOfType y x‖ ≤ ‖(c x).snd - (pullback zU x).snd‖ + ‖(pullback zU x).snd - rotatingSeedOfType y x‖ := by
          rw [← sub_add_sub_cancel (c x).snd (pullback zU x).snd (rotatingSeedOfType y x)]; exact norm_add_le _ _
        linarith [min_le_right θj (δ₂ / 4)]
      · exact hδ₂
    intro x hx hs1 hs2
    have := lt_on_tube_of_isDeckInvariant_of_lt_on_box hmesh hu hb x hx hs2
    simpa [hs1] using this
  obtain ⟨U0, hU0d⟩ : ∃ U0 : Set RealFourSpace, U0 = {x | x ∈ tube J ∧ (x, (c x).snd) ∈ unitarizingDomain R δ₂ y} := ⟨_, rfl⟩
  have hU0o : IsOpen U0 := by
    have hcont : ContinuousOn (fun x => (x, (c x).snd)) (tube J) :=
      continuousOn_id.prodMk ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).continuous.comp_continuousOn hc.continuousOn)
    rw [hU0d]; exact hcont.isOpen_inter_preimage (isOpen_tube J) (isOpen_unitarizingDomain hR3 hsd)
  have hU0J : U0 ⊆ tube J := fun x hx => by rw [hU0d] at hx; exact hx.1
  have hU0D : ∀ x ∈ U0, (x, (c x).snd) ∈ unitarizingDomain R δ₂ y := fun x hx => by rw [hU0d] at hx; exact hx.2
  have hU0box : ∀ x ∈ tube ρ, threeHalvesRadius x ≤ J - 1 → x ∈ U0 := by
    intro x hx hs
    have hxJ : x ∈ tube J := show threeHalvesRadius x < J by linarith
    rw [hU0d]
    refine ⟨hxJ, ?_⟩
    by_cases h2 : threeHalvesRadius x < R - 2
    · exact Or.inl h2
    · exact Or.inr ⟨by linarith, hnear x hxJ (by linarith) hs⟩
  have hPhU : IsSmoothUnitaryOn (fun x => unitarizingGroupMap R y Ze (x, (c x).snd)) U0 :=
    ⟨(contDiffOn_unitarizingGroupMap hR3 hδ₂₁ hsd hZe).comp (contDiffOn_id.prodMk ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn
      (hc.mono hU0J))) hU0D, fun x _ => unitarizingGroupMap_mem_unitary _ _ _ _⟩
  have hGU0 : IsSmoothUnitaryOn G U0 := ⟨hGU.contDiffOn.mono hU0J, fun x hx => hGU.mem_unitary x (hU0J hx)⟩
  have hM0U : IsSmoothUnitaryOn (fun x => unitarizingGroupMap R y Ze (x, (c x).snd) * G x) U0 :=
    ⟨hPhU.contDiffOn.mul hGU0.contDiffOn, fun x hx => Submonoid.mul_mem _ (hPhU.mem_unitary x hx) (hGU0.mem_unitary x hx)⟩
  choose! Wf uf hWf using hloc
  let V : Option RealFourSpace → Set RealFourSpace := fun i => Option.elim i U0
    (fun p => {x | (p ∈ tube ρ ∧ R - 7 / 4 ≤ threeHalvesRadius p) ∧ x ∈ Wf p ∧ R - 2 + 1 / 16 < threeHalvesRadius x})
  let gg : Option RealFourSpace → RealFourSpace → GaugeAmbientAlgebra 2 2 := fun i => Option.elim i (fun x => unitarizingGroupMap R y Ze (x, (c x).snd) * G x) uf
  have hVo : ∀ i, IsOpen (V i) := by
    rintro (_ | p)
    · exact hU0o
    · show IsOpen {x | (p ∈ tube ρ ∧ R - 7 / 4 ≤ threeHalvesRadius p) ∧ x ∈ Wf p ∧ R - 2 + 1 / 16 < threeHalvesRadius x}
      by_cases hp : p ∈ tube ρ ∧ R - 7 / 4 ≤ threeHalvesRadius p
      · have : {x | (p ∈ tube ρ ∧ R - 7 / 4 ≤ threeHalvesRadius p) ∧ x ∈ Wf p ∧ R - 2 + 1 / 16 < threeHalvesRadius x} =
            Wf p ∩ {x | R - 2 + 1 / 16 < threeHalvesRadius x} := by
          ext x; exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hp, h.1, h.2⟩⟩
        rw [this]
        exact (hWf p hp.1 (by linarith [hp.2])).1.inter (isOpen_lt continuous_const continuous_threeHalvesRadius)
      · have : {x | (p ∈ tube ρ ∧ R - 7 / 4 ≤ threeHalvesRadius p) ∧ x ∈ Wf p ∧ R - 2 + 1 / 16 < threeHalvesRadius x} = ∅ := by
          ext x; exact ⟨fun h => absurd h.1 hp, fun h => h.elim⟩
        rw [this]; exact isOpen_empty
  have hsub : ∀ i, V i ⊆ tube ρ := by
    rintro (_ | p) x hx
    · exact hTTJ (hU0J hx)
    · exact (hWf p hx.1.1 (by linarith [hx.1.2])).2.2.1 hx.2.1
  have hcov : ∀ x ∈ tube ρ, ∃ i, x ∈ V i := by
    intro x hx
    by_cases hs : threeHalvesRadius x ≤ J - 1
    · exact ⟨none, hU0box x hx hs⟩
    · exact ⟨some x, ⟨hx, by linarith⟩, (hWf x hx (by linarith)).2.1, by linarith⟩
  have hgU : ∀ i, IsSmoothUnitaryOn (gg i) (V i) := by
    rintro (_ | p)
    · exact hM0U
    · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · exact ((hWf p hx.1.1 (by linarith [hx.1.2])).2.2.2.1.contDiffOn x hx.2.1).mono (fun w hw => hw.2.1)
      · exact (hWf p hx.1.1 (by linarith [hx.1.2])).2.2.2.1.mem_unitary x hx.2.1
  have huniP : ∀ i, ∀ x ∈ V i, R - 2 + 1 / 16 < threeHalvesRadius x → bifundamentalDoubletFirstRep.groupAction (gg i x) (P0 x).snd = rotatingSeedOfType y x := by
    rintro (_ | p) x hx hs
    · have hxU : x ∈ U0 := hx
      have hxJ := hU0J hxU
      have hpz : planeComplexCoord x ≠ 0 := complexCoord_ne_zero_of_threeHalvesRadius_pos (by linarith)
      have hw : ‖(c x).snd - rotatingSeedOfType y x‖ < δ₂ := by
        rcases hU0D x hxU with h | h
        · exact absurd (show threeHalvesRadius x < R - 2 from h) (by linarith)
        · exact h.2
      have hchi : radialCutoff R x = 1 := radialCutoff_eq_one_of_le hs.le
      show bifundamentalDoubletFirstRep.groupAction (unitarizingGroupMap R y Ze (x, (c x).snd) * G x) (P0 x).snd = rotatingSeedOfType y x
      have hPh : unitarizingGroupMap R y Ze (x, (c x).snd) = normalizedOneAdd (Ze (x, (c x).snd - rotatingSeedOfType y x)) := by
        show normalizedOneAdd (radialCutoff R x • Ze (x, (c x).snd - rotatingSeedOfType y x)) = _
        rw [hchi, one_smul]
      rw [hPh, hP0 x (hTTJ hxJ) (by linarith)]
      obtain ⟨h1, h2, -⟩ := hZ x _ hpz (hw.trans_le hδ₂₁)
      refine groupAction_mul_orbitProjectionInFrame_eq_rotatingSeed hT huni ⟨h1, h2⟩ (hGU.mem_unitary x hxJ) ?_
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw.le hK.le) hKδ₂)
        ((hdS x (hTTJ hxJ) (by linarith)).trans_le (min_le_left _ _))
      rw [← hcs, add_sub_cancel]
    · have h := (hWf p hx.1.1 (by linarith [hx.1.2])).2.2.2.2 x hx.2.1
      have h2 := congrArg (fun v : FieldSpace => v.snd) h
      rw [hSY.2.2.1 x] at h2
      exact h2
  have hGc : ∀ i j, ∀ x ∈ V i ∩ V j, gg i x * star (gg j x) ∈ ineffectiveKernel := by
    intro i j x hx
    by_cases hs : R - 2 + 1 / 16 < threeHalvesRadius x
    · have hi := huniP i x hx.1 hs
      have hj := huniP j x hx.2 hs
      have hiu := (hgU i).mem_unitary x hx.1
      have hju := (hgU j).mem_unitary x hx.2
      refine hgam x (rotatingSeedOfType y x) _ (Submonoid.mul_mem _ hiu (Unitary.star_mem hju)) (isUnitaryGauge_rotatingSeed hδ₁ huni x) ?_
      rw [groupAction_mul_apply, ← hj, groupAction_star_groupAction hju, hi]; exact isUnitaryGauge_rotatingSeed hδ₁ huni x
    · have hi : i = none := by
        rcases i with _ | p
        · rfl
        · exact absurd hx.1.2.2 hs
      have hj : j = none := by
        rcases j with _ | p
        · rfl
        · exact absurd hx.2.2.2 hs
      subst hi hj
      rw [Unitary.mul_star_self_of_mem ((hgU none).mem_unitary x hx.1)]; exact one_mem_ineffectiveKernel
  obtain ⟨M, hMU, hMloc⟩ := exists_global_gauge_of_transition_mem_ineffectiveKernel V gg hVo hsub hcov hgU hGc
  have hHU : IsSmoothUnitaryOn (fun x => star (M x)) (tube ρ) :=
    ⟨contDiff_star.comp_contDiffOn hMU.contDiffOn, fun x hx => Unitary.star_mem (hMU.mem_unitary x hx)⟩
  have hVs : ∀ x ∈ tube ρ, R - 7 / 4 ≤ threeHalvesRadius x → x ∈ V (some x) := fun x hx hs =>
    ⟨⟨hx, hs⟩, (hWf x hx (by linarith)).2.1, by linarith⟩
  have hPsz : ∀ x ∈ tube J, threeHalvesRadius x ≤ J - 1 → unitarizingMap R y Ze (x, (c x).snd) =
      InfinitesimalGaugeAlgebra.adjointAction (typeIsotropy y) (unitarizingMap R y Ze (L.screwMotion x, (c (L.screwMotion x)).snd)) := by
    intro x hxJ hsJ
    by_cases h2 : threeHalvesRadius x ≤ R - 2
    · rw [unitarizingMap_eq_zero_of_le (p := (x, (c x).snd)) h2,
        unitarizingMap_eq_zero_of_le (p := (L.screwMotion x, (c (L.screwMotion x)).snd)) (show threeHalvesRadius (L.screwMotion x) ≤ R - 2 by rw [threeHalvesRadius_screwMotion]; exact h2), map_zero]
    · have hpz : planeComplexCoord x ≠ 0 := complexCoord_ne_zero_of_threeHalvesRadius_pos (by linarith)
      have hpz' : planeComplexCoord (L.screwMotion x) ≠ 0 := complexCoord_ne_zero_of_threeHalvesRadius_pos (by rw [threeHalvesRadius_screwMotion]; linarith)
      have hw' : ‖(c (L.screwMotion x)).snd - rotatingSeedOfType y (L.screwMotion x)‖ < δ₁ :=
        (hnear (L.screwMotion x) (hdzJ x hxJ) (by rw [threeHalvesRadius_screwMotion]; linarith) (by rw [threeHalvesRadius_screwMotion]; linarith)).trans_le hδ₂₁
      show radialCutoff R x • Ze (x, (c x).snd - rotatingSeedOfType y x) =
        InfinitesimalGaugeAlgebra.adjointAction (typeIsotropy y) (radialCutoff R (L.screwMotion x) • Ze (L.screwMotion x, (c (L.screwMotion x)).snd - rotatingSeedOfType y (L.screwMotion x)))
      rw [hwz x hxJ hpz, unitarizer_positiveAction_eq_adjointAction hhY hK hZ hpz hpz' (hsdq L x hpz).1 hw', map_smul, radialCutoff_screwMotion]
  have hPsm : ∀ x ∈ tube J, threeHalvesRadius x ≤ J - 1 → unitarizingMap R y Ze (L.translation x, (c (L.translation x)).snd) = unitarizingMap R y Ze (x, (c x).snd) := by
    intro x hxJ hsJ
    by_cases h2 : threeHalvesRadius x ≤ R - 2
    · rw [unitarizingMap_eq_zero_of_le (p := (x, (c x).snd)) h2,
        unitarizingMap_eq_zero_of_le (p := (L.translation x, (c (L.translation x)).snd)) (show threeHalvesRadius (L.translation x) ≤ R - 2 by rw [threeHalvesRadius_translation]; exact h2)]
    · have hpz : planeComplexCoord x ≠ 0 := complexCoord_ne_zero_of_threeHalvesRadius_pos (by linarith)
      have hpz' : planeComplexCoord (L.translation x) ≠ 0 := complexCoord_ne_zero_of_threeHalvesRadius_pos (by rw [threeHalvesRadius_translation]; linarith)
      have hw : ‖(c x).snd - rotatingSeedOfType y x‖ < δ₁ := (hnear x hxJ (by linarith) hsJ).trans_le hδ₂₁
      show radialCutoff R (L.translation x) • Ze (L.translation x, (c (L.translation x)).snd - rotatingSeedOfType y (L.translation x)) = radialCutoff R x • Ze (x, (c x).snd - rotatingSeedOfType y x)
      rw [radialCutoff_translation, ← hwm x hxJ, ← (hsdq L x hpz).2, unitarizer_eq_of_rotatingSeed_eq hK hZ hpz' hpz (hsdq L x hpz).2.symm hw]
  have hEqG : IsDeckGaugeIntertwiner L ρ (typeIsotropy y) screwMotionLift (fun x => star (M x)) := by
    refine isDeckGaugeIntertwiner_of_mem_ineffectiveKernel screwMotionLift_mem_unitary hHU hHU.contDiffOn.continuousOn ?_ ?_
    · intro x hx
      simp only [star_star]
      by_cases hs : R - 7 / 4 ≤ threeHalvesRadius x
      · have hs' : R - 7 / 4 ≤ threeHalvesRadius (L.screwMotion x) := by rw [threeHalvesRadius_screwMotion]; exact hs
        have hx1 := hVs x hx hs
        have hx2 := hVs (L.screwMotion x) (hdzρ x hx) hs'
        obtain ⟨γ1, hγ1, e1⟩ := hMloc (some x) x hx1
        obtain ⟨γ2, hγ2, e2⟩ := hMloc (some (L.screwMotion x)) (L.screwMotion x) hx2
        rw [e1.self_of_nhds, e2.self_of_nhds]
        refine defect_mul_left_mem_ineffectiveKernel hγ1 hγ2 (unitaryGaugeDefect_mem_ineffectiveKernel_of_rotation hδ₁ huni hgam ((hgU _).mem_unitary x hx1) ((hgU _).mem_unitary _ hx2) hhY screwMotionLift_mem_unitary
          (huniP (some x) x hx1 (by linarith)) (huniP (some (L.screwMotion x)) (L.screwMotion x) hx2 (by linarith))
          (by rw [(hP0X x hx (by linarith)).1]; rfl) (hsdq L x (complexCoord_ne_zero_of_threeHalvesRadius_pos (by linarith))).1)
      · have hsJ : threeHalvesRadius x ≤ J - 1 := by linarith
        have hxJ : x ∈ tube J := show threeHalvesRadius x < J by linarith
        have hx1 : x ∈ V none := hU0box x hx hsJ
        have hx2 : L.screwMotion x ∈ V none := hU0box (L.screwMotion x) (hdzρ x hx) (by rw [threeHalvesRadius_screwMotion]; exact hsJ)
        obtain ⟨γ1, hγ1, e1⟩ := hMloc none x hx1
        obtain ⟨γ2, hγ2, e2⟩ := hMloc none (L.screwMotion x) hx2
        rw [e1.self_of_nhds, e2.self_of_nhds]
        exact defect_mul_left_mem_ineffectiveKernel hγ1 hγ2 (normalizedOneAdd_defect_mem_ineffectiveKernel_of_rotation hγz hhY screwMotionLift_mem_unitary (hGeq x hxJ).1 (hGU.mem_unitary x hxJ) (hPsz x hxJ hsJ))
    · intro x hx
      simp only [star_star]
      by_cases hs : R - 7 / 4 ≤ threeHalvesRadius x
      · have hs' : R - 7 / 4 ≤ threeHalvesRadius (L.translation x) := by rw [threeHalvesRadius_translation]; exact hs
        have hx1 := hVs x hx hs
        have hx2 := hVs (L.translation x) (hdmρ x hx) hs'
        obtain ⟨γ1, hγ1, e1⟩ := hMloc (some x) x hx1
        obtain ⟨γ2, hγ2, e2⟩ := hMloc (some (L.translation x)) (L.translation x) hx2
        rw [e1.self_of_nhds, e2.self_of_nhds]
        have hm' := huniP (some (L.translation x)) (L.translation x) hx2 (by linarith)
        rw [← (hP0X x hx (by linarith)).2] at hm'
        exact star_mul_mul_mem_ineffectiveKernel_of_mem hγ1 hγ2 (unitaryGaugeDefect_mem_ineffectiveKernel_of_eq hδ₁ huni hgam ((hgU _).mem_unitary x hx1) ((hgU _).mem_unitary _ hx2)
          (huniP (some x) x hx1 (by linarith)) hm' (hsdq L x (complexCoord_ne_zero_of_threeHalvesRadius_pos (by linarith))).2)
      · have hsJ : threeHalvesRadius x ≤ J - 1 := by linarith
        have hxJ : x ∈ tube J := show threeHalvesRadius x < J by linarith
        have hx1 : x ∈ V none := hU0box x hx hsJ
        have hx2 : L.translation x ∈ V none := hU0box (L.translation x) (hdmρ x hx) (by rw [threeHalvesRadius_translation]; exact hsJ)
        obtain ⟨γ1, hγ1, e1⟩ := hMloc none x hx1
        obtain ⟨γ2, hγ2, e2⟩ := hMloc none (L.translation x) hx2
        rw [e1.self_of_nhds, e2.self_of_nhds]
        refine star_mul_mul_mem_ineffectiveKernel_of_mem hγ1 hγ2 ?_
        show star (normalizedOneAdd (unitarizingMap R y Ze (x, (c x).snd)) * G x) * (normalizedOneAdd (unitarizingMap R y Ze (L.translation x, (c (L.translation x)).snd)) * G (L.translation x)) ∈ ineffectiveKernel
        rw [hPsm x hxJ hsJ]
        exact normalizedOneAdd_defect_mem_ineffectiveKernel_of_eq hγm (hGeq x hxJ).2 (hGU.mem_unitary x hxJ) _
  have hfar : ∀ x ∈ tube ρ, R - 1 < threeHalvesRadius x → P0 x = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (M x)) (pullback (toBranchedFrame y hyperbolicProductSeed)) x := by
    intro x hx hs
    have hx1 := hVs x hx (by linarith)
    obtain ⟨γ1, hγ1, e1⟩ := hMloc (some x) x hx1
    obtain ⟨hWo, hxW, -, huU, hga⟩ := hWf x hx (by linarith)
    obtain ⟨W', hW'd⟩ : ∃ W' : Set RealFourSpace, W' = Wf x ∩ {z | R - 2 < threeHalvesRadius z} := ⟨_, rfl⟩
    have hW'o : IsOpen W' := by rw [hW'd]; exact hWo.inter (isOpen_lt continuous_const continuous_threeHalvesRadius)
    have hxW' : x ∈ W' := by rw [hW'd]; exact ⟨hxW, show R - 2 < threeHalvesRadius x by linarith⟩
    have hW'W : W' ⊆ Wf x := by rw [hW'd]; exact inter_subset_left
    have hW'p : ∀ z ∈ W', planeComplexCoord z ≠ 0 := fun z hz => by
      rw [hW'd] at hz; exact complexCoord_ne_zero_of_threeHalvesRadius_pos (by linarith [show R - 2 < threeHalvesRadius z from hz.2])
    have huW' : IsSmoothUnitaryOn (uf x) W' := ⟨huU.contDiffOn.mono hW'W, fun z hz => huU.mem_unitary z (hW'W hz)⟩
    have hsU : IsSmoothUnitaryOn (fun z => star (uf x z)) W' :=
      ⟨contDiff_star.comp_contDiffOn huW'.contDiffOn, fun z hz => Unitary.star_mem (huW'.mem_unitary z hz)⟩
    have hS : ContDiffOn ℝ ∞ (pullback (toBranchedFrame y hyperbolicProductSeed)) W' :=
      hSY.1.comp contDiff_complexCoord.contDiffOn (fun z hz => hW'p z hz)
    have he : branchedCoverMetric.orthonormalFrame.IsSmoothOn W' := ⟨hW'o, branchedCoverMetric_orthonormalFrame_isSmoothOn.contDiffOn.mono (subset_univ _), fun z _ => branchedCoverMetric_orthonormalFrame_isSmoothOn.isInvertible z (mem_univ _)⟩
    have hH : (fun z => star (M z)) =ᶠ[𝓝 x] fun z => star γ1 * star (uf x z) := by
      filter_upwards [e1] with z hz
      rw [hz, star_mul]
      exact (mul_comm_of_mem_ineffectiveKernel (star_mem_ineffectiveKernel hγ1) _).symm
    rw [fieldGaugeTransform_congr branchedCoverMetric.orthonormalFrame _ hH, fieldGaugeTransform_ineffectiveKernel_mul branchedCoverMetric.orthonormalFrame (star_mem_ineffectiveKernel hγ1) _ (differentiableAt_of_contDiffOn_of_isOpen hsU.contDiffOn hW'o hxW') (hsU.mem_unitary x hxW')]
    refine eq_of_fieldGaugeTransform_eq branchedCoverMetric.orthonormalFrame (c' := fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun z => star (uf x z)) (pullback (toBranchedFrame y hyperbolicProductSeed))) (huW'.mem_unitary x hxW') ?_
    rw [hga x hxW, fieldGaugeTransform_comp_of_mul_eq branchedCoverMetric.orthonormalFrame hW'o he hS hsU huW' (t := fun _ => 1)
      (fun z hz => Unitary.mul_star_self_of_mem (huW'.mem_unitary z hz)) hxW', fieldGaugeTransform_one]
  have he0 : branchedCoverMetric.orthonormalFrame.IsSmoothOn U0 := ⟨hU0o, branchedCoverMetric_orthonormalFrame_isSmoothOn.contDiffOn.mono (subset_univ _), fun z _ => branchedCoverMetric_orthonormalFrame_isSmoothOn.isInvertible z (mem_univ _)⟩
  have hjet : JetNormLeOn (box 4 (J - 1)) k θ' (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (star (M x))) P - pullback zU) := by
    intro x hx j hj
    have hxρ : x ∈ tube ρ := show threeHalvesRadius x < ρ by linarith [hx.2.2]
    have hxU : x ∈ U0 := hU0box x hxρ hx.2.2
    obtain ⟨γ1, hγ1, e1⟩ := hMloc none x hxU
    have hJB := hjets c U0 hU0o (hc.mono hU0J) hU0D x hxU hx
      (fun i hi => by
        have := hjG x hx i hi
        rw [← hcd] at this
        exact this.trans (min_le_left _ _))
    have heq : (fun w => fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun w => unitarizingGroupMap R y Ze (w, (c w).snd)) c w - pullback zU w) =ᶠ[𝓝 x]
        (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (star (M x))) P - pullback zU) := by
      filter_upwards [e1.eventually_nhds, hU0o.mem_nhds hxU] with w hw hwU
      simp only [Pi.sub_apply, star_star]
      have hcomp := fieldGaugeTransform_comp_of_mul_eq branchedCoverMetric.orthonormalFrame hU0o he0 (hP.mono (hU0J.trans hTTJ)) hGU0 hPhU (t := gg none)
        (fun _ _ => rfl) hwU
      rw [← hcd] at hcomp
      rw [fieldGaugeTransform_congr branchedCoverMetric.orthonormalFrame P hw, fieldGaugeTransform_ineffectiveKernel_mul branchedCoverMetric.orthonormalFrame (g := gg none) hγ1 P (differentiableAt_of_contDiffOn_of_isOpen hM0U.contDiffOn hU0o hwU) (hM0U.mem_unitary w hwU),
        hcomp]
    exact iteratedFDerivNormLe_congr heq hJB j hj
  exact ⟨fun x => star (M x), hEqG, hfar, hjet⟩

end UnitarizingGaugeMap
end MonopoleEquations
