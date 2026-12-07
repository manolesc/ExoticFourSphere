import MonopoleEquations.ThinTubeGluing.PinnedSeedSolution
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LocalGluingCongr

theorem isOpen_tube [Fact CoverCoordinateDeckProperties] (ρ : ℝ) : IsOpen (tube ρ) := ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.1 ρ).1

theorem orthonormalFrame_isSmoothOn_tube [Fact CoverCoordinateDeckProperties] (ρ : ℝ) : branchedCoverMetric.orthonormalFrame.IsSmoothOn (tube ρ) :=
  isSmoothOn_mono (Fact.out : CoverCoordinateDeckProperties).1 (isOpen_tube ρ) (subset_univ _)

theorem mk_one_one_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : ((1 : ℍ), (1 : ℍ), g) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [Unitary.mem_iff] at hg ⊢
  exact ⟨Prod.ext (by simp) (Prod.ext (by simp) hg.1), Prod.ext (by simp) (Prod.ext (by simp) hg.2)⟩

theorem positiveAction_mul [Fact FrameChangeActionProperties] {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2))
    (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction (k * k') v = bifundamentalDoubletFirstRep.positiveAction k (bifundamentalDoubletFirstRep.positiveAction k' v) := by
  have h := ((Fact.out : FrameChangeActionProperties).1 k k' hk hk').1 (WithLp.toLp 2 (0, v))
  exact congrArg (fun w : FieldSpace => w.snd) h

theorem branchedFrameChange_mem_unitary [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (u : ℂ) : branchedFrameChange y u ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨-, -, -, -, hrot, -, -, -, -, htor, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact hrot _ _ (htor _ _)

theorem solvesOn_tube_fieldGaugeTransform_pullback [Fact CoverCoordinateDeckProperties] [Fact DeformationOperatorCalculus] [Fact RightHandSideProperties] [Fact OrthonormalFrameIsTubeBackground] [Fact PlaneLiftCompatibility]
    {L : DeckLattice} {ρ R₁ ρ₁ : ℝ} {Nz : ℂ → MatterSpace → EquationSpace} {Z : ℂ → FieldSpace} {H : RealFourSpace → GaugeAmbientAlgebra 2 2}
    (hR₁ : 1 ≤ R₁) (hNz : AnnularEquivariantPerturbation R₁ ρ₁ Nz) (hZ : ContDiff ℝ ∞ Z) (hsol : SolvesOn branchedCoverMetric.orthonormalFrame (rhsFromZetaFrame Nz) univ (pullback Z))
    (hH : IsSmoothUnitaryOn H (tube ρ)) :
    ContDiffOn ℝ ∞ (fieldGaugeTransform branchedCoverMetric.orthonormalFrame H (pullback Z)) (tube ρ) ∧ SolvesOn branchedCoverMetric.orthonormalFrame (rhsFromZetaFrame Nz) (tube ρ) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame H (pullback Z)) := by
  have hq := ((Fact.out : RightHandSideProperties).1 R₁ ρ₁ Nz hR₁ hNz)
  have hbg : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame (0 + rhsFromZetaFrame Nz) := hq.2.2.2.1 L ρ branchedCoverMetric.orthonormalFrame 0 ((Fact.out : OrthonormalFrameIsTubeBackground) L ρ)
  rw [zero_add] at hbg
  have hup := ((Fact.out : PlaneLiftCompatibility) Z hZ).1
  obtain ⟨-, -, -, -, -, hg⟩ := (Fact.out : DeformationOperatorCalculus).2 branchedCoverMetric.orthonormalFrame (tube ρ) (rhsFromZetaFrame Nz) (pullback Z) (orthonormalFrame_isSmoothOn_tube ρ)
    hq.1.contDiffOn hup.contDiffOn hbg.map_groupAction
  obtain ⟨h1, h2, -⟩ := hg H hH
  exact ⟨h1, h2 ⟨hup.contDiffOn, fun x _ => hsol.2 x (mem_univ x)⟩⟩

theorem fieldGaugeTransform_star_eq_pullback_of_mem_tube [Fact CoverCoordinateDeckProperties] [Fact DeformationOperatorCalculus] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {ρ : ℝ} {Z zU : ℂ → FieldSpace} {H : RealFourSpace → GaugeAmbientAlgebra 2 2}
    {ρ₁ J : ℝ} (hcore : ∀ u, ‖threeHalvesPow u‖ ≤ ρ₁ → Z u = zU u) (hJ : J + 1 ≤ ρ₁)
    (hρ : ρ₁ < ρ) (hH : IsSmoothUnitaryOn H (tube ρ)) (hup : ContDiff ℝ ∞ (pullback Z)) :
    ∀ x ∈ tube (J + 1), fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame H (pullback Z)) x = pullback zU x := by
  intro x hx
  have hxρ : x ∈ tube ρ := lt_trans (lt_of_lt_of_le hx hJ) hρ
  obtain ⟨-, -, -, -, -, hg⟩ := (Fact.out : DeformationOperatorCalculus).2 branchedCoverMetric.orthonormalFrame (tube ρ) 0 (pullback Z) (orthonormalFrame_isSmoothOn_tube ρ)
    (by simpa using contDiffOn_const) hup.contDiffOn (fun x _ g _ v => by simp)
  obtain ⟨-, -, -, hcomp, hgam, -⟩ := hg H hH
  rw [hcomp _ (isSmoothUnitaryOn_star hH) hxρ]
  have k2 : fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x) * H x) (pullback Z) x = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun _ => 1) (pullback Z) x := by
    apply fieldGaugeTransform_congr_of_eventuallyEq
    filter_upwards [(isOpen_tube ρ).mem_nhds hxρ] with x' hx'
    exact Unitary.star_mul_self_of_mem (hH.mem_unitary x' hx')
  rw [k2, (hgam 1 one_mem_ineffectiveKernel).2 hxρ]
  exact hcore _ (le_trans (le_of_lt hx) hJ)

theorem isCloseToModel_of_eq_of_radius_lt [Fact CoverCoordinateDeckProperties] {θ J ρ₁ : ℝ} {L : DeckLattice} {N₀ N : RealFourSpace → MatterSpace → EquationSpace} (hθ : 0 ≤ θ)
    (hm : L.mesh ≤ θ) (hJ : J + 1 ≤ ρ₁) (hN : ∀ x, threeHalvesRadius x < ρ₁ → N x = N₀ x) :
    IsCloseToModel 12 θ J N₀ L branchedCoverMetric.orthonormalFrame N := by
  refine ⟨hm, fun x _ j _ => ?_, fun x hx v j _ => ?_⟩
  · simp only [sub_self]
    rw [iteratedFDeriv_fun_zero]; simpa using hθ
  · have hsR : Continuous threeHalvesRadius := (Fact.out : CoverCoordinateDeckProperties).2.2.2.1
    have hxs : threeHalvesRadius x < ρ₁ := by linarith [hx.2.2]
    have hev : (fun p : RealFourSpace × MatterSpace => N p.1 p.2 - N₀ p.1 p.2) =ᶠ[𝓝 (x, v)] fun _ => 0 := by
      have ho : IsOpen {p : RealFourSpace × MatterSpace | threeHalvesRadius p.1 < ρ₁} := isOpen_lt (hsR.comp continuous_fst) continuous_const
      filter_upwards [ho.mem_nhds hxs] with p hp
      simp [hN p.1 hp]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev j).eq_of_nhds, iteratedFDeriv_fun_zero]
    simpa using hθ

theorem fieldGaugeTransform_near_seed_and_exists_slice [Fact CoverCoordinateDeckProperties] [Fact DeformationOperatorCalculus] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FrameChangeActionProperties] [Fact RotatingSeedProperties] [Fact PlaneLiftCompatibility]
    {ρ δ R θ ρ₁ : ℝ} {e : ℂ → BoundedPolynomialMap} {y : Fin 4 → ℝ} {zU Z : ℂ → FieldSpace} {w : ℂ → MatterSpace → EquationSpace}
    {H : RealFourSpace → GaugeAmbientAlgebra 2 2} (hy : y ∈ positiveClassTypes) (hcut : CutoffModelSolution e y δ R θ ρ₁ zU Z w) (hH : IsSmoothUnitaryOn H (tube ρ)) {x : RealFourSpace}
    (hx : x ∈ tube ρ) (hs : R - 2 ≤ threeHalvesRadius x) :
    ‖fieldGaugeTransform branchedCoverMetric.orthonormalFrame H (pullback Z) x - fieldGaugeTransform branchedCoverMetric.orthonormalFrame H (pullback (toBranchedFrame y hyperbolicProductSeed)) x‖ < δ ∧
    ∃ k ∈ unitary (SpinGaugeMonoid 2 2), ∃ φ ∈ normalSlice, (fieldGaugeTransform branchedCoverMetric.orthonormalFrame H (pullback (toBranchedFrame y hyperbolicProductSeed)) x).snd = bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne ∧
      (fieldGaugeTransform branchedCoverMetric.orthonormalFrame H (pullback Z) x - fieldGaugeTransform branchedCoverMetric.orthonormalFrame H (pullback (toBranchedFrame y hyperbolicProductSeed)) x).snd = bifundamentalDoubletFirstRep.positiveAction k φ := by
  obtain ⟨huni, hlt⟩ := hcut.isUnitaryGauge_near_seed x hs
  have hup := ((Fact.out : PlaneLiftCompatibility) Z hcut.contDiff).1
  obtain ⟨-, -, -, -, -, hg⟩ := (Fact.out : DeformationOperatorCalculus).2 branchedCoverMetric.orthonormalFrame (tube ρ) 0 (pullback Z) (orthonormalFrame_isSmoothOn_tube ρ)
    (by simpa using contDiffOn_const) hup.contDiffOn (fun x _ g _ v => by simp)
  obtain ⟨-, -, hpt, -⟩ := hg H hH
  have hdiff := (hpt x hx).2.2 (pullback (toBranchedFrame y hyperbolicProductSeed))
  have hK := mk_one_one_mem_unitary (hH.mem_unitary x hx)
  refine ⟨?_, ?_⟩
  · rw [← norm_neg, neg_sub, hdiff, ((Fact.out : FrameChangeActionProperties).1 _ _ hK hK).2.2.2.1, norm_sub_rev]
    exact hlt
  · obtain ⟨φ, hφ, -, hZs⟩ := huni
    have hseed : (pullback (toBranchedFrame y hyperbolicProductSeed) x).snd = bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y (planeComplexCoord x)) firstRepBasePointAtOne := ((Fact.out : RotatingSeedProperties) y hy).2.2.1 x
    have hk := mul_mem hK (branchedFrameChange_mem_unitary y (planeComplexCoord x))
    refine ⟨_, hk, φ, hφ, ?_, ?_⟩
    · show bifundamentalDoubletFirstRep.groupAction (H x) (pullback (toBranchedFrame y hyperbolicProductSeed) x).snd = _
      rw [hseed, positiveAction_mul hK (branchedFrameChange_mem_unitary y (planeComplexCoord x)), positiveAction_one_one_eq_act]
    · rw [WithLp.sub_snd]
      show bifundamentalDoubletFirstRep.groupAction (H x) (pullback Z x).snd - bifundamentalDoubletFirstRep.groupAction (H x) (pullback (toBranchedFrame y hyperbolicProductSeed) x).snd = _
      rw [hseed, hZs, positiveAction_mul hK (branchedFrameChange_mem_unitary y (planeComplexCoord x)), positiveAction_one_one_eq_act, map_add, map_add, add_sub_cancel_left]

end LocalGluingCongr
end MonopoleEquations
