import MonopoleEquations.ThinTubeGluing.SolutionCount
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.LocalConfigurationsAndPullback
import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
import MonopoleEquations.ThinTubeGluing.LocalSolutionMonotonicity
import MonopoleEquations.ThinTubeGluing.ModelGluingData
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LocalSolutionFamilies

variable {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} {θ₀ δ₂ δc K R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} {θe Rc : ℝ} {I : Type}
  {y : I → Fin 4 → ℝ} {z c' : I → ℂ → FieldSpace} {J r θ' ρ₀ ρ₁ θ₁ : ℝ} {Z : I → ℂ → FieldSpace} {w : I → ℂ → MatterSpace → EquationSpace}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ}
  {T : TubeCoveringChart S.metric Ω L ρ} {lam : X → ℝ} {δ θ : ℝ}

theorem hasAprioriEstimates_bounds (hM : ModelGluingData δ₀ n θ₀ δ₂ δc K R₁ R₂ e θe Rc I y z c' J r θ' ρ₀ ρ₁ θ₁ Z w)
    (hE : T.HasAprioriEstimates n lam δ K 4 θ₀ θ) (hθ : θ ≤ θ₁) :
    0 < θ ∧ L.mesh ≤ θ ∧ ρ₁ + 1 ≤ 1 / θ ∧ 1 / θ + 4 ≤ ρ := by
  obtain ⟨h0, h1, h2, -⟩ := hE.theta_pos_mesh_le_and_radius_bounds
  refine ⟨h0, h1, ?_, h2⟩
  have hρ : 0 < ρ₁ + 1 := by linarith [hM.tube_length_bounds.2.2.2, hM.radii_ordered.1]
  have h3 : θ ≤ 1 / (ρ₁ + 1) := hθ.trans hM.mesh_bound_pos.2.2
  rw [le_div_iff₀ hρ] at h3
  rw [le_div_iff₀ h0]
  linarith

theorem rhsFromZetaFrame_add_smul_eq_of_le {W : ℂ → MatterSpace → EquationSpace} (hw : AnnularEquivariantPerturbation ρ₁ (ρ₁ + 1) W) (t : ℝ) (x : RealFourSpace) (hx : threeHalvesRadius x ≤ ρ₁) :
    rhsFromZetaFrame ((1 : ℝ) • fibreCutoffPolynomial e + t • W) x = rhsFromZetaFrame (fibreCutoffPolynomial e) x := by
  funext v
  have h0 : W (threeHalvesPow (planeComplexCoord x)) (toZetaFrame x v) = 0 := hw.eq_zero_of_outside_annulus _ _ (Or.inl hx)
  simp only [rhsFromZetaFrame, Pi.add_apply, Pi.smul_apply, one_smul, h0, smul_zero, add_zero]

theorem exists_pushforward_perturbations [Fact TubeChartPushforwardExists] [Fact ExistsPushforwardPerturbation] (hM : ModelGluingData δ₀ n θ₀ δ₂ δc K R₁ R₂ e θe Rc I y z c' J r θ' ρ₀ ρ₁ θ₁ Z w)
    (hE : T.HasAprioriEstimates n lam δ K 4 θ₀ θ) (hθ : θ ≤ θ₁) :
    ∃ (Xe : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (Xw : I → 𝒜.LocalFamily (RepresentationSpace → EquationSpace)),
      (∀ N₀, IsEquivariantPointwisePerturbation B (fun _ => N₀) → IsEquivariantPointwisePerturbation B fun t => N₀ + t • Xe) ∧ IsEquivariantPointwisePerturbation B (fun _ => Xe) ∧
      ∀ i, (∀ N₀, IsEquivariantPointwisePerturbation B (fun _ => N₀) → IsEquivariantPointwisePerturbation B fun t => N₀ + t • Xw i) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        T.IsPushforward R₁ (ρ₁ + 1) (s • fibreCutoffPolynomial e + t • w i) (s • Xe + t • Xw i) ∧
        JetBoundedBy 12 (fun _ => 2) (s • fibreCutoffPolynomial e + t • w i) ∧ T.IsAdmissiblePerturbation 4 θ (s • Xe + t • Xw i) ∧
        ∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone (Rc - 1)) a, ∀ v, ‖fderiv ℝ ((s • Xe + t • Xw i) a x) v‖ ≤ θe := by
  have hD : B.HasDiagonalTransitions := hE.isAdapted.admissible.hasDiagonalTransitions
  obtain ⟨hθ0, -, hρ1, hρ⟩ := hasAprioriEstimates_bounds hM hE hθ
  obtain ⟨hR1, hR12, hR2c⟩ := hM.radii_ordered
  obtain ⟨hJρ, -, hcρ, hR1ρ⟩ := hM.tube_length_bounds
  obtain ⟨-, -, -, hP4⟩ := (Fact.out : TubeChartPushforwardExists) X 𝒜 B S.metric Ω L ρ T hD
  obtain ⟨Xe, hXe1, hXe2, hXe3, hXe4⟩ := hP4 R₁ R₂ (fibreCutoffPolynomial e) (by linarith) (by linarith) hM.cutoff_admissible
  have hPush : T.IsPushforward R₁ R₂ (fibreCutoffPolynomial e) Xe :=
    ⟨⟨by linarith, by linarith⟩, hM.cutoff_admissible, hXe2, hXe3, fun a y hy v hv => (hXe4 a y hy v).1 hv⟩
  have hw : ∀ i, ∃ Xw : 𝒜.LocalFamily (RepresentationSpace → EquationSpace), T.IsPushforward ρ₁ (ρ₁ + 1) (w i) Xw ∧
      (∀ N₀, IsEquivariantPointwisePerturbation B (fun _ => N₀) → IsEquivariantPointwisePerturbation B fun t => N₀ + t • Xw) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        T.IsPushforward R₁ (ρ₁ + 1) (s • fibreCutoffPolynomial e + t • w i) (s • Xe + t • Xw) ∧
        JetBoundedBy 12 (fun _ => 2) (s • fibreCutoffPolynomial e + t • w i) ∧ T.IsAdmissiblePerturbation 4 θ (s • Xe + t • Xw) ∧
        ∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone (Rc - 1)) a, ∀ v, ‖fderiv ℝ ((s • Xe + t • Xw) a x) v‖ ≤ θe := by
    intro i
    have hc := hM.model_cutoff i
    obtain ⟨om, hom1, hom2, hom3⟩ := hc.exists_l2_bound
    exact (Fact.out : ExistsPushforwardPerturbation) X 𝒜 B S Ω L ρ T hD R₁ R₂ ρ₁ θ θe Rc (fibreCutoffPolynomial e) (w i) (by linarith)
      (by linarith) hcρ (by linarith) hρ1 (by linarith) hM.perturbation_size_bounds.1 (by linarith [hM.perturbation_size_bounds.2.1, hM.tolerance_pos_le_half.2])
      hM.cutoff_admissible hc.perturbation_admissible hM.cutoff_jetBoundedBy hc.perturbation_jetBounded hM.perturbation_size_bounds.2.2.2 ⟨om, hom1, hom2, hom3.trans hM.perturbation_size_bounds.2.2.1⟩ Xe hPush
  choose Xw hXw using hw
  exact ⟨Xe, Xw, hXe1, hXe2, fun i => (hXw i).2⟩

theorem exists_isGaugeNearModel_of_isPerturbedSolution (hM : ModelGluingData δ₀ n θ₀ δ₂ δc K R₁ R₂ e θe Rc I y z c' J r θ' ρ₀ ρ₁ θ₁ Z w)
    (hE : T.HasAprioriEstimates n lam δ K 4 θ₀ θ) (hδ : δ ≤ δc) (hθ : θ ≤ θ₁) {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} {Nz : ℂ → MatterSpace → EquationSpace}
    (hPush : T.IsPushforward R₁ (ρ₁ + 1) Nz Xp) (hNz : ∀ x, threeHalvesRadius x ≤ ρ₁ → rhsFromZetaFrame Nz x = rhsFromZetaFrame (fibreCutoffPolynomial e) x)
    (hZB : JetBoundedBy 12 (fun _ => 2) Nz) (hX : T.IsAdmissiblePerturbation 4 θ Xp) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : c ∈ T.positiveClassDomain δ δ₂)
    (hs : S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) c) :
    ∃ i, IsGaugeNearModel J θ' (T.pullbackConfig c) (z i) ∧ (∃ H c₀, T.IsRealization (y i) (Rc - 1) H c₀) ∧ ∀ H c₀, T.IsRealization (y i) (Rc - 1) H c₀ →
      ∃ g, B.IsGaugeTransformation g ∧ IsUnitaryGaugeOver c₀ (S.metric.applyGauge g c) (T.farZone (Rc - 1)) δc ∧
        JetNormLeOn (box 4 J) 9 θ' (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig (S.metric.applyGauge g c)) - pullback (z i)) := by
  obtain ⟨hθ0, hmesh, hρ1, hρ⟩ := hasAprioriEstimates_bounds hM hE hθ
  obtain ⟨hR1, hR12, hR2c⟩ := hM.radii_ordered
  obtain ⟨hJρ, hρ0, hcρ, hR1ρ⟩ := hM.tube_length_bounds
  obtain ⟨hpull, hz⟩ := hM.isBoundedTubeZero_of_isPerturbedSolution X 𝒜 B S Ω L ρ T lam δ θ₀ θ hδ hθ (by linarith) hE R₁ (ρ₁ + 1) Nz Xp hPush hZB hX
  obtain ⟨hnear, hzer⟩ := hz c hc.1 hs
  refine hM.exists_model_near_of_isBoundedTubeZero X 𝒜 B S Ω L ρ T hE.isAdapted hE.simplyConnected (hmesh.trans hθ) (by linarith) c _ hc.1.1
    (fun x hx => ?_) (hzer hc.2) (near_mono hnear ?_ le_rfl)
  · have hx' : threeHalvesRadius x < ρ₀ + 1 := hx
    rw [hpull x (show threeHalvesRadius x < ρ by linarith)]
    exact hNz x (by linarith)
  · intro p hp
    have hp' : Rc - 2 < T.radius p := hp
    show R₁ - 1 ≤ T.radius p
    linarith

end LocalSolutionFamilies
end MonopoleEquations
