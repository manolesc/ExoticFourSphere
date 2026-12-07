import MonopoleEquations.ThinTubeGluing.LocalInversePotential
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.CoveringPushforward
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback

theorem apply_eq_fieldSymmetryAction_deckTransform [Fact FrameChangeActionProperties] [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ : ℝ} {c' : RealFourSpace → FieldSpace} (hc : IsDeckEquivariantField L ρ screwMotionLift c') :
    ∀ (m n : ℤ), ∀ x ∈ tube ρ, c' x = fieldSymmetryAction (screwMotionDiagonalLift m) (c' (L.deckTransform m n x)) := by
  have DU := screwMotionDiagonalLift_mem_unitary
  have AX := fun k k' (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2)) =>
    ((Fact.out : FrameChangeActionProperties).1 k k' hk hk').1
  exact eq_apply_deckTransform_of_equivariant (L := L) (ρ := ρ) c' (fun m u => fieldSymmetryAction (screwMotionDiagonalLift m) u)
    (fun u => by simp only [screwMotionDiagonalLift_zero]; exact (Fact.out : FrameChangeActionProperties).2.1 u)
    (fun m u => by rw [← screwMotionDiagonalLift_mul]; exact AX _ _ (DU m) (DU 1) u)
    (fun m u => by rw [sub_eq_add_neg, ← screwMotionDiagonalLift_mul]; exact AX _ _ (DU m) (DU (-1)) u)
    (fun u => by rw [← AX _ _ (DU _) (DU _), screwMotionDiagonalLift_mul]; norm_num; rw [screwMotionDiagonalLift_zero]; exact (Fact.out : FrameChangeActionProperties).2.1 u)
    (fun x hx => by rw [← rotationLift_screwMotionLift]; exact (hc x hx).1)
    (fun x hx => (hc x hx).2)

def liftedSpinor (c' : RealFourSpace → FieldSpace) (k : SpinGaugeMonoid 2 2) (x : RealFourSpace) : MatterSpace := bifundamentalDoubletFirstRep.positiveAction (star k) (c' x).snd

theorem liftedSpinor_isDeckInvariant [Fact FrameChangeActionProperties] [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ : ℝ} {c' : RealFourSpace → FieldSpace} (hc : IsDeckEquivariantField L ρ screwMotionLift c') :
    IsDeckInvariant (L := L) (ρ := ρ) (liftedSpinor c') := by
  intro m n ε hε x hx k hk
  have DU := screwMotionDiagonalLift_mem_unitary
  have e1 : star (screwMotionDiagonalLift m * k) * screwMotionDiagonalLift m = star k := by rw [star_mul, mul_assoc, star_mul_self_of_mem_unitary (DU m), mul_one]
  simp only [liftedSpinor]
  rw [apply_eq_fieldSymmetryAction_deckTransform hc m n x hx, star_mul, star_diagonalGaugeElement, ← diagonalGaugeElement_mul_comm hε, positiveAction_diagonalGaugeElement_mul hε]
  show bifundamentalDoubletFirstRep.positiveAction (star (screwMotionDiagonalLift m * k)) (bifundamentalDoubletFirstRep.positiveAction (screwMotionDiagonalLift m) (c' (L.deckTransform m n x)).snd) = _
  rw [← positiveAction_mul_apply, e1]

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {M : CompatibleMetric B}
  {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)
variable [Fact FrameChangeActionProperties] [Fact TubeChartRadiusProperties] [Fact CoverCoordinateDeckProperties] [Fact OrthonormalFrameIsTubeBackground] [Fact TwoFormDecomposition]

theorem localInversePotential_congr (hB : B.HasDiagonalTransitions) {c' : RealFourSpace → FieldSpace} (hc : IsDeckEquivariantField L ρ screwMotionLift c') {b : Fin 𝒜.numCharts} {y : RealFourSpace}
    {V W V₂ W₂ : Set RealFourSpace} {k k₂ : RealFourSpace → SpinGaugeMonoid 2 2} {χ χ₂ : RealFourSpace → RealFourSpace}
    (h₁ : LocalInverseWithLift T b y V W k χ) (h₂ : LocalInverseWithLift T b y V₂ W₂ k₂ χ₂) :
    localInversePotential (M := M) c' b k χ y = localInversePotential (M := M) c' b k₂ χ₂ y := by
  have hT := ((Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition (g := fun _ => (1 : GaugeAmbientAlgebra 2 2)) (M.frame_isSmoothOn b) contDiffOn_const
    (fun _ _ => one_mem _)).1
  have d := h₁.liftAtPreimage y h₁.mem
  have e : (fun z => k z * (fun x => ((1 : ℍ), (1 : ℍ), (fun _ => (1 : GaugeAmbientAlgebra 2 2)) x)) (𝒜.chart b (T.coveringMap z))) = k :=
    funext fun z => mul_one _
  have hL : T.DiagonalLift b W (fun z => k z * (fun x => ((1 : ℍ), (1 : ℍ), (fun _ => (1 : GaugeAmbientAlgebra 2 2)) x)) (𝒜.chart b (T.coveringMap z))) := by
    rw [e]; exact d.diagonalLift
  rw [localInversePotential_eq_transitionPotential T hB hc h₁ h₂ hT (𝒜.chart b).open_target d.mem_chartTarget rfl (fun _ _ => rfl) d.isOpen d.mem hL]
  exact transitionPotential_id_one (M.frame_isSmoothOn b) _ _

open Classical in
def pushforwardPotential (c' : RealFourSpace → FieldSpace) (b : Fin 𝒜.numCharts) (y : RealFourSpace) : CotangentTensor (InfinitesimalGaugeAlgebra 2 2) :=
  if h : ∃ V W k χ, LocalInverseWithLift T b y V W k χ then
    localInversePotential (M := M) c' b h.choose_spec.choose_spec.choose h.choose_spec.choose_spec.choose_spec.choose y else 0

theorem pushforwardPotential_eq_localInversePotential (hB : B.HasDiagonalTransitions) {c' : RealFourSpace → FieldSpace} (hc : IsDeckEquivariantField L ρ screwMotionLift c') {b : Fin 𝒜.numCharts} {y : RealFourSpace}
    {V W : Set RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid 2 2} {χ : RealFourSpace → RealFourSpace} (h : LocalInverseWithLift T b y V W k χ) :
    pushforwardPotential T c' b y = localInversePotential (M := M) c' b k χ y := by
  have hex : ∃ V W k χ, LocalInverseWithLift T b y V W k χ := ⟨V, W, k, χ, h⟩
  simp only [pushforwardPotential, dif_pos hex]
  exact localInversePotential_congr T hB hc hex.choose_spec.choose_spec.choose_spec.choose_spec h
end

end MonopoleEquations.CoveringPushforward
