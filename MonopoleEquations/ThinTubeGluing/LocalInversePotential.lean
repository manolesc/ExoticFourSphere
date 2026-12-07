import MonopoleEquations.ThinTubeGluing.LocalInverseWithLift
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.CoveringPushforward
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {M : CompatibleMetric B}
  {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)
variable [Fact FrameChangeActionProperties] [Fact TubeChartRadiusProperties] [Fact CoverCoordinateDeckProperties] [Fact OrthonormalFrameIsTubeBackground]

theorem localInversePotential_eq_transitionPotential (hB : B.HasDiagonalTransitions) {c' : RealFourSpace → FieldSpace} (hc : IsDeckEquivariantField L ρ screwMotionLift c') {a b : Fin 𝒜.numCharts} {x y₂ : RealFourSpace}
    {V W V₂ W₂ : Set RealFourSpace} {k k₂ : RealFourSpace → SpinGaugeMonoid 2 2} {χ χ₂ : RealFourSpace → RealFourSpace}
    (h₁ : LocalInverseWithLift T a x V W k χ) (h₂ : LocalInverseWithLift T b y₂ V₂ W₂ k₂ χ₂) {φ : RealFourSpace → RealFourSpace} {hh : RealFourSpace → SpinGaugeMonoid 2 2}
    {Vφ : Set RealFourSpace} (hT : IsTransition (M.frame a) Vφ (M.frame b) (𝒜.chartTarget b) φ hh) (hVφ : IsOpen Vφ) (hxφ : x ∈ Vφ)
    (hφx : φ x = y₂) (hsym : ∀ y' ∈ Vφ, (𝒜.chart b).symm (φ y') = (𝒜.chart a).symm y')
    {W' : Set RealFourSpace} (hW' : IsOpen W') (hxW' : χ x ∈ W')
    (hL : T.DiagonalLift b W' (fun z => k z * hh (𝒜.chart a (T.coveringMap z)))) :
    localInversePotential (M := M) c' a k χ x = transitionPotential (M.frame a) φ hh (localInversePotential (M := M) c' b k₂ χ₂) x := by
  have ht := (Fact.out : TubeChartRadiusProperties) X 𝒜 B M Ω L ρ T hB
  have d₁ := h₁.liftAtPreimage x h₁.mem
  have d₂ := h₂.liftAtPreimage y₂ h₂.mem
  have hψ₁ : T.coveringMap (χ x) = (𝒜.chart a).symm x := d₁.chart_symm_eq.symm
  have d' : LiftAtPreimage T b y₂ (χ x) W' (fun z => k z * hh (𝒜.chart a (T.coveringMap z))) :=
    ⟨hxW', hW', hL, by rw [hψ₁, ← hsym x hxφ, hφx]; exact (𝒜.chart b).right_inv d₂.mem_chartTarget⟩
  obtain ⟨m, n, ε, hε, hx₂, hev⟩ := exists_deckTransform_of_liftAtPreimage T d' d₂
  obtain ⟨W₀, σ₀, o₀, hx₀, s₀, inj₀, -, -⟩ := ht.2.2.2.2.2.1 (χ₂ y₂) d₂.mem_tube
  have hcφ : ContinuousAt φ x := hT.isLocalIsometry.contDiffOn.continuousOn.continuousAt (hVφ.mem_nhds hxφ)
  have hcχ₂ : ContinuousAt χ₂ y₂ := h₂.contDiffOn.continuousOn.continuousAt (h₂.isOpen.mem_nhds h₂.mem)
  have hcχ : ContinuousAt χ x := h₁.contDiffOn.continuousOn.continuousAt (h₁.isOpen.mem_nhds h₁.mem)
  have hc1 : ContinuousAt (χ₂ ∘ φ) x := ContinuousAt.comp_of_eq hcχ₂ hcφ hφx
  have hc2 : ContinuousAt (L.deckTransform m n ∘ χ) x := ((deckTransform_smoothAction_preserves_threeHalvesRadius L).2.2.2 m n).continuous.continuousAt.comp hcχ
  have hxx : (χ₂ ∘ φ) x = χ₂ y₂ := by simp only [Function.comp_apply, hφx]
  have e3 : ∀ᶠ y' in 𝓝 x, φ y' ∈ V₂ := hcφ.preimage_mem_nhds (by rw [hφx]; exact h₂.isOpen.mem_nhds h₂.mem)
  have hmap : ∀ᶠ y' in 𝓝 x, χ₂ (φ y') = L.deckTransform m n (χ y') := by
    have e1 : ∀ᶠ y' in 𝓝 x, (χ₂ ∘ φ) y' ∈ W₀ :=
      hc1.preimage_mem_nhds (by rw [hxx]; exact o₀.mem_nhds hx₀)
    have e2 : ∀ᶠ y' in 𝓝 x, (L.deckTransform m n ∘ χ) y' ∈ W₀ :=
      hc2.preimage_mem_nhds (by simp only [Function.comp_apply]; rw [← hx₂]; exact o₀.mem_nhds hx₀)
    filter_upwards [e1, e2, e3, h₁.isOpen.mem_nhds h₁.mem, hVφ.mem_nhds hxφ] with y' a1 a2 a3 a4 a5
    apply inj₀ a1 a2
    have q1 : T.coveringMap (χ₂ (φ y')) = (𝒜.chart b).symm (φ y') := ((h₂.liftAtPreimage _ a3).chart_symm_eq).symm
    have q2 : T.coveringMap (χ y') = (𝒜.chart a).symm y' := ((h₁.liftAtPreimage _ a4).chart_symm_eq).symm
    have tt : χ y' ∈ tube ρ := (h₁.liftAtPreimage _ a4).mem_tube
    simp only [Function.comp_apply]
    rw [q1, hsym y' a5, ← q2]
    exact (T.eq_iff_exists_deckTransform _ tt _ (deckTransform_mem_tube tt m n)).2 ⟨m, n, rfl⟩
  have hkev := hcχ.tendsto.eventually hev
  have hev2 : ∀ᶠ y' in 𝓝 x, hh y' * star (k₂ (χ₂ (φ y'))) =
      diagonalGaugeElement (ε : ℍ) (ε : ℍ) * (star (k (χ y')) * screwMotionDiagonalLift m) := by
    filter_upwards [hkev, hmap, h₁.isOpen.mem_nhds h₁.mem, e3] with y' f1 f2 f3 f4
    have pt : 𝒜.chart a (T.coveringMap (χ y')) = y' := (h₁.liftAtPreimage y' f3).chart_coveringMap_eq
    have uk := (h₁.liftAtPreimage y' f3).mem_unitary
    have uk2 : k₂ (χ₂ (φ y')) ∈ unitary (SpinGaugeMonoid 2 2) := (h₂.liftAtPreimage _ f4).mem_unitary
    simp only [pt] at f1
    rw [← f2] at f1
    calc hh y' * star (k₂ (χ₂ (φ y'))) = star (k (χ y')) * (k (χ y') * hh y') * star (k₂ (χ₂ (φ y'))) := by
          rw [← mul_assoc (star (k (χ y'))), star_mul_self_of_mem_unitary uk, one_mul]
      _ = star (k (χ y')) * (diagonalGaugeElement (ε : ℍ) (ε : ℍ) * (screwMotionDiagonalLift m * k₂ (χ₂ (φ y')))) * star (k₂ (χ₂ (φ y'))) := by
          rw [f1]
      _ = star (k (χ y')) * diagonalGaugeElement (ε : ℍ) (ε : ℍ) * screwMotionDiagonalLift m := by
          simp only [mul_assoc]; rw [mul_star_self_of_mem_unitary uk2, mul_one]
      _ = diagonalGaugeElement (ε : ℍ) (ε : ℍ) * (star (k (χ y')) * screwMotionDiagonalLift m) := by
          rw [← diagonalGaugeElement_mul_comm hε, mul_assoc]
  obtain ⟨oU₂, Ti₂⟩ := h₂.isOpen_and_isTransition_inverse
  have oU₀ : IsOpen (Vφ ∩ φ ⁻¹' V₂) := hT.isLocalIsometry.contDiffOn.continuousOn.isOpen_inter_preimage hVφ h₂.isOpen
  have T0 : IsTransition (M.frame a) (Vφ ∩ φ ⁻¹' V₂) (M.frame b) V₂ φ hh :=
    isTransition_restrict hT oU₀ inter_subset_left h₂.isOpen (fun y' hy' => (h₂.liftAtPreimage y' hy').mem_chartTarget) fun y' hy' => hy'.2
  have C1 := ((Fact.out : TransitionGroupoidLaws).isTransition_comp_and_potential_comp T0 Ti₂).2 (potentialPart c') x ⟨hxφ, by rw [mem_preimage, hφx]; exact h₂.mem⟩
  have hpt : (χ₂ ∘ φ) x = (L.deckTransform m n ∘ χ) x := by rw [hxx, hx₂]; rfl
  have C2 := ((Fact.out : TransitionGroupoidLaws).transition_eq_of_isIneffectiveCentral (e := M.frame a) (ψ := L.deckTransform m n ∘ χ) (ψ' := χ₂ ∘ φ)
    (k := fun y' => star (k (χ y')) * screwMotionDiagonalLift m) (k' := fun y' => hh y' * star (k₂ (χ₂ (φ y'))))
    bifundamentalDoubletFirstRep_isQuaternionicUnitary (isIneffectiveCentral_diagonalGaugeElement_of_sign hε) hev2 hpt).1 (potentialPart c')
  obtain ⟨oU₁, Ti₁⟩ := h₁.isOpen_and_isTransition_inverse
  have Tdk : IsTransition branchedCoverMetric.orthonormalFrame (W ∩ (𝒜.chart a ∘ T.coveringMap) ⁻¹' V) branchedCoverMetric.orthonormalFrame (tube ρ) (L.deckTransform m n) (fun _ => screwMotionDiagonalLift m) :=
    isTransition_restrict (isDeckTransition L ρ m n) oU₁ (fun z hz => (d₁.diagonalLift.subset hz.1).1) (isOpen_tube ρ) subset_rfl
      fun z hz => deckTransform_mem_tube (d₁.diagonalLift.subset hz.1).1 m n
  have C3 := ((Fact.out : TransitionGroupoidLaws).isTransition_comp_and_potential_comp Ti₁ Tdk).2 (potentialPart c') x h₁.mem
  have C4 : transitionPotential (M.frame a) χ (fun y' => star (k (χ y'))) (transitionPotential branchedCoverMetric.orthonormalFrame (L.deckTransform m n) (fun _ => screwMotionDiagonalLift m) (potentialPart c')) x =
      transitionPotential (M.frame a) χ (fun y' => star (k (χ y'))) (potentialPart c') x :=
    transA_apply_eq_of_apply_eq _ _ _ (transitionPotential_deckTransform_eq_fst hc m n d₁.mem_tube)
  simp only [localInversePotential]
  rw [← C4, C3, ← C2, ← C1]
end

end MonopoleEquations.CoveringPushforward
