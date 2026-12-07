import MonopoleEquations.PhaseTransitionEnergy.SecondRepresentationCouplingPath
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace SecondRepresentationComparison

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

theorem exists_isConnection [Fact ExistsConnection] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (M : CompatibleMetric B₁) : ∃ A, M.IsConnection A := by
  have hPE := @Fact.out ExistsConnection _
  exact hPE M (@Fact.out BifundamentalDoubletFirstRepIsQuaternionicUnitary _)

theorem exists_projInr_ne_zero_of_chargesGe [Fact QuarticMomentMapBoundOnStratum] [Fact CutoffDataDependOnlyOnFrames] [Fact MomentMapNormSqLowerBounds] [Fact ExistsConnection] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary]
    {C ηS : ℝ}
    (hS : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
      [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
      (M M' : CompatibleMetric B) {Ω : Set X} {ζ f : X → ℝ} {β ε ℓ : ℝ} {t : GaugeFactor 2 2 → ℝ} {c : Configuration 𝒜 2 2 RepresentationSpace},
      M.NearlyComplexCutoffData Ω ζ f C β ε ℓ → M.IsConformalRescaling M' f → (∀ a, ∀ x ∈ 𝒜.chartTarget a, -C ≤ (M'.frame a).scalarCurvature x) →
      β + ε ≤ ηS → 1 / C ≤ ℓ → (∀ φ, 0 ≤ t φ) → t (.inl 1) = 1 / 2 →
      (∀ w, 1 / 3 * ‖w‖ ^ 4 ≤ bifundamentalDoubletFirstRep.weightedMomentMapNormSq t w) →
      M'.IsSolution t 0 c → (∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ^ 4 ≤ bifundamentalDoubletFirstRep.weightedMomentMapNormSq t (c.matterField a x)) →
      M'.topologicalCharge (.inl 1) c.potential < ℓ)
    {B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (M M' : CompatibleMetric B₁) {Ω : Set X} {ζ f : X → ℝ} {β ε ℓ T : ℝ} (hT : 1 ≤ T)
    (hkv : M.NearlyComplexCutoffData Ω ζ f C β ε ℓ) (hconf : M.IsConformalRescaling M' f) (hscal : ∀ a, ∀ x ∈ 𝒜.chartTarget a, -C ≤ (M'.frame a).scalarCurvature x)
    (hβ : β + ε ≤ ηS) (hℓ : 1 / C ≤ ℓ)
    (hpot : ∀ A, M'.IsConnection A → (∀ j, ℓ ≤ M'.topologicalCharge (.inl j) A) ∧ ∀ b, 0 ≤ M'.topologicalCharge (.inr b) A)
    (s : ℝ) (B' : B₁.EquivalentOffFinite) (c : Configuration 𝒜 2 2 RepresentationSpace) (hsol : (M'.ofSameSpinTransitions B'.2.1).IsSolution (couplingPath T s) 0 c)
    (hge : M'.ChargesGe B' c.potential) : ∃ a, ∃ x ∈ 𝒜.chartTarget a, QuaternionInnerProductSpace.projInr (c.matterField a x) ≠ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨h0, h1, h2, h3⟩ := couplingPath_lower_bounds hT s
  have hD := @Fact.out CutoffDataDependOnlyOnFrames _
  have hkv' := (hD (Ω := Ω) (ζ := ζ) (f := f) M (M.ofSameSpinTransitions B'.2.1) rfl (fun a b x hx => (B'.2.1 a b x hx).1)).1 C β ε ℓ hkv
  have hStr := @Fact.out QuarticMomentMapBoundOnStratum _
  have hBM := @Fact.out MomentMapNormSqLowerBounds _
  have hnn : ∀ φ, 0 ≤ couplingPath T s φ := fun φ => (couplingPath_pos hT s φ).le
  have hlt := hS (M.ofSameSpinTransitions B'.2.1) (M'.ofSameSpinTransitions B'.2.1) hkv' (fun a x hx => hconf a x hx) (fun a x hx => hscal a x hx) hβ hℓ hnn h1
    (hBM.2.2 (couplingPath T s) h0 h1.ge h2 (by linarith)) hsol
    (fun a x hx => (hStr (couplingPath T s) h0 h1.ge h2 (hnn _) (c.matterField a x) (inr_eq_zero_of_projInr_eq_zero (hne a x hx))).1)
  obtain ⟨A, hA⟩ := exists_isConnection M'
  have e1 := hge A hA (.inl 1)
  have p1 := (hpot A hA).1 1
  linarith

theorem not_chargesGe_toSecondRepMetric [Fact CutoffDataDependOnlyOnFrames] [Fact ExistsConnection] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {C ηU lam T : ℝ}
    (hU : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
      [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜}
      (M M' : CompatibleMetric B) {Ω : Set X} {ζ f : X → ℝ} {β ε ℓ : ℝ} {t : GaugeFactor 2 2 → ℝ}
      {c : Configuration 𝒜 2 2 (QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2))},
      M.NearlyComplexCutoffData Ω ζ f C β ε ℓ → M.HasPhaseTransitionCost Ω ζ lam → M.IsConformalRescaling M' f →
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, -C ≤ (M'.frame a).scalarCurvature x) → β + ε ≤ ηU * lam →
      t (.inl 1) = 1 / 2 → T ≤ t (.inl 0) → T ≤ t (.inr 0) → T ≤ t (.inr 1) →
      M'.IsSolution t 0 c → M'.topologicalCharge (.inl 1) c.potential < ℓ)
    {B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (hsign : B₁.HasCocycleDefectIn {1, diagonalGaugeElement (-1) (-1)}) (M M' : CompatibleMetric B₁) {Ω : Set X}
    {ζ f : X → ℝ} {β ε ℓ : ℝ}
    (hkv : M.NearlyComplexCutoffData Ω ζ f C β ε ℓ) (hgap : M.HasPhaseTransitionCost Ω ζ lam) (hconf : M.IsConformalRescaling M' f)
    (hscal : ∀ a, ∀ x ∈ 𝒜.chartTarget a, -C ≤ (M'.frame a).scalarCurvature x) (hβ : β + ε ≤ ηU * lam)
    (hpot : ∀ A, M'.IsConnection A → (∀ j, ℓ ≤ M'.topologicalCharge (.inl j) A) ∧ ∀ b, 0 ≤ M'.topologicalCharge (.inr b) A)
    (B' : (toSecondRepBundle B₁ hsign).EquivalentOffFinite) (c : Configuration 𝒜 2 2 RepresentationSpace)
    (hsol : ((toSecondRepMetric hsign M').ofSameSpinTransitions B'.2.1).IsSolution (couplingPath T 0) 0 c) : ¬ (toSecondRepMetric hsign M').ChargesGe B' c.potential := by
  intro hge
  have hD := @Fact.out CutoffDataDependOnlyOnFrames _
  have hd := hD (Ω := Ω) (ζ := ζ) (f := f) M ((toSecondRepMetric hsign M).ofSameSpinTransitions B'.2.1) rfl (fun a b x hx => (B'.2.1 a b x hx).1)
  have z0 : T ≤ couplingPath T 0 (.inl 0) := (couplingPath_zero T).1.ge
  have zr0 : T ≤ couplingPath T 0 (.inr 0) := (couplingPath_zero T).2.1.ge
  have zr1 : couplingPath T 0 (.inr 1) = 3 + T := (couplingPath_zero T).2.2
  have c1 : ((toSecondRepMetric hsign M).ofSameSpinTransitions B'.2.1).IsConformalRescaling ((toSecondRepMetric hsign M').ofSameSpinTransitions B'.2.1) f :=
    fun a x hx => hconf a x hx
  have c2 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, -C ≤ ((((toSecondRepMetric hsign M').ofSameSpinTransitions B'.2.1).frame a).scalarCurvature x) :=
    fun a x hx => hscal a x hx
  have c3 : T ≤ couplingPath T 0 (.inr 1) := by rw [zr1]; linarith
  have hlt := hU (t := couplingPath T 0) (c := c) ((toSecondRepMetric hsign M).ofSameSpinTransitions B'.2.1) ((toSecondRepMetric hsign M').ofSameSpinTransitions B'.2.1) (hd.1 C β ε ℓ hkv)
    (hd.2 lam hgap) c1 c2 hβ (couplingPath_inl_one T 0) z0 zr0 c3 hsol
  obtain ⟨A, hA⟩ := exists_isConnection M'
  have h1 := hge A (toSecondRepMetric_isConnection hsign M' hA) (.inl 1)
  rw [toSecondRepMetric_topologicalCharge] at h1
  have h2 := (hpot A hA).1 1
  linarith

theorem not_chargeExceedsByOne [Fact CutoffDataDependOnlyOnFrames] [Fact ExistsConnection] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {C ηD : ℝ}
    (hDp : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
      [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
      (M M' : CompatibleMetric B) {Ω : Set X} {ζ f : X → ℝ} {β ε ℓ : ℝ} {c : Configuration 𝒜 2 2 RepresentationSpace},
      M.NearlyComplexCutoffData Ω ζ f C β ε ℓ → M.IsConformalRescaling M' f → (∀ a, ∀ x ∈ 𝒜.chartTarget a, -C ≤ (M'.frame a).scalarCurvature x) →
      β + ε ≤ ηD → M'.IsSolution firstRepCouplings 0 c →
      M'.topologicalCharge (.inl 0) c.potential + 2 * M'.topologicalCharge (.inl 1) c.potential + M'.topologicalCharge (.inr 0) c.potential +
        M'.topologicalCharge (.inr 1) c.potential / 3 < 3 * ℓ + 1 / 3)
    {B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (M M' : CompatibleMetric B₁) {Ω : Set X} {ζ f : X → ℝ} {β ε ℓ : ℝ}
    (hkv : M.NearlyComplexCutoffData Ω ζ f C β ε ℓ) (hconf : M.IsConformalRescaling M' f)
    (hscal : ∀ a, ∀ x ∈ 𝒜.chartTarget a, -C ≤ (M'.frame a).scalarCurvature x) (hβ : β + ε ≤ ηD)
    (hpot : ∀ A, M'.IsConnection A → (∀ j, ℓ ≤ M'.topologicalCharge (.inl j) A) ∧ ∀ b, 0 ≤ M'.topologicalCharge (.inr b) A)
    (B' : B₁.EquivalentOffFinite) (c : Configuration 𝒜 2 2 RepresentationSpace) (hsol : (M'.ofSameSpinTransitions B'.2.1).IsSolution firstRepCouplings 0 c) : ¬ M'.ChargeExceedsByOne B' c.potential := by
  rintro ⟨hge, g, hg⟩
  have hD := @Fact.out CutoffDataDependOnlyOnFrames _
  have hd := hD (Ω := Ω) (ζ := ζ) (f := f) M (M.ofSameSpinTransitions B'.2.1) rfl (fun a b x hx => (B'.2.1 a b x hx).1)
  have hlt := hDp (M.ofSameSpinTransitions B'.2.1) (M'.ofSameSpinTransitions B'.2.1) (hd.1 C β ε ℓ hkv) (fun a x hx => hconf a x hx)
    (fun a x hx => hscal a x hx) hβ hsol
  obtain ⟨A, hA⟩ := exists_isConnection M'
  have e00 := hge A hA (.inl 0)
  have e01 := hge A hA (.inl 1)
  have e10 := hge A hA (.inr 0)
  have e11 := hge A hA (.inr 1)
  have p0 := (hpot A hA).1 0
  have p1 := (hpot A hA).1 1
  have q0 := (hpot A hA).2 0
  have q1 := (hpot A hA).2 1
  have hg' := hg A hA
  match g, hg' with
  | .inl 0, h => linarith
  | .inl 1, h => linarith
  | .inr 0, h => linarith
  | .inr 1, h => linarith

end
end SecondRepresentationComparison

end MonopoleEquations
