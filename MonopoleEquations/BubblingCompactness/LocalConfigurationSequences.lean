import MonopoleEquations.BubblingCompactness.SpinorInclusionJetBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalConfigurationLimit

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V}
  {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (κ : ℝ) {n : ℕ}
  (wd : Fin n → OperatorWord 𝒜 r s V)
  (ρN : InfinitesimalGaugeAlgebra r s →L[ℝ] PiLp 2 (fun _ : Fin n => DeformationDomainFiber r s V) →L[ℝ] PiLp 2 fun _ : Fin n => DeformationDomainFiber r s V)

def HasLocalCurvatureEstimates : Prop :=
  ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ R > 0, R ≤ 1 ∧ closedBall x R ⊆ 𝒜.chartTarget a ∧ ∃ (C : ℕ → ℝ → ℝ) (K : ℕ → ℝ) (κ' : ℝ),
    1 ≤ κ' ∧ ∀ B' z, BoundedStabilizedSolution 𝒟 p κ B' z →
    let e := (𝒟.metric z.time).frame a
    let ψ := (B'.metric 𝒟.metric z.time).wordValues p.shift z.configuration wd a
    (∀ k, FrameBoundedOn e (ball x R) k (K k)) ∧ ContDiffOn ℝ ∞ ψ (ball x R) ∧
    (∀ N, JetDensityInequalities C N e (ball x R) κ' (fieldSpinorJetNormSq ρN e (z.configuration.potential a) ψ)) ∧
    IntegrableOn (fun y => ∑ i, ∑ j, ‖fieldStrength e (z.configuration.potential a) y i j‖ ^ 2) (ball x R) ∧
    (∫ y in ball x R, ∑ i, ∑ j, ‖fieldStrength e (z.configuration.potential a) y i j‖ ^ 2) ≤ κ' ∧
    ∀ y ∈ ball x R, ‖ψ y‖ ≤ κ' ∧ κ ≤ κ' ∧ ‖sumCovariantDerivSq e (associatedConnection ρN (z.configuration.potential a)) ψ y‖ ≤
      κ' * (1 + √(fieldSpinorJetNormSq ρN e (z.configuration.potential a) ψ 0 y) * √(√(fieldSpinorJetNormSq ρN e (z.configuration.potential a) ψ 0 y)))

variable {ι : Type} {l : Ultrafilter ι} (Bn : ι → B.EquivalentOffFinite) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords)

def localConfigurationSeq (a : Fin 𝒜.numCharts) : ι → LocalConfiguration r s V := fun i => (𝒟.metric (z i).time).localConfiguration (z i).configuration a

def wordValuesSeq (a : Fin 𝒜.numCharts) : ι → RealFourSpace → PiLp 2 fun _ : Fin n => DeformationDomainFiber r s V :=
  fun i => ((Bn i).metric 𝒟.metric (z i).time).wordValues p.shift (z i).configuration wd a

theorem wordValuesSeq_apply (a : Fin 𝒜.numCharts) (i : ι) (y : RealFourSpace) (b : Fin n) :
    wordValuesSeq 𝒟 p wd Bn z a i y b = ((Bn i).metric 𝒟.metric (z i).time).wordValue p.shift (z i).configuration (wd b) a y := rfl

theorem localConfigurationSeq_frame (a : Fin 𝒜.numCharts) (i : ι) : (localConfigurationSeq 𝒟 p z a i).frame = (𝒟.metric (z i).time).frame a := rfl
theorem localConfigurationSeq_potential (a : Fin 𝒜.numCharts) (i : ι) : (localConfigurationSeq 𝒟 p z a i).potential = (z i).configuration.potential a := rfl
theorem localConfigurationSeq_spinor (a : Fin 𝒜.numCharts) (i : ι) : (localConfigurationSeq 𝒟 p z a i).spinor = (z i).configuration.matterField a := rfl
theorem localConfigurationSeq_domain (a : Fin 𝒜.numCharts) (i : ι) : (localConfigurationSeq 𝒟 p z a i).domain = 𝒜.chartTarget a := rfl

theorem wordValuesSeq_of_eq_field (a : Fin 𝒜.numCharts) (i : ι) (b0 : Fin n) (hb0 : wd b0 = .field) :
    (fun y => wordValuesSeq 𝒟 p wd Bn z a i y b0) = fun y => orthogonalSumMk ((localConfigurationSeq 𝒟 p z a i).spinor y) 0 := by
  funext y; rw [wordValuesSeq_apply, hb0, CompatibleMetric.wordValue]; rfl

variable {𝒟 p κ wd ρN Bn z}

set_option maxHeartbeats 1600000 in
theorem exists_ball_eventually_differentialInequalities {Lp : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V} (hLp : ∀ ξ, Lp ξ = P.infinitesimalActionDomain ξ)
    (hD : IsDiagonalOnCovariantJets Lp ρN) (hTL : HasLocalCurvatureEstimates 𝒟 p κ wd ρN) (hz : ∀ᶠ i in (l : Filter ι), BoundedStabilizedSolution 𝒟 p κ (Bn i) (z i))
    (b0 : Fin n) (hb0 : wd b0 = .field) (a : Fin 𝒜.numCharts) :
    ∀ x ∈ 𝒜.chartTarget a, ∃ R > 0, ∃ (C : ℕ → ℝ → ℝ) (κ₁ : ℝ), ∀ᶠ i in (l : Filter ι),
      ((localConfigurationSeq 𝒟 p z a i).restrict (ball x R)).IsSmooth ∧ ContDiffOn ℝ ∞ (wordValuesSeq 𝒟 p wd Bn z a i) (ball x R) ∧
      (∀ N, JetDensityInequalities C N (localConfigurationSeq 𝒟 p z a i).frame (ball x R) κ₁
        (fieldSpinorJetNormSq ρN (localConfigurationSeq 𝒟 p z a i).frame (localConfigurationSeq 𝒟 p z a i).potential (wordValuesSeq 𝒟 p wd Bn z a i))) ∧
      IntegrableOn (localConfigurationSeq 𝒟 p z a i).fieldStrengthNormSq (ball x R) ∧ (∫ y in ball x R, (localConfigurationSeq 𝒟 p z a i).fieldStrengthNormSq y) ≤ κ₁ ∧
      ∀ y ∈ ball x R, ‖(localConfigurationSeq 𝒟 p z a i).spinor y‖ ≤ κ₁ ∧ ‖wordValuesSeq 𝒟 p wd Bn z a i y‖ ≤ κ₁ ∧
        ‖selfDualFieldStrength (localConfigurationSeq 𝒟 p z a i).frame (localConfigurationSeq 𝒟 p z a i).potential y‖ ≤ κ₁ ∧
        (∀ k, (localConfigurationSeq 𝒟 p z a i).jetNormSq P k y ≤
          fieldSpinorJetNormSq ρN (localConfigurationSeq 𝒟 p z a i).frame (localConfigurationSeq 𝒟 p z a i).potential (wordValuesSeq 𝒟 p wd Bn z a i) k y) ∧
        ‖sumCovariantDerivSq (localConfigurationSeq 𝒟 p z a i).frame (associatedConnection ρN (localConfigurationSeq 𝒟 p z a i).potential) (wordValuesSeq 𝒟 p wd Bn z a i) y‖ ≤
          κ₁ * (1 + √(fieldSpinorJetNormSq ρN (localConfigurationSeq 𝒟 p z a i).frame (localConfigurationSeq 𝒟 p z a i).potential (wordValuesSeq 𝒟 p wd Bn z a i) 0 y) *
            √(√(fieldSpinorJetNormSq ρN (localConfigurationSeq 𝒟 p z a i).frame (localConfigurationSeq 𝒟 p z a i).potential (wordValuesSeq 𝒟 p wd Bn z a i) 0 y))) := by
  intro x hx
  obtain ⟨R, hR, -, hsub, C, K, κ', -, H⟩ := hTL a x hx
  have hbs : ball x R ⊆ 𝒜.chartTarget a := ball_subset_closedBall.trans hsub
  refine ⟨R, hR, C, κ', hz.mono fun i hi => ?_⟩
  have H1 := H (Bn i) (z i) hi
  obtain ⟨-, hψs, hboch, hint, hintle, hpt⟩ := H1
  have hcfg := hi.1.isSmoothConfiguration
  have he : ((𝒟.metric (z i).time).frame a).IsSmoothOn (ball x R) := (hboch 0).frame_isSmoothOn
  have hA : ContDiffOn ℝ ∞ ((z i).configuration.potential a) (ball x R) := (hcfg.isConnection.smooth a).mono hbs
  refine ⟨⟨he, hA, (hcfg.isSmoothSection.1 a).mono hbs⟩, hψs, hboch, hint, hintle, fun y hy => ?_⟩
  obtain ⟨hψy, hκ, hlap⟩ := hpt y hy
  have hyU : y ∈ 𝒜.chartTarget a := hbs hy
  obtain ⟨-, -, hΦb, -, -, -, hFb, -⟩ := hi
  have h1 : ‖(z i).configuration.matterField a y‖ ≤ κ := hΦb a y hyU
  have h2 : ‖selfDualFieldStrength ((𝒟.metric (z i).time).frame a) ((z i).configuration.potential a) y‖ ≤ κ := hFb a y hyU
  rw [localConfigurationSeq_spinor, localConfigurationSeq_frame, localConfigurationSeq_potential]
  refine ⟨h1.trans hκ, ?_, h2.trans hκ, fun k => ?_, ?_⟩
  · unfold wordValuesSeq; exact hψy
  · exact jetNormSq_le_fieldSpinorJetNormSq hLp hD he hA hψs hy b0 (wordValuesSeq_of_eq_field 𝒟 p wd Bn z a i b0 hb0) _ k
  · unfold wordValuesSeq; exact hlap

end

end LocalConfigurationLimit
end MonopoleEquations
