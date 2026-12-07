import MonopoleEquations.CuspNeckDensities.ModulusChangeSpecification
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing

structure ParametrizedBaseChart (A : ℝ) (S : Set ℂ) (lat : ℤ → ℤ → ℂ) (be : ℂ → ℝ) (D : ℝ → HolomorphicFibreData) (C σ₀ : ℝ) (Wd : Set ℝ)
    (z₀ : ℂ) (m : ℝ) (ψ : ℂ → ℂ) (Zh ph : ℝ × ℂ → ℂ) (Uh bh : ℝ × ℂ → ℝ) (κ : ℂ → ℝ) : Prop where
  map_zero_eq_center : ψ 0 = z₀
  mapsTo_ball : MapsTo ψ (ball 0 1) S
  contDiffOn_phaseCorrection : ContDiffOn ℝ ∞ κ (ball 0 1)
  coord_eq_self_at_base : ∀ ξ ∈ ball (0 : ℂ) 1, Zh (σ₀, ξ) = ξ
  jetBoundedOn : JetBoundedOn 15 C (Wd ×ˢ ball 0 1) Zh ∧ JetBoundedOn 15 C (Wd ×ˢ ball 0 1) ph ∧ JetBoundedOn 15 C (Wd ×ˢ ball 0 1) Uh ∧
    JetBoundedOn 15 C (Wd ×ˢ ball 0 1) bh
  norm_le_mul_norm_fderiv_coord : ∀ σ ∈ Wd, ∀ ξ ∈ ball (0 : ℂ) 1, ∀ v, ‖v‖ ≤ C * ‖fderiv ℝ (fun y => Zh (σ, y)) ξ v‖
  carriesHolomorphicallyAt : ∀ σ ∈ Wd, ∀ ξ ∈ ball (0 : ℂ) 1,
    CarriesHolomorphicallyAt ⟨fun y => Zh (σ, y), fun y => Uh (σ, y), fderiv ℝ fun y => ph (σ, y) + κ y * I⟩ (D σ) ψ ξ
  exists_smooth_potential_pos : ∀ σ ∈ Wd, ∀ ξ ∈ ball (0 : ℂ) 1, ∃ Ut : ℂ → ℝ, IsSmoothNear Ut (Zh (σ, ξ)) ∧
    (∀ᶠ y in 𝓝 ξ, Uh (σ, y) = Ut (Zh (σ, y))) ∧ C⁻¹ ≤ Laplacian.laplacian Ut (Zh (σ, ξ))
  exists_analyticAt_harmonic : ∀ σ ∈ Wd, ∀ ξ ∈ ball (0 : ℂ) 1, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (Zh (σ, ξ)) ∧
    ∀ᶠ y in 𝓝 ξ, be (ψ y) = (h (Zh (σ, y))).re + bh (σ, y)
  jetBoundedOn_log_cuspDepth : JetBoundedOn 15 C (ball 0 1) (fun ξ => Real.log (A + be (ψ ξ)) - Real.log (A + be z₀)) ∧
    ∀ ξ ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (fun ξ => Real.log (A + be (ψ ξ))) ξ‖ ≤ 1 / 100
  exists_finset_card_le_multiplicity : ∀ ξ, ∃ T : Finset ℂ, (T.card : ℝ) ≤ m ∧
    ∀ ξ' ∈ ball (0 : ℂ) 1, (∃ j k, ψ ξ' = ξ + lat j k) → ξ' ∈ T
def HasUniformChart (A : ℝ) (S : Set ℂ) (lat : ℤ → ℤ → ℂ) (be : ℂ → ℝ) (D : ℝ → HolomorphicFibreData) (C σ₀ : ℝ) (Wd : Set ℝ)
    (z₀ : ℂ) (m : ℝ) : Prop := ∃ ψ Zh ph Uh bh κ, ParametrizedBaseChart A S lat be D C σ₀ Wd z₀ m ψ Zh ph Uh bh κ

def pullback (N : ℂ → ℂ) (D : HolomorphicFibreData) : HolomorphicFibreData := ⟨D.coord ∘ N, D.logDensity ∘ N, fun z => (D.phaseDifferential (N z)).comp (fderiv ℝ N z)⟩

structure CarriesHolomorphicallySpec : Prop where
  trans : ∀ {D D' D'' : HolomorphicFibreData} {φ φ' : ℂ → ℂ} {z}, IsSmoothNear D.coord z → IsSmoothNear D'.coord (φ z) → CarriesHolomorphicallyAt D D' φ z →
    CarriesHolomorphicallyAt D' D'' φ' (φ z) → CarriesHolomorphicallyAt D D'' (φ' ∘ φ) z
  carriesHolomorphicallyAt_congr : ∀ {D D' E E' : HolomorphicFibreData} {φ φ' : ℂ → ℂ} {z}, CarriesHolomorphicallyAt D D' φ z → φ' =ᶠ[𝓝 z] φ →
    (∀ᶠ y in 𝓝 z, E.coord y = D.coord y ∧ E.logDensity y = D.logDensity y ∧ E.phaseDifferential y = D.phaseDifferential y) →
    (∀ᶠ y in 𝓝 (φ z), E'.coord y = D'.coord y ∧ E'.logDensity y = D'.logDensity y ∧ E'.phaseDifferential y = D'.phaseDifferential y) → CarriesHolomorphicallyAt E E' φ' z
  pullback_right_iff : ∀ {D D' : HolomorphicFibreData} {φ N : ℂ → ℂ} {z}, IsSmoothNear φ z → IsSmoothNear N (φ z) →
    (CarriesHolomorphicallyAt D (pullback N D') φ z ↔ CarriesHolomorphicallyAt D D' (N ∘ φ) z)
  pullback_left : ∀ {D D' : HolomorphicFibreData} {φ N : ℂ → ℂ} {z}, IsSmoothNear N z → IsSmoothNear D.coord (N z) → CarriesHolomorphicallyAt D D' φ (N z) →
    CarriesHolomorphicallyAt (pullback N D) D' (φ ∘ N) z
  carriesHolomorphicallyAt_symm : ∀ {D D' : HolomorphicFibreData} {φ φ' : ℂ → ℂ} {z}, IsSmoothNear D.coord z → IsSmoothNear D'.coord (φ z) → IsSmoothNear φ' (φ z) → φ' (φ z) = z →
    (∀ᶠ y in 𝓝 (φ z), φ (φ' y) = y) → CarriesHolomorphicallyAt D D' φ z → CarriesHolomorphicallyAt D' D φ' (φ z)
  traceIteratedFDeriv_eq_traceSecondDeriv : ∀ (u : ℂ → ℝ) z, Laplacian.laplacian u z = traceSecondDeriv u z

structure HasUniformChartSpec : Prop where
  mono : ∀ {A S S' lat be D D' C C' σ₀ Wd Wd' z₀ m m'}, HasUniformChart A S lat be D C σ₀ Wd z₀ m → 0 < C → C ≤ C' → m ≤ m' →
    Wd' ⊆ Wd → S ⊆ S' → (∀ σ ∈ Wd', D' σ = D σ) → HasUniformChart A S' lat be D' C' σ₀ Wd' z₀ m'
  restrict_sublevel : ∀ {A S lat be D C σ₀ Wd z₀ m}, 0 < A → (∀ z, 0 ≤ be z) → HasUniformChart A S lat be D C σ₀ Wd z₀ m →
    HasUniformChart A {z ∈ S | A + be z ≤ 51 / 50 * (A + be z₀)} lat be D C σ₀ Wd z₀ m
  translate_latticePoint : ∀ {A S be D C σ₀ Wd z₀ m} (l : ℝ) (j k : ℤ), σ₀ ∈ Wd → HasUniformChart A S (rectangularLatticePoint l) be D C σ₀ Wd z₀ m →
    (∀ z ∈ S, z + rectangularLatticePoint l j k ∈ S ∧ be (z + rectangularLatticePoint l j k) = be z ∧ ∀ σ ∈ Wd, IsSmoothNear (D σ).coord z ∧
      CarriesHolomorphicallyAt (D σ) (D σ) (fun y => y + rectangularLatticePoint l j k) z) → HasUniformChart A S (rectangularLatticePoint l) be D C σ₀ Wd (z₀ + rectangularLatticePoint l j k) m
  exists_const_comp_reparam : ∀ C K : ℝ, 0 < C → ∃ C', C ≤ C' ∧ ∀ {A S lat be D σ₀ σ₁ Wd Wd' z₀ m} (θ : ℝ → ℝ), ContDiff ℝ ∞ θ →
    (∀ j, 1 ≤ j → j ≤ 15 → ∀ σ, ‖iteratedFDeriv ℝ j θ σ‖ ≤ K) → θ σ₁ = σ₀ → MapsTo θ Wd' Wd →
    HasUniformChart A S lat be D C σ₀ Wd z₀ m → HasUniformChart A S lat be (D ∘ θ) C' σ₁ Wd' z₀ m
  pullback : ∀ {A S be D C σ₀ Wd m} {N N' : ℂ → ℂ} {lat lat' : ℤ → ℤ → ℂ} {z₀}, σ₀ ∈ Wd → ContDiff ℝ ∞ N → ContDiff ℝ ∞ N' →
    (∀ z, N' (N z) = z) → (∀ x, N (N' x) = x) → (∀ z j k, N (z + lat' j k) = N z + lat j k) →
    HasUniformChart A S lat be D C σ₀ Wd (N z₀) m →
    HasUniformChart A (N ⁻¹' S) lat' (be ∘ N) (fun σ => SurfaceDegenerationHypotheses.pullback N (D σ)) C σ₀ Wd z₀ m

def UniformRescaledDiscBounds : Prop := ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (O K : Set (E × ℂ)) (f : E × ℂ → F) (u b : E × ℂ → ℝ) (r₀ ε : ℝ),
    IsOpen O → IsCompact K → K ⊆ O → ContDiffOn ℝ ∞ f O → ContDiffOn ℝ ∞ u O → ContDiffOn ℝ ∞ b O →
    (∀ q ∈ K, 0 < traceSecondDeriv (fun y => u (q.1, y)) q.2) → 0 < r₀ → 0 < ε →
  ∃ r C : ℝ, 0 < r ∧ r ≤ r₀ ∧ 1 ≤ C ∧ ∀ q ∈ K, (∀ ξ ∈ closedBall (0 : ℂ) 1, (q.1, q.2 + r * ξ) ∈ O ∧
      C⁻¹ ≤ traceSecondDeriv (fun ξ => u (q.1, q.2 + r * ξ)) ξ ∧ ‖fderiv ℝ (fun ξ : ℂ => b (q.1, q.2 + r * ξ)) ξ‖ ≤ ε) ∧
    JetBoundedOn 15 C ({q.1} ×ˢ ball 0 1) (fun p : E × ℂ => f (p.1, q.2 + r * p.2))

namespace LengthIndependentData
variable (P : LengthIndependentData)
def thickRadius : ℝ := P.constants.terminalDepth + 10
def HasTimeWindowChart (t C τ₀ : ℝ) (x₀ : ℂ) (m : ℝ) : Prop :=
  HasUniformChart P.constants.lengthOffset (offPunctures P.baseModulus) (rectangularLatticePoint P.baseModulus) P.cuspDepthOfData (fun τ => P.fibreData t τ P.baseBound) C τ₀ (Icc (τ₀ - 1) (τ₀ + 1)) x₀ m
def HasSymmetricChart (t C B : ℝ) (x₀ : ℂ) (m : ℝ) : Prop :=
  HasUniformChart P.constants.lengthOffset (offPunctures P.baseModulus) (rectangularLatticePoint P.baseModulus) P.cuspDepthOfData (fun _ => P.fibreData t 6 B) C 0 {0} x₀ m

def HasCuspCharts : Prop := ∃ b C, 1 ≤ C ∧ ∀ t, P.InScaleRange t → ∀ x₀ ∈ offPunctures P.baseModulus, ‖x₀‖ < 1 → b ≤ P.cuspDepthOfData x₀ →
  t * (P.constants.lengthOffset + P.cuspDepthOfData x₀) ≤ 1 / 2 → ∀ (p : ℝ → ℝ × ℝ) σ₀ Wd, (∀ σ, P.IsOccurringParam (p σ).1 (p σ).2) →
  HasUniformChart P.constants.lengthOffset (offPunctures P.baseModulus) (rectangularLatticePoint P.baseModulus) P.cuspDepthOfData (fun σ => P.fibreData t (p σ).1 (p σ).2) C σ₀ Wd x₀ (C * (P.constants.lengthOffset + P.cuspDepthOfData x₀))
def HasCompactCharts : Prop := ∀ b, ∃ C, 1 ≤ C ∧ ∀ t, P.InScaleRange t → t * (P.constants.lengthOffset + b + 1) ≤ 1 / 2 → ∀ τ₀ ∈ Icc (-3 : ℝ) 8,
  ∀ x₀ ∈ offPunctures P.baseModulus, |x₀.re| ≤ P.baseModulus / 2 → |x₀.im| ≤ π → P.cuspDepthOfData x₀ ≤ b → P.HasTimeWindowChart t C τ₀ x₀ C
def HasInnerThickCharts : Prop := ∃ C, 1 ≤ C ∧ ∀ t, P.InScaleRange t → ∀ τ₀ ≤ (-3 : ℝ), ∀ x₀ : ℂ, |x₀.re| ≤ P.thickRadius → |x₀.im| ≤ π →
  x₀ ≠ 0 → -P.thickRadius ≤ logNorm (localCoordAtOne (exp x₀)) → P.HasTimeWindowChart t C τ₀ x₀ C
def HasDeepThickCharts : Prop := ∀ b, ∃ C, 1 ≤ C ∧ ∀ t, P.InScaleRange t → t * (P.constants.lengthOffset + b + 1) ≤ 1 / 2 → ∀ τ₀ ≤ (-3 : ℝ),
  ∀ x₀ ∈ offPunctures P.baseModulus, ‖x₀‖ < 1 → ‖localCoordAtOne (exp x₀)‖ ≤ Real.exp (-(2 * P.baseModulus) + P.thickRadius) → P.cuspDepthOfData x₀ ≤ b → P.HasTimeWindowChart t C τ₀ x₀ C
def HasCollarNeckCharts : Prop := ∃ C, 1 ≤ C ∧ ∀ t, P.InScaleRange t → ∀ τ₀ ≤ (-3 : ℝ), ∀ x₀ : ℂ, P.thickRadius ≤ |x₀.re| → |x₀.re| ≤ P.baseModulus / 2 →
  P.HasTimeWindowChart t C τ₀ x₀ (C * P.rampedModulus τ₀)
def HasPunctureNeckCharts : Prop := ∃ C, 1 ≤ C ∧ ∀ t, P.InScaleRange t → ∀ τ₀ ≤ (-3 : ℝ), ∀ x₀ : ℂ, ‖x₀‖ < 1 → x₀ ≠ 0 →
  P.thickRadius ≤ -logNorm (localCoordAtOne (exp x₀)) → -logNorm (localCoordAtOne (exp x₀)) ≤ 2 * P.baseModulus - P.thickRadius → P.HasTimeWindowChart t C τ₀ x₀ (C * P.rampedModulus τ₀)
def HasUniformTimeCharts : Prop := ∃ C t₁, 1 ≤ C ∧ 0 < t₁ ∧ ∀ t, 0 ≤ t → t ≤ t₁ → ∀ τ₀ ≤ (8 : ℝ), ∀ x₀ ∈ offPunctures P.baseModulus,
  t * (P.constants.lengthOffset + P.cuspDepthOfData x₀) ≤ 1 / 2 → ∃ m, P.HasTimeWindowChart t C τ₀ x₀ m ∧
    (P.cuspDepthOfData x₀ = 0 ∧ m ≤ C * P.rampedModulus τ₀ ∨ m ≤ C * (P.constants.lengthOffset + P.cuspDepthOfData x₀))

def thickStrip (a : ℝ) : Set ℂ := {Y | -(P.bumpRadius + P.sliceParam + a) < Y.re ∧ Y.re < P.halfBaseModulus + P.bumpRadius + P.sliceParam + a}
def HasLocalEndModel : Prop := ∃ (F : (ℝ × ℝ) × ℂ → ℝ) (be' : ℂ → ℝ) (S' : Set ℂ) (O : Set ((ℝ × ℝ) × ℂ)),
  IsOpen S' ∧ S' ⊆ P.thickStrip 4 ∧ ContDiffOn ℝ ∞ be' S' ∧ IsOpen O ∧ ContDiffOn ℝ ∞ F O ∧ (∀ q ∈ O, q.2 ∈ S') ∧
  (∀ b, IsCompact {Y ∈ S' | Y ∈ closure (P.thickStrip 3) ∧ |Y.im| ≤ 2 * π ∧ be' Y ≤ b}) ∧
  (∀ τ' t, 0 ≤ τ' → τ' ≤ (P.collarLength P.baseBound)⁻¹ → P.InScaleRange t → ∀ Y ∈ S', t * (P.constants.lengthOffset + be' Y) < 1 →
    ((τ', t), Y) ∈ O ∧ 0 < traceSecondDeriv (fun y => F ((τ', t), y)) Y) ∧
  ∀ B, P.baseBound ≤ B → ∀ x, P.complexCoordinate 6 B x - (B / 2 : ℝ) ∈ P.thickStrip 4 →
    (x ∈ offPunctures P.baseModulus ↔ P.complexCoordinate 6 B x - (B / 2 : ℝ) ∈ S') ∧ (x ∈ offPunctures P.baseModulus → P.cuspDepthOfData x = be' (P.complexCoordinate 6 B x - (B / 2 : ℝ)) ∧
      ∀ t, P.density t 6 B x = F (((P.collarLength B)⁻¹, t), P.complexCoordinate 6 B x - (B / 2 : ℝ)))
def HasEndThickCharts : Prop := ∀ b, ∃ C, 1 ≤ C ∧ ∀ t, P.InScaleRange t → t * (P.constants.lengthOffset + b + 1) ≤ 1 / 2 → ∀ B, P.baseBound ≤ B →
  ∀ x₀ ∈ offPunctures P.baseModulus, P.cuspDepthOfData x₀ ≤ b → P.complexCoordinate 6 B x₀ - (B / 2 : ℝ) ∈ P.thickStrip 3 → |(P.complexCoordinate 6 B x₀).im| ≤ 2 * π → P.HasSymmetricChart t C B x₀ C
def HasEndNeckCharts : Prop := ∃ C, 1 ≤ C ∧ ∀ t B, P.baseBound ≤ B → ∀ x₀, |(P.complexCoordinate 6 B x₀).re| ≤ P.collarLength B / 2 - P.collarMargin →
  P.HasSymmetricChart t C B x₀ (C * (P.collarLength B / 2 - |(P.complexCoordinate 6 B x₀).re|))
def HasEndCharts : Prop := ∃ C t₁, 1 ≤ C ∧ 0 < t₁ ∧ ∀ t, 0 ≤ t → t ≤ t₁ → ∀ B, P.baseBound ≤ B → ∀ x₀ ∈ offPunctures P.baseModulus,
  t * (P.constants.lengthOffset + P.cuspDepthOfData x₀) ≤ 1 / 2 → ∃ m, P.HasSymmetricChart t C B x₀ m ∧ (m ≤ C * (P.constants.lengthOffset + P.cuspDepthOfData x₀) ∨ ∃ j k,
    |(P.complexCoordinate 6 B (x₀ + rectangularLatticePoint P.baseModulus j k)).re| ≤ P.collarLength B / 2 - P.collarMargin ∧
      m ≤ C * (P.collarLength B / 2 - |(P.complexCoordinate 6 B (x₀ + rectangularLatticePoint P.baseModulus j k)).re|))
structure StandardHypotheses : Prop where
  isAdmissible : P.IsAdmissible
  modulusChangeSpec : P.ModulusChangeSpec
  coordinateFamilySpec : P.CoordinateFamilySpec
  cuspDepthProperties : P.CuspDepthProperties
  initialDensityProperties : P.InitialDensityProperties
  densityProperties : P.DensityProperties
  phaseFormProperties : P.PhaseFormProperties
  traceSecondDerivInitialDensity_pos : P.TraceSecondDerivInitialDensityPos
  traceSecondDerivLatticeNeckDensityPos : P.TraceSecondDerivLatticeNeckDensityPos
  traceSecondDerivDensity_pos : P.TraceSecondDerivDensityPos
end LengthIndependentData

def EventuallyStandard : Prop := EventuallyInChoiceOrder LengthIndependentData.StandardHypotheses
def CuspConditionHolds : Prop := ∀ P : LengthIndependentData, P.StandardHypotheses → P.HasCuspCharts
def CompactConditionHolds : Prop := ∀ P : LengthIndependentData, P.StandardHypotheses → P.HasCompactCharts
def ThickTwoThirdsConditionEventually : Prop := EventuallyInChoiceOrder LengthIndependentData.HasInnerThickCharts
def ThickOneThirdConditionEventually : Prop := EventuallyInChoiceOrder LengthIndependentData.HasDeepThickCharts
def NeckSecondOrderConditionHolds : Prop := ∀ P : LengthIndependentData, P.StandardHypotheses → P.HasCollarNeckCharts
def NeckFirstOrderConditionHolds : Prop := ∀ P : LengthIndependentData, P.StandardHypotheses → P.HasPunctureNeckCharts
def CoordinateConditionEventually : Prop := EventuallyInChoiceOrder LengthIndependentData.HasUniformTimeCharts
def EndLocalizedEventually : Prop := EventuallyInChoiceOrder LengthIndependentData.HasLocalEndModel
def EndThickConditionOfLocalized : Prop := ∀ P : LengthIndependentData, P.StandardHypotheses → P.HasLocalEndModel → P.HasEndThickCharts
def EndNeckConditionHolds : Prop := ∀ P : LengthIndependentData, P.StandardHypotheses → P.HasEndNeckCharts
def EnergyConditionEventually : Prop := EventuallyInChoiceOrder LengthIndependentData.HasEndCharts

end MonopoleEquations.SurfaceDegenerationHypotheses
