import MonopoleEquations.WeightedAnalysis.ConcreteRealization
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ModelDeformationComplex.CouplingPath
variable (D : CouplingPath)
structure RepresentsPerturbation (e : ℂ → BoundedPolynomialMap) (N : ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule equationNegationSymmetry) (DN : ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry) : Prop where
  perturbation_apply : ∀ s u, ∀ z ∈ originComplement, (N s u).1 z = D.equationNormalization s z ((e z).eval (D.configuration s u.1 z).snd)
  perturbationDeriv_apply : ∀ s u v, ∀ z ∈ originComplement, (DN s u v).1 z = D.equationNormalization s z (fderiv ℝ (e z).eval (D.configuration s u.1 z).snd (D.variation s v.1 z).snd)
def spinorBoundDomain (R₁ : ℝ) : Set (rapidEquivariantSubmodule fieldNegationSymmetry) := {u | ∀ z, R₁ ≤ ‖z‖ → ‖(D.configuration 0 u.1 z).snd‖ < 2}
abbrev weightParameter (s : ℝ) : ℝ := D.path.tauAt s
abbrev torusParameter (s : ℝ) : Fin 4 → ℝ := D.path.exponentsAt s
end ModelDeformationComplex.CouplingPath

def ScaledJetCharacterization : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W], ∀ k : ℕ,
  (∀ a : ℝ, ∃ C, ∀ f : ℂ → W, ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement, ‖z‖ ≤ 1 →
    (∀ j ≤ k, (‖z‖ ^ j * iteratedFDerivNorm j f z) ^ 2 ≤ C * (‖z‖ ^ a) ^ 2 * scaledJetNormSq k (fun x => (doubledLengthScale x ^ a)⁻¹ • f x) z) ∧
    ∀ B : ℕ → ℝ, (∀ j ≤ k, ScaledDerivBoundNearOrigin a j (B j) f) → scaledJetNormSq k (fun x => (doubledLengthScale x ^ a)⁻¹ • f x) z ≤ C * ∑ j ∈ Finset.range (k + 1), B j ^ 2) ∧
  (∀ f : ℂ → W, IsRapidlyDecaying (fun x => √(coshWeight x) • (1 - diskCutoff (2 * x)) • f x) → ContDiffOn ℝ ∞ f originComplement → ∃ C, WeightedL2BoundAwayFromOrigin 0 k C f) ∧
  (∀ (p d : ℝ), (0 < d ∨ (d = 0 ∧ p ≤ 0)) → ∃ C, ∀ (f : ℂ → W) (B : ℕ → ℝ), ContDiffOn ℝ ∞ f originComplement → (∀ j ≤ k, WeightedL2BoundAwayFromOrigin d j (B j) f) →
    IntegrableOn (weightedNormIntegrand p k fun x => √(coshWeight x) • f x) {z | 1 / 2 ≤ ‖z‖} ∧
    ∫ z in {z : ℂ | 1 / 2 ≤ ‖z‖}, weightedNormIntegrand p k (fun x => √(coshWeight x) • f x) z ≤ C * ∑ j ∈ Finset.range (k + 1), B j)
def SectionVariationCorrespondence : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  (∀ s (u : rapidEquivariantSubmodule fieldNegationSymmetry), WeightedVariation (D.weightParameter s) (D.variation s u.1) ∧ WeightedConfiguration (D.weightParameter s) (D.torusParameter s) (D.configuration s u.1)) ∧
  (∀ d > (0 : ℝ), ∀ (C : ℕ → ℝ) (k : ℕ), ∃ C', ∀ s (v : ℂ → FieldSpace), ContDiffOn ℝ ∞ v originComplement → (∀ z ∈ originComplement, v z = fieldNegationSymmetry (v (-z))) →
    (∀ j, WeightedBounds (D.weightParameter s) d j (C j) v) → ∃ u : rapidEquivariantSubmodule fieldNegationSymmetry, (∀ z ∈ originComplement, D.variation s u.1 z = v z) ∧ 𝒮.configScale.levelNorm k u ≤ C') ∧
  ∀ s v, WeightedVariation (D.weightParameter s) v → ContDiffOn ℝ ∞ (fun z => (D.fieldNormalization s z).inverse (v z)) originComplement ∧
    Integrable (weightedNormIntegrand (-3) 0 fun z => (D.fieldNormalization s z).inverse (v z))
def ExistsGaugeLimitAtOrigin : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ s (g : ℂ → GaugeAmbientAlgebra 2 2), IsSmoothUnitaryGauge originComplement g → (∀ z ∈ originComplement, g z * imaginaryUnitGauge = imaginaryUnitGauge * g (-z)) →
  IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv (D.torusParameter s) g z) →
  ∃ g₀ ∈ unitary (GaugeAmbientAlgebra 2 2), bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀ ∈ D.fibreAlgebraLimitSubspace ∧ IsRapidlyDecaying fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) •
    (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (g z) - D.fibreAlgebraAngularTransport (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀) z)
def GaugeDecayAtInfinity : Prop := ∀ g : ℂ → GaugeAmbientAlgebra 2 2, IsSmoothUnitaryGauge originComplement g → (∀ z ∈ originComplement, g z * imaginaryUnitGauge = imaginaryUnitGauge * g (-z)) →
  (∀ j, ∃ C, WeightedL2BoundAwayFromOrigin 0 j C fun z => g z - 1) →
  IsRapidlyDecaying (fun z => (√(coshWeight z) * (1 - diskCutoff z)) • fderiv ℝ g z) →
  IsRapidlyDecaying fun z => (√(coshWeight z) * (1 - diskCutoff z)) • (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (g z) - fibreOne)
def GaugeGroupWeighted : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  ∀ s, ∀ g ∈ 𝒮.gaugeGroup, WeightedGauge (D.torusParameter s) (gaugeTransformation g)
def WeightedGaugeLifts : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  ∀ s (g : ℂ → GaugeAmbientAlgebra 2 2) (u u' : rapidEquivariantSubmodule fieldNegationSymmetry), WeightedGauge (D.torusParameter s) g →
  (∀ z ∈ originComplement, D.configuration s u'.1 z = planarGaugeAction (D.warpedMetricAt s) g (D.configuration s u.1) z) → ∃ g' ∈ 𝒮.gaugeGroup, 𝒮.gaugeAct s g' u = u'
def MultilinearMapLifts : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (σ : W →L[ℝ] W) (σ' : W' →L[ℝ] W') (s : InnerProductScale (rapidEquivariantSubmodule σ)) (s' : InnerProductScale (rapidEquivariantSubmodule σ')),
  IsStandardScale s → IsStandardScale s' → (∀ w, σ (σ w) = w) → (∀ w, ‖σ w‖ = ‖w‖) →
  ∀ (d : ℕ) (β : ℂ → ContinuousMultilinearMap ℝ (fun _ : Fin d => W) W') (R : ℝ), ContDiffOn ℝ ∞ β originComplement →
    (∀ z ∈ originComplement, R < slowWeight z → β z = 0) → (∀ z ∈ originComplement, ∀ v : Fin d → W, β z (fun i => σ (v i)) = σ' (β (-z) v)) →
    ∀ w₀ : rapidEquivariantSubmodule σ, ∃ N : rapidEquivariantSubmodule σ → rapidEquivariantSubmodule σ', (∀ u, ∀ z ∈ originComplement, (N u).1 z = β z fun _ => w₀.1 z + u.1 z) ∧
      s.ExtendsSmoothly s' fun _ => N
def PerturbationRepresentable : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  ∀ (R₁ R₂ : ℝ) (e : ℂ → BoundedPolynomialMap), 2 ≤ R₁ → AdmissiblePerturbation R₁ R₂ (-Real.pi) e →
  ∃ N DN, D.RepresentsPerturbation e N DN ∧ 𝒮.IsEquivariantPerturbation N DN
def SpinorBoundDomainOpen : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  ∀ R₁, 2 ≤ R₁ → 𝒮.IsInvariantOpenDomain (D.spinorBoundDomain R₁) ∧
  (∀ s u, u ∈ D.spinorBoundDomain R₁ ↔ ∀ z, R₁ ≤ ‖z‖ → ‖(D.configuration s u.1 z).snd‖ < 2) ∧
  ∀ δ > (0 : ℝ), ∃ ε > 0, ∀ s (u u' : rapidEquivariantSubmodule fieldNegationSymmetry), 𝒮.configScale.levelNorm 8 (u' - u) < ε → ∀ z, 1 ≤ ‖z‖ →
    ‖(D.configuration s u'.1 z).snd - (D.configuration s u.1 z).snd‖ < δ
def ZeroRegularityCorrespondence : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 → ∀ R₁, 2 ≤ R₁ →
  ∀ (R₂ : ℝ) (n : ℕ) (e : Fin n → ℂ → BoundedPolynomialMap) (N : Fin n → ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule equationNegationSymmetry)
    (DN : Fin n → ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry), (∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (e j)) →
    (∀ j, CouplingPath.RepresentsPerturbation D (e j) (N j) (DN j)) → ∀ s (l : RealCoordinateSpace n) (u : rapidEquivariantSubmodule fieldNegationSymmetry),
  ((𝒮.equation s u = ∑ j, l j • N j s u) ↔ WeightedSolution D.firstCoupling D.secondCoupling (D.weightParameter s) (D.torusParameter s) (linearCombination l e) (D.configuration s u.1)) ∧
  (𝒮.IsPerturbedRegular DN s l u ↔ HasTrivialWeightedKernel D.firstCoupling D.secondCoupling (D.weightParameter s) (linearCombination l e) (D.configuration s u.1))
def SolutionCompactness : Prop := ∀ t₀ t' : ℝ, ∃ R₀ ≥ (2 : ℝ), ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  D.firstCoupling = t₀ → D.secondCoupling = t' → 𝒮.IsUnperturbedZeroCompact (Icc 0 1) ∧
  (∀ s, 𝒮.IsUnperturbedZeroCompact {s}) ∧ ∀ R₁ ≥ R₀,
  ∀ (R₂ : ℝ) (n : ℕ) (e : Fin n → ℂ → BoundedPolynomialMap) (N : Fin n → ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule equationNegationSymmetry)
    (DN : Fin n → ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry), (∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (e j)) →
    (∀ j, CouplingPath.RepresentsPerturbation D (e j) (N j) (DN j)) →
    ∃ ε > 0, (∀ s, 𝒮.IsAdmissiblePerturbationData N DN (D.spinorBoundDomain R₁) s ε) ∧ ∀ s (l : RealCoordinateSpace n), ‖l‖ < ε →
    (∀ u, 𝒮.IsPerturbedZero N (D.spinorBoundDomain R₁) s l u ↔ BoundedWeightedSolution t₀ t' (D.weightParameter s) (D.torusParameter s) R₁ (linearCombination l e) (D.configuration s u.1)) ∧
    ∀ c, BoundedWeightedSolution t₀ t' (D.weightParameter s) (D.torusParameter s) R₁ (linearCombination l e) c → ∃ u : rapidEquivariantSubmodule fieldNegationSymmetry, WeightedGaugeEquivalent (D.weightParameter s) (D.torusParameter s) c (D.configuration s u.1)
def FiniteRegularListCorrespondence : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 → ∀ R₁, 2 ≤ R₁ →
  ∀ (R₂ : ℝ) (n : ℕ) (e : Fin n → ℂ → BoundedPolynomialMap) (N : Fin n → ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule equationNegationSymmetry)
    (DN : Fin n → ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry), (∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (e j)) →
    (∀ j, CouplingPath.RepresentsPerturbation D (e j) (N j) (DN j)) → ∀ s (l : RealCoordinateSpace n),
  (∀ u, 𝒮.IsPerturbedZero N (D.spinorBoundDomain R₁) s l u ↔ BoundedWeightedSolution D.firstCoupling D.secondCoupling (D.weightParameter s) (D.torusParameter s) R₁ (linearCombination l e) (D.configuration s u.1)) →
  (∀ c, BoundedWeightedSolution D.firstCoupling D.secondCoupling (D.weightParameter s) (D.torusParameter s) R₁ (linearCombination l e) c → ∃ u : rapidEquivariantSubmodule fieldNegationSymmetry, WeightedGaugeEquivalent (D.weightParameter s) (D.torusParameter s) c (D.configuration s u.1)) →
  ∀ m, (∃ u, 𝒮.IsRegularZeroEnumeration N DN (D.spinorBoundDomain R₁) s l m u) ↔ ∃ c, FiniteRegularSolutionList D.firstCoupling D.secondCoupling (D.weightParameter s) (D.torusParameter s) R₁ (linearCombination l e) m c
def BumpPerturbationAdmissible : Prop := ∀ (R₁ R₂ : ℝ) (e₀ : BoundedPolynomialMap) (φ : ℂ → ℝ), e₀.IsEquivariant → ContDiff ℝ ∞ φ →
  (∀ z, ‖z‖ ≤ R₁ ∨ R₂ ≤ ‖z‖ → φ z = 0) →
  AdmissiblePerturbation R₁ R₂ (-Real.pi) fun z => φ z • e₀ + φ (-z) • e₀.conjugate (rotationLift (-Real.pi) 1)
def PerturbationsSpanCokernel : Prop := ∀ t₀ t' : ℝ, ∃ R₀ ≥ (2 : ℝ), ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  D.firstCoupling = t₀ → D.secondCoupling = t' → ∀ R₁ ≥ R₀, ∀ s (u : rapidEquivariantSubmodule fieldNegationSymmetry) (y : rapidEquivariantSubmodule equationNegationSymmetry),
  𝒮.equation s u = 0 → (∀ v, 𝒮.equationScale.innerForm 0 (𝒮.equationDeriv s u v) y = 0) →
  (∀ e N DN, AdmissiblePerturbation R₁ (R₁ + 1) (-Real.pi) e → D.RepresentsPerturbation e N DN → 𝒮.equationScale.innerForm 0 (N s u) y = 0) → y = 0
def DegreeConstantAlongPath : Prop := ∀ t₀ t' : ℝ, ∃ R₀ ≥ (2 : ℝ), ∀ D : CouplingPath, CouplingPath.IsAdmissible D → D.firstCoupling = t₀ → D.secondCoupling = t' →
  ∃ d : ℝ → ZMod 2, d 0 = d 1 ∧
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ R₁ ≥ R₀, ∀ (R₂ : ℝ) (n : ℕ) (e : Fin n → ℂ → BoundedPolynomialMap), (∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (e j)) →
    ∃ ε > 0, ∀ l : RealCoordinateSpace n, ‖l‖ < ε → ∀ m c, FiniteRegularSolutionList t₀ t' (D.weightParameter s) (D.torusParameter s) R₁ (linearCombination l e) m c → d s = m
def AePerturbationPathRegular : Prop := ∀ t₀ t' : ℝ, ∃ R₀ ≥ (2 : ℝ), ∀ D : CouplingPath, CouplingPath.IsAdmissible D → D.firstCoupling = t₀ → D.secondCoupling = t' →
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ R₁ ≥ R₀,
  ∃ (n₀ : ℕ) (e₀ : Fin n₀ → ℂ → BoundedPolynomialMap), (∀ j, AdmissiblePerturbation R₁ (R₁ + 1) (-Real.pi) (e₀ j)) ∧
    ∀ (n : ℕ) (e : Fin n → ℂ → BoundedPolynomialMap), (∀ j, AdmissiblePerturbation R₁ (R₁ + 1) (-Real.pi) (e j)) → (∀ i, ∃ j, e j = e₀ i) →
      ∃ ε > 0, ∀ᵐ l : RealCoordinateSpace n, ‖l‖ < ε → ∃ m c, FiniteRegularSolutionList t₀ t' (D.weightParameter s) (D.torusParameter s) R₁ (linearCombination l e) m c
end MonopoleEquations
