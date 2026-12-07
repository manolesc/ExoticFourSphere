import MonopoleEquations.ThinTubeGluing.DeformationOperatorProperties
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace DeckPeriodicTubeSolutions
structure TubeFieldFamily (ι : Type) where
  lattice : ι → DeckLattice
  radius : ι → ℝ
  nonlinearity : ι → RealFourSpace → MatterSpace → EquationSpace
  gaugeElement : ι → GaugeAmbientAlgebra 2 2
  field : ι → RealFourSpace → FieldSpace
def tubeLocalConfiguration (ρ : ℝ) (c : RealFourSpace → FieldSpace) : LocalConfiguration 2 2 MatterSpace := ⟨tube ρ, branchedCoverMetric.orthonormalFrame, potentialPart c, spinorPart c⟩
namespace TubeFieldFamily
variable {ι : Type} (F : TubeFieldFamily ι) (l : Filter ι)
structure IsAdmissible (N₀ : RealFourSpace → MatterSpace → EquationSpace) : Prop where
  tendsto_radius : Tendsto F.radius l atTop
  eventually_isTubeBackground_and_solvesOn : ∀ᶠ n in l, IsTubeBackground (F.lattice n) (F.radius n) branchedCoverMetric.orthonormalFrame (F.nonlinearity n) ∧ F.gaugeElement n ∈ unitary (GaugeAmbientAlgebra 2 2) ∧
    IsDeckEquivariantField (F.lattice n) (F.radius n) (F.gaugeElement n) (F.field n) ∧ SolvesOn branchedCoverMetric.orthonormalFrame (F.nonlinearity n) (tube (F.radius n)) (F.field n)
  eventually_isCloseToModel : ∀ k θ J, 0 < θ → ∀ᶠ n in l, IsCloseToModel k θ J N₀ (F.lattice n) branchedCoverMetric.orthonormalFrame (F.nonlinearity n)
  exists_admissiblePerturbation_eq_rhsFromZetaFrame : ∃ R₁ R₂ Nz, 1 ≤ R₁ ∧ AnnularEquivariantPerturbation R₁ R₂ Nz ∧ N₀ = rhsFromZetaFrame Nz
def HasUniformJetBounds : Prop := ∀ J d, ∃ t, ∀ᶠ n in l, ∀ x ∈ tube J, (tubeLocalConfiguration (F.radius n) (F.field n)).FieldJetBound bifundamentalDoubletFirstRep d x t
def gaugeTransformedField (G : ι → RealFourSpace → GaugeAmbientAlgebra 2 2) (n : ι) : RealFourSpace → FieldSpace := fieldGaugeTransform branchedCoverMetric.orthonormalFrame (G n) (F.field n)
end TubeFieldFamily
structure IsPeriodicNormalForm (L : DeckLattice) (ρ : ℝ) (h : GaugeAmbientAlgebra 2 2) (c : RealFourSpace → FieldSpace) (G a : RealFourSpace → GaugeAmbientAlgebra 2 2) : Prop where
  isSmoothUnitaryOn : IsSmoothUnitaryOn G (tube ρ)
  transition_eq_mul_mul_star_screwMotion : ∀ x ∈ tube ρ, a x = G x * h * star (G (L.screwMotion x))
  transition_eq_ofCoords_zero : ∀ x ∈ tube ρ, a x = a (ofCoords 0 (x 1) (x 3))
  exists_mem_ineffectiveKernel_eq_mul_translation : ∃ γ ∈ ineffectiveKernel, ∀ x ∈ tube ρ, G x = γ * G (L.translation x)
  exists_threefold_transition_product_eq : ∃ γ ∈ unitary (GaugeAmbientAlgebra 2 2), bifundamentalDoubletFirstRep.groupAction γ = -1 ∧ ∀ x ∈ tube ρ, a x * a (L.screwMotion x) * a (L.screwMotion (L.screwMotion x)) = γ
  transition_periodic : ∀ x ∈ tube ρ, a (L.deckTransform 3 0 x) = a x ∧ a (L.translation x) = a x
  fieldGaugeTransform_periodic : ∀ x ∈ tube ρ, fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c (L.deckTransform 3 0 x) = fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c x ∧ fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c (L.translation x) = fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c x
structure IsRadialSliceGauge (ρ δ : ℝ) (u₀ : ℂ) (c : RealFourSpace → FieldSpace) : Prop where
  radial_gauge : ∀ x ∈ tube ρ, x 0 • (c x).fst 0 + x 2 • (c x).fst 2 = 0
  mem_normalSlice_and_norm_le : ∀ δ' μ, toZetaFrame (ofCoords u₀ δ' μ) (c (ofCoords u₀ δ' μ)).snd - firstRepBasePointAtOne ∈ normalSlice ∧ ‖toZetaFrame (ofCoords u₀ δ' μ) (c (ofCoords u₀ δ' μ)).snd - firstRepBasePointAtOne‖ ≤ δ
structure IsBoundedTubeZero (K δ₁ δ₂ R₁ R₃ : ℝ) (L : DeckLattice) (ρ : ℝ) (N : RealFourSpace → MatterSpace → EquationSpace) (h : GaugeAmbientAlgebra 2 2) (c : RealFourSpace → FieldSpace) : Prop where
  isTubeBackground : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame N
  mem_unitary : h ∈ unitary (GaugeAmbientAlgebra 2 2)
  isDeckEquivariantField : IsDeckEquivariantField L ρ h c
  solvesOn : SolvesOn branchedCoverMetric.orthonormalFrame N (tube ρ) c
  norm_spinor_le : ∀ x ∈ tube ρ, ‖(c x).snd‖ ≤ K
  normalizedIntegral_sq_fieldStrength_le : ∀ ρ' < ρ, L.normalizedIntegral 0 ρ' (fun x => ‖antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (potentialPart c) x‖ ^ 2) ≤ K
  normalizedIntegral_defectDensity_le : ∀ ρ' < ρ, L.normalizedIntegral R₃ ρ' (frameDefectDensity branchedCoverMetric.orthonormalFrame c) ≤ K
  framedDistSeedOrbit_le_of_le_radius : ∀ x ∈ tube ρ, R₁ ≤ threeHalvesRadius x → framedDistSeedOrbit x (c x).snd ≤ δ₁
  hasWindingClass : HasWindingClass 1 (R₁ ^ (2 / 3 : ℝ)) δ₂ fun u => (c (complexEmbedding u)).snd
def IsGaugeNearModel (J r : ℝ) (c : RealFourSpace → FieldSpace) (z : ℂ → FieldSpace) : Prop :=
  ∃ g, IsSmoothUnitaryOn g (tube J) ∧ ∃ r' < r, ∀ x ∈ box 1 (J - 1), ‖fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c x - pullback z x‖ ≤ r'
end DeckPeriodicTubeSolutions
open DeckPeriodicTubeSolutions

def UniformJetsOfEnergyBound : Prop := ∀ (ι : Type) (l : Filter ι) (F : TubeFieldFamily ι) N₀ (K : ℝ), F.IsAdmissible l N₀ →
  (∀ᶠ n in l, (∀ x ∈ tube (F.radius n), ‖(F.field n x).snd‖ ≤ K) ∧
    ∀ ρ' < F.radius n, (F.lattice n).normalizedIntegral 0 ρ' (fun x => ‖antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (potentialPart (F.field n)) x‖ ^ 2) ≤ K) → F.HasUniformJetBounds l
def NormalFormExists : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ (L : DeckLattice) (ρ : ℝ) (u₀ : ℂ) (c : RealFourSpace → FieldSpace), ∀ h ∈ unitary (GaugeAmbientAlgebra 2 2),
  u₀ ≠ 0 → ‖threeHalvesPow u₀‖ < ρ → ContDiffOn ℝ ∞ c (tube ρ) → IsDeckEquivariantField L ρ h c →
  (∀ δ μ, framedDistSeedOrbit (ofCoords u₀ δ μ) (c (ofCoords u₀ δ μ)).snd ≤ δ₀ / 2) →
  ∃ G a, IsPeriodicNormalForm L ρ h c G a ∧ IsRadialSliceGauge ρ (δ₀ / 2) u₀ (fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c)
def UniformBoundInNormalForm : Prop := ∃ δ > 0, ∀ (ι : Type) (l : Filter ι) (ρ : ι → ℝ) (c : ι → RealFourSpace → FieldSpace) (u₀ : ℂ), u₀ ≠ 0 →
  Tendsto ρ l atTop → (∀ᶠ n in l, ContDiffOn ℝ ∞ (c n) (tube (ρ n)) ∧ IsRadialSliceGauge (ρ n) δ u₀ (c n)) →
  (∀ J d, ∃ t, ∀ᶠ n in l, ∀ x ∈ tube J, (tubeLocalConfiguration (ρ n) (c n)).FieldJetBound bifundamentalDoubletFirstRep d x t) →
  ∀ J k, UniformContDiffBound l (fun _ => tube J) k c
def LimitInNormalFormExists : Prop := ∃ δ > 0, ∀ (ι : Type) (l : Ultrafilter ι) (F : TubeFieldFamily ι) N₀ (u₀ : ℂ), F.IsAdmissible l N₀ → F.HasUniformJetBounds l → u₀ ≠ 0 →
  (∀ᶠ n in (l : Filter ι), ∀ δ' μ, framedDistSeedOrbit (ofCoords u₀ δ' μ) (F.field n (ofCoords u₀ δ' μ)).snd ≤ δ) →
  ∃ (z : ℂ → FieldSpace) (h' : GaugeAmbientAlgebra 2 2) (G a : ι → RealFourSpace → GaugeAmbientAlgebra 2 2), ContDiff ℝ ∞ z ∧ h' ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ IsThreefoldEquivariant h' z ∧
    (∀ u, fieldEquations firstRepCouplings branchedCoverMetric z u = N₀ (complexEmbedding u) (z u).snd) ∧
    (∀ᶠ n in (l : Filter ι), IsPeriodicNormalForm (F.lattice n) (F.radius n) (F.gaugeElement n) (F.field n) (G n) (a n)) ∧
    TendstoSmoothLocally (l : Filter ι) univ (F.gaugeTransformedField G) (pullback z) ∧ TendstoSmoothLocally (l : Filter ι) univ a fun _ => h'
def StabilizerInIneffectiveKernel : Prop := ∃ δ > 0, ∀ (U : Set RealFourSpace) (c : RealFourSpace → FieldSpace) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) (x₀ : RealFourSpace), IsOpen U → IsPreconnected U →
  ContDiffOn ℝ ∞ c U → IsSmoothUnitaryOn g U → x₀ ∈ U → framedDistSeedOrbit x₀ (c x₀).snd ≤ δ → EqOn (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c) c U →
  ∃ γ ∈ ineffectiveKernel, ∀ x ∈ U, g x = γ
def GaugeEquivalentLimitIntertwiner : Prop := ∃ δ > 0, ∀ (ι : Type) (l : Ultrafilter ι) (F : TubeFieldFamily ι) N₀ (z z' : ℂ → FieldSpace) (h' h'' : GaugeAmbientAlgebra 2 2)
  (G a : ι → RealFourSpace → GaugeAmbientAlgebra 2 2) (u₀ : ℂ), F.IsAdmissible l N₀ → ContDiff ℝ ∞ z → h' ∈ unitary (GaugeAmbientAlgebra 2 2) → IsThreefoldEquivariant h' z →
  (∀ᶠ n in (l : Filter ι), IsPeriodicNormalForm (F.lattice n) (F.radius n) (F.gaugeElement n) (F.field n) (G n) (a n)) →
  TendstoSmoothLocally (l : Filter ι) univ (F.gaugeTransformedField G) (pullback z) → (TendstoSmoothLocally (l : Filter ι) univ a fun _ => h') →
  ContDiff ℝ ∞ z' → h'' ∈ unitary (GaugeAmbientAlgebra 2 2) → IsThreefoldEquivariant h'' z' → GaugeEquivalent z' z → framedDistSeedOrbit (complexEmbedding u₀) (z' u₀).snd ≤ δ →
  ∀ J, ∃ G' : ι → RealFourSpace → GaugeAmbientAlgebra 2 2, (∀ᶠ n in (l : Filter ι), IsDeckGaugeIntertwiner (F.lattice n) J (F.gaugeElement n) h'' (G' n)) ∧
    ∀ k θ, 0 < θ → ∀ J' < J, ∀ᶠ n in (l : Filter ι), JetNormLeOn (box 4 J') k θ (F.gaugeTransformedField G' n - pullback z')
def LimitIsWindingOneSolution : Prop := ∀ (ι : Type) (l : Ultrafilter ι) (F : TubeFieldFamily ι) (R₁ R₂ R₃ K δ₁ δ₂ : ℝ) (e : ℂ → BoundedPolynomialMap)
  (z : ℂ → FieldSpace) (h' : GaugeAmbientAlgebra 2 2) (G : ι → RealFourSpace → GaugeAmbientAlgebra 2 2), 2 ≤ R₁ → AdmissiblePerturbation R₁ R₂ (-Real.pi) e → δ₁ ≤ 1 / 4 → 0 < δ₂ →
  F.IsAdmissible l (rhsFromZetaFrame (fibreCutoffPolynomial e)) → (∀ᶠ n in (l : Filter ι), IsBoundedTubeZero K δ₁ δ₂ R₁ R₃ (F.lattice n) (F.radius n) (F.nonlinearity n) (F.gaugeElement n) (F.field n) ∧
    IsSmoothUnitaryOn (G n) (tube (F.radius n))) → ContDiff ℝ ∞ z → h' ∈ unitary (GaugeAmbientAlgebra 2 2) → IsThreefoldEquivariant h' z →
  (∀ u, fieldEquations firstRepCouplings branchedCoverMetric z u = rhsFromZetaFrame (fibreCutoffPolynomial e) (complexEmbedding u) (z u).snd) → TendstoSmoothLocally (l : Filter ι) univ (F.gaugeTransformedField G) (pullback z) →
  IsEquivariantFiniteDefectSolution 1 3 (R₁ ^ (2 / 3 : ℝ)) (polynomialToBranchedFrame e) h' z ∧ HasWindingClass 1 (R₁ ^ (2 / 3 : ℝ)) (2 * δ₂) (fun u => (z u).snd) ∧
    ∀ u, R₁ ≤ ‖threeHalvesPow u‖ → framedDistSeedOrbit (complexEmbedding u) (z u).snd ≤ δ₁
def ZeroNearModelSolution : Prop := ∃ δ₁ > 0, ∀ (R₁ R₂ δ₂ : ℝ) (e : ℂ → BoundedPolynomialMap) (I : Type) (h : I → GaugeAmbientAlgebra 2 2) (z : I → ℂ → FieldSpace), 2 ≤ R₁ →
  0 < δ₂ → AdmissiblePerturbation R₁ R₂ (-Real.pi) e → (∀ i, IsEquivariantFiniteDefectSolution 1 3 (R₁ ^ (2 / 3 : ℝ)) (polynomialToBranchedFrame e) (h i) (z i)) →
  (∀ h' z', IsEquivariantFiniteDefectSolution 1 3 (R₁ ^ (2 / 3 : ℝ)) (polynomialToBranchedFrame e) h' z' → HasWindingClass 1 (R₁ ^ (2 / 3 : ℝ)) (2 * δ₂) (fun u => (z' u).snd) →
    ∃ i, GaugeEquivalent (z i) z') →
  ∀ (K R₃ J θ' : ℝ) (k : ℕ), 0 < θ' → ∃ θ > 0, ∃ (ρ₀ : ℝ) (k' : ℕ), ∀ L ρ N' h' c, ρ₀ ≤ ρ →
  IsCloseToModel k' θ ρ₀ (rhsFromZetaFrame (fibreCutoffPolynomial e)) L branchedCoverMetric.orthonormalFrame N' → IsBoundedTubeZero K δ₁ δ₂ R₁ R₃ L ρ N' h' c →
  ∃ i G, IsDeckGaugeIntertwiner L J h' (h i) G ∧ JetNormLeOn (box 4 (J - 1)) k θ' (fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c - pullback (z i))
def ModelSolutionsSeparated : Prop := ∃ δ > 0, ∀ (I : Type) [Finite I] (z : I → ℂ → FieldSpace), (∀ i, ContDiff ℝ ∞ (z i)) →
  (∀ i j, GaugeEquivalent (z i) (z j) → i = j) → (∀ i, ∃ u, framedDistSeedOrbit (complexEmbedding u) (z i u).snd ≤ δ) →
  ∃ J₀, ∀ J ≥ J₀, ∃ r > 0, ∀ (c : RealFourSpace → FieldSpace) i j, ContDiffOn ℝ ∞ c (tube J) → IsGaugeNearModel J r c (z i) → IsGaugeNearModel J r c (z j) → i = j
def WindingClassProperties : Prop := ∃ δ₃ > 0, ∃ K ≥ (1 : ℝ), ∀ δ > 0, δ ≤ δ₃ → ∀ (R R' w : ℝ) (Φ : ℂ → MatterSpace), 0 < R → R ≤ R' → IsSign w →
  ContinuousOn Φ {u | R ≤ ‖u‖ ∧ ‖u‖ ≤ R'} → (∀ u, R ≤ ‖u‖ → ‖u‖ ≤ R' → framedDistSeedOrbit (complexEmbedding u) (Φ u) < δ / K) →
  (HasWindingClass w R δ Φ ↔ HasWindingClass w R' δ Φ) ∧ (HasWindingClass 1 R δ Φ ∨ HasWindingClass (-1) R δ Φ) ∧ ¬ (HasWindingClass 1 R δ Φ ∧ HasWindingClass (-1) R δ Φ) ∧
  (∀ δ', δ ≤ δ' → δ' ≤ δ₃ → (HasWindingClass w R δ Φ ↔ HasWindingClass w R δ' Φ)) ∧
  (HasWindingClass w R δ Φ → HasWindingClass (-w) R δ fun u => bifundamentalSumConj (Φ u)) ∧ (∀ u, framedDistSeedOrbit (complexEmbedding u) (bifundamentalSumConj (Φ u)) = framedDistSeedOrbit (complexEmbedding u) (Φ u)) ∧
  (∀ (J : ℝ) (g : RealFourSpace → GaugeAmbientAlgebra 2 2), R ^ (3 / 2 : ℝ) < J → IsSmoothUnitaryOn g (tube J) → HasWindingClass w R δ Φ →
    HasWindingClass w R δ fun u => bifundamentalDoubletFirstRep.groupAction (g (complexEmbedding u)) (Φ u)) ∧
  ∀ Φ' : ℂ → MatterSpace, ContinuousOn Φ' {u | ‖u‖ = R} → (∀ u, ‖u‖ = R → framedDistSeedOrbit (complexEmbedding u) (Φ' u) < δ / K ∧ ‖Φ' u - Φ u‖ < δ / K) →
    HasWindingClass w R δ Φ → HasWindingClass w R δ Φ'
def FarZoneBoundedGeometryCharts : Prop := ∀ K : ℝ, ∃ K', ∀ (ρ R₁ R₂ : ℝ) (Nz : ℂ → MatterSpace → EquationSpace) (c : RealFourSpace → FieldSpace) (x₀ : RealFourSpace), 1 ≤ R₁ →
  AnnularEquivariantPerturbation R₁ R₂ Nz → JetBoundedBy 12 (fun _ => K) Nz → SolvesOn branchedCoverMetric.orthonormalFrame (rhsFromZetaFrame Nz) (tube ρ) c → (∀ x ∈ tube ρ, ‖(c x).snd‖ ≤ K) →
  3 ≤ threeHalvesRadius x₀ → threeHalvesRadius x₀ + 1 < ρ → ∃ (D : LocalConfiguration 2 2 RepresentationSpace) (NF : Fin 3 → RealFourSpace × RepresentationSpace → RankTwoGaugeAlgebra) (ND : RealFourSpace × RepresentationSpace → RepresentationSpace) (χ : RealFourSpace → RealFourSpace) (p q : ℝ),
    D.domain = ball 0 1 ∧ D.IsPerturbedSolution bifundamentalDoubletFirstRep firstRepCouplings NF ND 12 K' ∧ χ 0 = x₀ ∧ 1 ≤ p ∧ 1 ≤ q ∧ threeHalvesRadius x₀ ≤ p * q ∧
    (∀ y ∈ ball (0 : RealFourSpace) 1, distSeedOrbit (D.spinor y) = framedDistSeedOrbit (χ y) (c (χ y)).snd ∧
      ‖covariantDeriv D.frame (bifundamentalDoubletFirstRep.positiveSpinorConnection D.frame D.potential) D.spinor y‖ ^ 2 + ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 ≤ frameDefectDensity branchedCoverMetric.orthonormalFrame c (χ y)) ∧
    ∀ u : RealFourSpace → ℝ, ContinuousOn u {x | 1 < threeHalvesRadius x ∧ threeHalvesRadius x < ρ} → (∀ x, 0 ≤ u x) → ∀ r < 1,
      IntegrableOn (fun y => u (χ y) * D.frame.volumeDensity y) (ball (0 : RealFourSpace) r) ∧ (∫ y in ball (0 : RealFourSpace) r, u (χ y) * D.frame.volumeDensity y) ≤ ∫ x in {x : RealFourSpace | |x 1 - x₀ 1| ≤ 1 / p ∧ |x 3 - x₀ 3| ≤ 1 / q ∧
        threeHalvesRadius x₀ - 1 ≤ threeHalvesRadius x ∧ threeHalvesRadius x ≤ threeHalvesRadius x₀ + 1}, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)
def FarZerosNearSeedOrbit : Prop := ∀ K δ : ℝ, 0 < δ → ∃ R₀, ∃ θ > 0, ∀ (L : DeckLattice) (ρ R₁ R₂ R₃ : ℝ) (Nz : ℂ → MatterSpace → EquationSpace) (c : RealFourSpace → FieldSpace),
  ∀ h ∈ unitary (GaugeAmbientAlgebra 2 2), 1 ≤ R₁ → 2 ≤ R₃ → AnnularEquivariantPerturbation R₁ R₂ Nz → JetBoundedBy 12 (fun _ => K) Nz → L.mesh ≤ θ →
  SolvesOn branchedCoverMetric.orthonormalFrame (rhsFromZetaFrame Nz) (tube ρ) c → IsDeckEquivariantField L ρ h c → (∀ x ∈ tube ρ, ‖(c x).snd‖ ≤ K) →
  (∀ ρ' < ρ, L.normalizedIntegral R₃ ρ' (fun x => frameDefectDensity branchedCoverMetric.orthonormalFrame c x + framedDistSeedOrbit x (c x).snd ^ 2) ≤ K) →
  ∀ x, R₀ ≤ threeHalvesRadius x → R₃ + 1 ≤ threeHalvesRadius x → threeHalvesRadius x + 1 < ρ → framedDistSeedOrbit x (c x).snd < δ

end MonopoleEquations
