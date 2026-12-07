import MonopoleEquations.NeckSplicingLimits.AffineChartForest
import MonopoleEquations.BubbleTreeModels.ThickenedRegion
import MonopoleEquations.BubblingCompactness.GaugeConvergenceStatements
import MonopoleEquations.BubblingCompactness.RadialGaugeStatements
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {ι : Type}

def affinePullback (A : GaugePotential r s) (z : RealFourSpace) (lam : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) : GaugePotential r s :=
  pullbackPotential A (affineRescale z lam L) fun _ => lam • L

def TendstoGaugedAffinePullback (l : Filter ι) (A : ι → GaugePotential r s) (z : ι → RealFourSpace) (lam : ι → ℝ) (L : ι → RealFourSpace →L[ℝ] RealFourSpace)
    (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (W : Set RealFourSpace) (A' : GaugePotential r s) : Prop :=
  EventuallyUnitaryLocally l g W ∧ TendstoSmoothLocally l W (fun n => gaugeTransform Frame.flat (g n) (affinePullback (A n) (z n) (lam n) (L n))) A'

structure AttachedChart (l : Filter ι) (U : Set RealFourSpace) (A : ι → GaugePotential r s) (z : ι → RealFourSpace) (lam : ι → ℝ)
    (L : ι → RealFourSpace →L[ℝ] RealFourSpace) (L₀ : RealFourSpace →L[ℝ] RealFourSpace) (z' : ι → RealFourSpace) (ρ : ι → ℝ) (L' : ι → RealFourSpace →L[ℝ] RealFourSpace)
    (L₀' : RealFourSpace →L[ℝ] RealFourSpace) (W : Set RealFourSpace) (att : RealFourSpace) : Prop where
  isOpen_and_isOpen_and_mem : IsOpen U ∧ IsOpen W ∧ att ∈ W
  eventually_contDiffOn : ∀ᶠ n in l, ContDiffOn ℝ ∞ (A n) U
  eventually_scale_pos : ∀ᶠ n in l, 0 < lam n ∧ 0 < ρ n ∧ ρ n ≤ 1
  tendsto_scale_ratio_zero : Tendsto (fun n => lam n / ρ n) l (𝓝 0)
  tendsto_linear_isInvertible : Tendsto L l (𝓝 L₀) ∧ L₀.IsInvertible ∧ Tendsto L' l (𝓝 L₀') ∧ L₀'.IsInvertible
  exists_tendsto_center : ∃ y : ι → RealFourSpace, Tendsto y l (𝓝 att) ∧ ∀ᶠ n in l, z n = affineRescale (z' n) (ρ n) (L' n) (y n)
  eventually_mapsTo_of_isCompact : ∀ K ⊆ W, IsCompact K → ∀ᶠ n in l, MapsTo (affineRescale (z' n) (ρ n) (L' n)) K U

def HasNeckAlmostFlatGauge (l : Filter ι) (A : ι → GaugePotential r s) (z : ι → RealFourSpace) (lam : ι → ℝ) (L : ι → RealFourSpace →L[ℝ] RealFourSpace)
    (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (G : RealFourSpace → GaugeAmbientAlgebra r s) (z' : ι → RealFourSpace) (ρ : ι → ℝ) (L' : ι → RealFourSpace →L[ℝ] RealFourSpace)
    (g' : ι → RealFourSpace → GaugeAmbientAlgebra r s) (ι₀ : GaugeAmbientAlgebra r s) : Prop :=
  ∃ θ > 0, ∀ η > 0, ∀ Λ ≥ (1 : ℝ), ∀ R₀ : ℝ, ∀ δ₀ > 0, ∃ R ≥ R₀, ∃ δ ∈ Ioc 0 δ₀, ∀ᶠ n in l,
    ∃ σ : RealFourSpace → GaugeAmbientAlgebra r s, IsSmoothUnitaryOn σ (annulus (z n) (R * lam n) (δ * ρ n)) ∧
      (∀ x ∈ annulus (z n) (R * lam n) (δ * ρ n), ‖gaugeTransform Frame.flat σ (A n) x‖ ≤
        η * neckWeight θ (R * lam n) (δ * ρ n) ‖x - z n‖ / ‖x - z n‖) ∧
      (∀ y, affineRescale (z n) (lam n) (L n) y ∈ annulus (z n) (R * lam n) (Λ * R * lam n) →
        ‖g n y * star (σ (affineRescale (z n) (lam n) (L n) y)) - G y‖ ≤ η) ∧
      ∀ y, affineRescale (z' n) (ρ n) (L' n) y ∈ annulus (z n) (δ * ρ n / Λ) (δ * ρ n) →
        ‖σ (affineRescale (z' n) (ρ n) (L' n) y) * star (g' n y) - star ι₀‖ ≤ η

def AnnulusTransitionOscillationBound : Prop := ∀ (r s : ℕ) (Λ : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ (A : GaugePotential r s) (h : RealFourSpace → GaugeAmbientAlgebra r s) (z : RealFourSpace)
  (a η : ℝ), 0 < a → ContDiffOn ℝ ∞ A (annulus z a (Λ * a)) → IsSmoothUnitaryOn h (annulus z a (Λ * a)) →
  (∀ x ∈ annulus z a (Λ * a), ‖A x‖ ≤ η / a ∧ ‖gaugeTransform Frame.flat h A x‖ ≤ η / a) →
  ∀ x ∈ annulus z a (Λ * a), ∀ y ∈ annulus z a (Λ * a), ‖h x - h y‖ ≤ C * η

def AffinePullbackPropertiesHold : Prop := ∀ (r s : ℕ) (A : GaugePotential r s) (z : RealFourSpace) (lam : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace),
  (∀ x y, ContinuousOn A (segment ℝ (affineRescale z lam L x) (affineRescale z lam L y)) →
    segmentParallelTransport (affinePullback A z lam L) x y = segmentParallelTransport A (affineRescale z lam L x) (affineRescale z lam L y)) ∧
  (∀ y, ‖affinePullback A z lam L y‖ ≤ 4 * |lam| * ‖L‖ * ‖A (affineRescale z lam L y)‖) ∧
  (L.IsInvertible → ∀ y, |lam| * ‖A (affineRescale z lam L y)‖ ≤ 4 * ‖L.inverse‖ * ‖affinePullback A z lam L y‖) ∧
  (∀ (g : RealFourSpace → GaugeAmbientAlgebra r s) y, DifferentiableAt ℝ g (affineRescale z lam L y) →
    affinePullback (gaugeTransform Frame.flat g A) z lam L y =
      gaugeTransform Frame.flat (g ∘ affineRescale z lam L) (affinePullback A z lam L) y) ∧
  (∀ U, ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ (affinePullback A z lam L) (affineRescale z lam L ⁻¹' U)) ∧
  affinePullback A 0 1 (ContinuousLinearMap.id ℝ RealFourSpace) = A ∧ affineRescale 0 1 (ContinuousLinearMap.id ℝ RealFourSpace) = id ∧
  ∀ v : TwoChartConnection r s, v.IsSmoothAntiSelfDual → ∃ C : ℝ, ∀ y, 1 ≤ ‖y‖ →
    ‖gaugeTransform Frame.flat (fun x => star (v.clutchingMap x)) v.potential y‖ ≤ C / ‖y‖ ^ 2

def ExistsNeckGaugeOfDecay : Prop := ∀ (r s : ℕ) (ι : Type) (l : Ultrafilter ι) (U : Set RealFourSpace) (A : ι → GaugePotential r s)
  (z : ι → RealFourSpace) (lam : ι → ℝ) (L : ι → RealFourSpace →L[ℝ] RealFourSpace) (L₀ : RealFourSpace →L[ℝ] RealFourSpace) (z' : ι → RealFourSpace) (ρ : ι → ℝ)
  (L' : ι → RealFourSpace →L[ℝ] RealFourSpace) (L₀' : RealFourSpace →L[ℝ] RealFourSpace) (W : Set RealFourSpace) (att : RealFourSpace) (g g' : ι → RealFourSpace → GaugeAmbientAlgebra r s)
  (v : TwoChartConnection r s) (A' : GaugePotential r s) (K K' : Set RealFourSpace),
  AttachedChart (l : Filter ι) U A z lam L L₀ z' ρ L' L₀' W att → v.IsSmoothAntiSelfDual → K.Finite → K'.Finite →
  TendstoGaugedAffinePullback (l : Filter ι) A z lam L g Kᶜ v.potential → TendstoGaugedAffinePullback (l : Filter ι) A z' ρ L' g' (W \ K') A' →
  ContDiffOn ℝ ∞ A' W →
  NeckPointwiseDecay (l : Filter ι) (fun n x => ‖fieldStrength Frame.flat (A n) x‖) z lam ρ →
  ∃ θ > 0, ∀ η > 0, ∀ Λ ≥ (1 : ℝ), ∀ R₀ : ℝ, ∀ δ₀ > 0, ∃ R ≥ R₀, ∃ δ ∈ Ioc 0 δ₀,
    ∃ ι₀ ∈ unitary (GaugeAmbientAlgebra r s), ∀ᶠ n in (l : Filter ι),
    ∃ σ : RealFourSpace → GaugeAmbientAlgebra r s, IsSmoothUnitaryOn σ (annulus (z n) (R * lam n) (δ * ρ n)) ∧
      (∀ x ∈ annulus (z n) (R * lam n) (δ * ρ n), ‖gaugeTransform Frame.flat σ (A n) x‖ ≤
        η * neckWeight θ (R * lam n) (δ * ρ n) ‖x - z n‖ / ‖x - z n‖) ∧
      (∀ y, affineRescale (z n) (lam n) (L n) y ∈ annulus (z n) (R * lam n) (Λ * R * lam n) →
        ‖g n y * star (σ (affineRescale (z n) (lam n) (L n) y)) - v.clutchingMap y‖ ≤ η) ∧
      ∀ y, affineRescale (z' n) (ρ n) (L' n) y ∈ annulus (z n) (δ * ρ n / Λ) (δ * ρ n) →
        ‖σ (affineRescale (z' n) (ρ n) (L' n) y) * star (g' n y) - star ι₀‖ ≤ η

def ExistsUniformNeckUnitaryOfDecay : Prop := ∀ (r s : ℕ) (ι : Type) (l : Ultrafilter ι) (U : Set RealFourSpace) (A : ι → GaugePotential r s)
  (z : ι → RealFourSpace) (lam : ι → ℝ) (L : ι → RealFourSpace →L[ℝ] RealFourSpace) (L₀ : RealFourSpace →L[ℝ] RealFourSpace) (z' : ι → RealFourSpace) (ρ : ι → ℝ)
  (L' : ι → RealFourSpace →L[ℝ] RealFourSpace) (L₀' : RealFourSpace →L[ℝ] RealFourSpace) (W : Set RealFourSpace) (att : RealFourSpace) (g g' : ι → RealFourSpace → GaugeAmbientAlgebra r s)
  (v : TwoChartConnection r s) (A' : GaugePotential r s) (K K' : Set RealFourSpace),
  AttachedChart (l : Filter ι) U A z lam L L₀ z' ρ L' L₀' W att → v.IsSmoothAntiSelfDual → K.Finite → K'.Finite →
  TendstoGaugedAffinePullback (l : Filter ι) A z lam L g Kᶜ v.potential → TendstoGaugedAffinePullback (l : Filter ι) A z' ρ L' g' (W \ K') A' →
  ContDiffOn ℝ ∞ A' W →
  NeckPointwiseDecay (l : Filter ι) (fun n x => ‖fieldStrength Frame.flat (A n) x‖) z lam ρ →
  ∃ ι₀ ∈ unitary (GaugeAmbientAlgebra r s), HasNeckAlmostFlatGauge (l : Filter ι) A z lam L g v.clutchingMap z' ρ L' g' ι₀

def SegmentNeckWeightIntegralBound : Prop := ∀ θ c : ℝ, 0 < θ → 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ (z x y : RealFourSpace) (a b : ℝ), 0 < a → 0 < b →
  (∀ σ ∈ Icc (0 : ℝ) 1, a ≤ ‖x + σ • (y - x) - z‖ ∧ ‖x + σ • (y - x) - z‖ ≤ b ∧
    c * (‖x - z‖ + σ * ‖y - x‖) ≤ ‖x + σ • (y - x) - z‖) →
  (∫ σ in (0 : ℝ)..1, ‖y - x‖ * (neckWeight θ a b ‖x + σ • (y - x) - z‖ / ‖x + σ • (y - x) - z‖)) ≤ C

def TendstoTransportAcrossNeck : Prop := ∀ (r s : ℕ) (ι : Type) (l : Ultrafilter ι) (U : Set RealFourSpace) (A : ι → GaugePotential r s)
  (z : ι → RealFourSpace) (lam : ι → ℝ) (L : ι → RealFourSpace →L[ℝ] RealFourSpace) (L₀ : RealFourSpace →L[ℝ] RealFourSpace) (z' : ι → RealFourSpace) (ρ : ι → ℝ)
  (L' : ι → RealFourSpace →L[ℝ] RealFourSpace) (L₀' : RealFourSpace →L[ℝ] RealFourSpace) (W : Set RealFourSpace) (att : RealFourSpace) (g g' : ι → RealFourSpace → GaugeAmbientAlgebra r s)
  (v : TwoChartConnection r s) (A' : GaugePotential r s) (K K' : Set RealFourSpace),
  AttachedChart (l : Filter ι) U A z lam L L₀ z' ρ L' L₀' W att → v.IsSmoothAntiSelfDual → K.Finite → K'.Finite →
  TendstoGaugedAffinePullback (l : Filter ι) A z lam L g Kᶜ v.potential → TendstoGaugedAffinePullback (l : Filter ι) A z' ρ L' g' (W \ K') A' →
  ContDiffOn ℝ ∞ A' W →
  ∀ ι₀ ∈ unitary (GaugeAmbientAlgebra r s),
  HasNeckAlmostFlatGauge (l : Filter ι) A z lam L g v.clutchingMap z' ρ L' g' ι₀ →
  ∀ (Y Y' d : ι → RealFourSpace) (μ : ι → ℝ) (Y₀ Y₀' θ₀ : RealFourSpace), ‖θ₀‖ = 1 → Tendsto Y l (𝓝 Y₀) → Tendsto Y' l (𝓝 Y₀') →
    Tendsto d l (𝓝 (L₀ θ₀)) → Tendsto (fun n => μ n / lam n) l atTop →
    Tendsto (fun n => μ n / ρ n) l (𝓝 0) → (∀ σ : ℝ, 0 ≤ σ → Y₀ + σ • θ₀ ∉ K) → Y₀' ≠ att →
    segment ℝ Y₀' att ⊆ W → (∀ w ∈ segment ℝ Y₀' att, w ∈ K' → w = att) →
    (∀ σ : ℝ, 0 ≤ σ → L₀ θ₀ + σ • L₀' (Y₀' - att) ≠ 0) →
    v.transportFromInfinity Y₀ θ₀ ∈ unitary (GaugeAmbientAlgebra r s) →
    Tendsto (fun R : ℝ => segmentParallelTransport v.potential (Y₀ + R • θ₀) Y₀ * v.clutchingMap (Y₀ + R • θ₀)) atTop (𝓝 (v.transportFromInfinity Y₀ θ₀)) →
    Tendsto (fun n => g n (Y n) *
        segmentParallelTransport (A n) (affineRescale (z n) (lam n) (L n) (Y n) + μ n • d n) (affineRescale (z n) (lam n) (L n) (Y n)) *
        segmentParallelTransport (A n) (affineRescale (z' n) (ρ n) (L' n) (Y' n)) (affineRescale (z n) (lam n) (L n) (Y n) + μ n • d n) *
        star (g' n (Y' n))) l (𝓝 (v.transportFromInfinity Y₀ θ₀ * star ι₀ * segmentParallelTransport A' Y₀' att))

def NeckGaugeCoordinateChange : Prop := ∀ (r s : ℕ) (ι : Type) (l : Ultrafilter ι) (A A₂ : ι → GaugePotential r s) (z z' z₂ z₂' : ι → RealFourSpace)
  (lam ρ : ι → ℝ) (L L' L₂ L₂' : ι → RealFourSpace →L[ℝ] RealFourSpace) (M M' : RealFourSpace →L[ℝ] RealFourSpace) (g g' g₂ g₂' : ι → RealFourSpace → GaugeAmbientAlgebra r s)
  (G h t : RealFourSpace → GaugeAmbientAlgebra r s) (ι₀ : GaugeAmbientAlgebra r s) (χ : RealFourSpace → RealFourSpace) (O U U₂ W₂ : Set RealFourSpace) (x₀ att₂ : RealFourSpace),
  HasNeckAlmostFlatGauge (l : Filter ι) A z lam L g G z' ρ L' g' ι₀ → ι₀ ∈ unitary (GaugeAmbientAlgebra r s) →
  AttachedChart (l : Filter ι) U₂ A₂ z₂ lam L₂ M z₂' ρ L₂' M' W₂ att₂ → IsOpen O → x₀ ∈ O → IsOpen U →
  MapsTo χ O U → ContDiffOn ℝ ∞ χ O → (fderiv ℝ χ x₀).IsInvertible → IsSmoothUnitaryOn h O → Tendsto z₂ l (𝓝 x₀) →
  (∀ᶠ n in (l : Filter ι), χ (z₂ n) = z n ∧ ContDiffOn ℝ ∞ (A n) U ∧
    EqOn (A₂ n) (gaugeTransform Frame.flat h (pullbackPotential (A n) χ (fderiv ℝ χ))) O) →
  ContinuousOn G {0}ᶜ → ContinuousAt t att₂ →
  (∀ Q, IsCompact Q → ∀ η > 0, ∀ᶠ n in (l : Filter ι), ∀ y ∈ Q, ∃ y', ‖y' - y‖ ≤ η ∧
    affineRescale (z n) (lam n) (L n) y' = χ (affineRescale (z₂ n) (lam n) (L₂ n) y) ∧
    g₂ n y = g n y' * star (h (affineRescale (z₂ n) (lam n) (L₂ n) y))) →
  (∃ δ₁ > 0, ∀ Q ⊆ ball att₂ δ₁ \ {att₂}, IsCompact Q → ∀ η > 0, ∀ᶠ n in (l : Filter ι), ∀ y ∈ Q, ∃ y',
    affineRescale (z' n) (ρ n) (L' n) y' = χ (affineRescale (z₂' n) (ρ n) (L₂' n) y) ∧ g' n y' ∈ unitary (GaugeAmbientAlgebra r s) ∧
    g₂' n y ∈ unitary (GaugeAmbientAlgebra r s) ∧
    ‖g' n y' * star (h (affineRescale (z₂' n) (ρ n) (L₂' n) y)) * star (g₂' n y) - t y‖ ≤ η) →
  HasNeckAlmostFlatGauge (l : Filter ι) A₂ z₂ lam L₂ g₂ G z₂' ρ L₂' g₂' (star (t att₂) * ι₀)

end MonopoleEquations
