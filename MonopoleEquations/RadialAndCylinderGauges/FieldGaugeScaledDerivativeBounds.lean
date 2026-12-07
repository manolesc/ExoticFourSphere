import MonopoleEquations.RadialAndCylinderGauges.FieldSymmetryActionIdentity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FieldGaugeAction
open PlanarFieldEquations

section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

section
variable [Fact ScaledDerivBigOCalculus] {ρ : ℝ} (hρ : 0 < ρ)
include hρ

theorem scaledDerivBigONearOrigin_of_exponent_le {a a' : ℝ} {f : ℂ → X} (hf : ScaledDerivBigONearOrigin a ρ f) (h : a' ≤ a) : ScaledDerivBigONearOrigin a' ρ f :=
  (((Fact.out : ScaledDerivBigOCalculus) X ℝ ℝ ρ hρ).1 a a' f hf).1 h
theorem scaledDerivBigONearOrigin_of_radius_le {a ρ' : ℝ} {f : ℂ → X} (hf : ScaledDerivBigONearOrigin a ρ f) (h0 : 0 < ρ') (h : ρ' ≤ ρ) : ScaledDerivBigONearOrigin a ρ' f :=
  (((Fact.out : ScaledDerivBigOCalculus) X ℝ ℝ ρ hρ).1 a a f hf).2.1 ρ' h0 h
theorem scaledDerivBigONearOrigin_congr_puncturedDisc {a : ℝ} {f g : ℂ → X} (hf : ScaledDerivBigONearOrigin a ρ f) (h : Set.EqOn f g (puncturedDisc (2 * ρ))) : ScaledDerivBigONearOrigin a ρ g :=
  (((Fact.out : ScaledDerivBigOCalculus) X ℝ ℝ ρ hρ).1 a a f hf).2.2.2.2.1 g h
theorem scaledDerivBigONearOrigin_add {a : ℝ} {f g : ℂ → X} (hf : ScaledDerivBigONearOrigin a ρ f) (hg : ScaledDerivBigONearOrigin a ρ g) : ScaledDerivBigONearOrigin a ρ fun z => f z + g z :=
  (((Fact.out : ScaledDerivBigOCalculus) X ℝ ℝ ρ hρ).1 a a f hf).2.2.2.2.2.1 g hg
theorem scaledDerivBigONearOrigin_continuousLinearMap {a : ℝ} {f : ℂ → X} (hf : ScaledDerivBigONearOrigin a ρ f) (L : X →L[ℝ] Y) : ScaledDerivBigONearOrigin a ρ fun z => L (f z) :=
  (((Fact.out : ScaledDerivBigOCalculus) X Y ℝ ρ hρ).1 a a f hf).2.2.2.2.2.2.1 L
theorem scaledDerivBigONearOrigin_bilinear {a a' : ℝ} {f : ℂ → X} {g : ℂ → Y} (hf : ScaledDerivBigONearOrigin a ρ f) (hg : ScaledDerivBigONearOrigin a' ρ g)
    (L : X →L[ℝ] Y →L[ℝ] Z) : ScaledDerivBigONearOrigin (a + a') ρ fun z => L (f z) (g z) :=
  (((Fact.out : ScaledDerivBigOCalculus) X Y Z ρ hρ).1 a a' f hf).2.2.2.2.2.2.2.1 L g hg
theorem scaledDerivBigONearOrigin_norm_rpow (b : ℝ) : ScaledDerivBigONearOrigin b ρ fun z : ℂ => ‖z‖ ^ b :=
  ((Fact.out : ScaledDerivBigOCalculus) ℝ ℝ ℝ ρ hρ).2.2.2.2.1 b
theorem scaledDerivBigONearOrigin_neg {a : ℝ} {f : ℂ → X} (hf : ScaledDerivBigONearOrigin a ρ f) : ScaledDerivBigONearOrigin a ρ fun z => -f z :=
  scaledDerivBigONearOrigin_continuousLinearMap hρ hf (-ContinuousLinearMap.id ℝ X)
theorem scaledDerivBigONearOrigin_sub {a : ℝ} {f g : ℂ → X} (hf : ScaledDerivBigONearOrigin a ρ f) (hg : ScaledDerivBigONearOrigin a ρ g) : ScaledDerivBigONearOrigin a ρ fun z => f z - g z := by
  simpa [sub_eq_add_neg] using scaledDerivBigONearOrigin_add hρ hf (scaledDerivBigONearOrigin_neg hρ hg)
theorem scaledDerivBigONearOrigin_apply {a : ℝ} {F : ℂ → X →L[ℝ] Y} {f : ℂ → X} (hF : ScaledDerivBigONearOrigin 0 ρ F) (hf : ScaledDerivBigONearOrigin a ρ f) :
    ScaledDerivBigONearOrigin a ρ fun z => F z (f z) := by
  simpa using scaledDerivBigONearOrigin_bilinear hρ hF hf (ContinuousLinearMap.id ℝ (X →L[ℝ] Y))
theorem scaledDerivBigONearOrigin_smul {a a' : ℝ} {s : ℂ → ℝ} {f : ℂ → X} (hs : ScaledDerivBigONearOrigin a ρ s) (hf : ScaledDerivBigONearOrigin a' ρ f) :
    ScaledDerivBigONearOrigin (a + a') ρ fun z => s z • f z := by
  simpa using scaledDerivBigONearOrigin_bilinear hρ hs hf (ContinuousLinearMap.lsmul ℝ ℝ)
end

section
variable [Fact AwayFromOriginCalculus]

theorem allDerivsBoundedAwayFromOrigin_of_weightedL2 {f : ℂ → X} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (hf : AllDerivsWeightedL2AwayFromOrigin f) : AllDerivsBoundedAwayFromOrigin f :=
  (((Fact.out : AwayFromOriginCalculus) X ℝ ℝ).1 f hs hf).1
theorem allDerivsWeightedL2AwayFromOrigin_derivAlongReal {f : ℂ → X} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (hf : AllDerivsWeightedL2AwayFromOrigin f) : AllDerivsWeightedL2AwayFromOrigin (derivAlongReal f) :=
  (((Fact.out : AwayFromOriginCalculus) X ℝ ℝ).1 f hs hf).2.2.1
theorem allDerivsWeightedL2AwayFromOrigin_derivAlongImag {f : ℂ → X} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (hf : AllDerivsWeightedL2AwayFromOrigin f) : AllDerivsWeightedL2AwayFromOrigin (derivAlongImag f) :=
  (((Fact.out : AwayFromOriginCalculus) X ℝ ℝ).1 f hs hf).2.2.2.1
theorem allDerivsWeightedL2AwayFromOrigin_congr {f g : ℂ → X} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (hf : AllDerivsWeightedL2AwayFromOrigin f) (h : Set.EqOn f g puncturedPlane) : AllDerivsWeightedL2AwayFromOrigin g :=
  (((Fact.out : AwayFromOriginCalculus) X ℝ ℝ).1 f hs hf).2.2.2.2.1 g h
theorem allDerivsWeightedL2AwayFromOrigin_add {f g : ℂ → X} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (hf : AllDerivsWeightedL2AwayFromOrigin f) (hs' : ContDiffOn ℝ ∞ g puncturedPlane)
    (hg : AllDerivsWeightedL2AwayFromOrigin g) : AllDerivsWeightedL2AwayFromOrigin fun z => f z + g z :=
  (((Fact.out : AwayFromOriginCalculus) X ℝ ℝ).1 f hs hf).2.2.2.2.2.1 g hs' hg
theorem allDerivsWeightedL2AwayFromOrigin_continuousLinearMap {f : ℂ → X} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (hf : AllDerivsWeightedL2AwayFromOrigin f) (L : X →L[ℝ] Y) :
    AllDerivsWeightedL2AwayFromOrigin fun z => L (f z) :=
  (((Fact.out : AwayFromOriginCalculus) X Y ℝ).1 f hs hf).2.2.2.2.2.2.1 L
theorem allDerivsWeightedL2AwayFromOrigin_bilinear_of_bounded {f : ℂ → X} {g : ℂ → Y} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (hf : AllDerivsWeightedL2AwayFromOrigin f) (hs' : ContDiffOn ℝ ∞ g puncturedPlane)
    (hg : AllDerivsBoundedAwayFromOrigin g) (L : X →L[ℝ] Y →L[ℝ] Z) : AllDerivsWeightedL2AwayFromOrigin fun z => L (f z) (g z) :=
  (((Fact.out : AwayFromOriginCalculus) X Y Z).1 f hs hf).2.2.2.2.2.2.2.1 L g hs' hg
theorem exists_weightedL2BoundAwayFromOrigin_of_norm_le {f : ℂ → X} {g : ℂ → Y} {K R : ℝ} (hf : ContinuousOn f puncturedPlane) (hg : ContinuousOn g puncturedPlane)
    (hgb : ∃ C, WeightedL2BoundAwayFromOrigin 0 0 C g) (h : ∀ z : ℂ, R ≤ ‖z‖ → ‖f z‖ ≤ K * ‖g z‖) : ∃ C, WeightedL2BoundAwayFromOrigin 0 0 C f :=
  ((Fact.out : AwayFromOriginCalculus) X Y ℝ).2.2.1 f g K R hf hg hgb h
theorem allDerivsBoundedAwayFromOrigin_comp_contDiff {f : ℂ → X} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (hf : AllDerivsBoundedAwayFromOrigin f) {G : X → Y} (hG : ContDiff ℝ ∞ G) :
    AllDerivsBoundedAwayFromOrigin fun z => G (f z) :=
  (((Fact.out : AwayFromOriginCalculus) X X Y).2.2.2.1 f f hs hs hf hf).2.2 G hG
theorem allDerivsWeightedL2AwayFromOrigin_sub_of_linear_system {G : ℂ → X} (l : X) {L₁ L₂ : ℂ → X →L[ℝ] X} (hG : ContDiffOn ℝ ∞ G puncturedPlane)
    (h1 : ContDiffOn ℝ ∞ L₁ puncturedPlane) (h2 : ContDiffOn ℝ ∞ L₂ puncturedPlane) (hb : ∃ C, ∀ z ∈ puncturedPlane, ‖G z‖ ≤ C)
    (h0 : ∃ C, WeightedL2BoundAwayFromOrigin 0 0 C fun z => G z - l) (f1 : AllDerivsWeightedL2AwayFromOrigin L₁) (f2 : AllDerivsWeightedL2AwayFromOrigin L₂)
    (hd : ∀ z ∈ puncturedPlane, derivAlongReal G z = L₁ z (G z) ∧ derivAlongImag G z = L₂ z (G z)) : AllDerivsWeightedL2AwayFromOrigin fun z => G z - l :=
  (((Fact.out : AwayFromOriginCalculus) X ℝ ℝ).2.2.2.2 G l L₁ L₂ hG h1 h2 hb h0 f1 f2 hd).2
theorem allDerivsWeightedL2AwayFromOrigin_neg {f : ℂ → X} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (hf : AllDerivsWeightedL2AwayFromOrigin f) : AllDerivsWeightedL2AwayFromOrigin fun z => -f z :=
  allDerivsWeightedL2AwayFromOrigin_continuousLinearMap hs hf (-ContinuousLinearMap.id ℝ X)
theorem allDerivsWeightedL2AwayFromOrigin_sub {f g : ℂ → X} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (hf : AllDerivsWeightedL2AwayFromOrigin f) (hs' : ContDiffOn ℝ ∞ g puncturedPlane)
    (hg : AllDerivsWeightedL2AwayFromOrigin g) : AllDerivsWeightedL2AwayFromOrigin fun z => f z - g z := by
  simpa [sub_eq_add_neg] using allDerivsWeightedL2AwayFromOrigin_add hs hf (hs'.neg) (allDerivsWeightedL2AwayFromOrigin_neg hs' hg)
end
end

end FieldGaugeAction
end MonopoleEquations
