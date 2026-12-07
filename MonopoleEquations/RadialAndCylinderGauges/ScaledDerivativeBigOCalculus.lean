import MonopoleEquations.RadialAndCylinderGauges.ScaledCovariantDerivative
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedDerivativeClosure
open PlanarFieldEquations

section
variable {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A']
  [NormedAddCommGroup A''] [NormedSpace ℝ A''] [FiniteDimensional ℝ A'']

theorem scaledDerivBoundNearOrigin_mono_const {a : ℝ} {j : ℕ} {C C' : ℝ} {f : ℂ → A} (h : ScaledDerivBoundNearOrigin a j C f) (hC : C ≤ C') : ScaledDerivBoundNearOrigin a j C' f :=
  fun z hz hz1 => (h z hz hz1).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (norm_nonneg z) a))

theorem scaledDerivBigONearOrigin_of_exponent_eq {a b ρ : ℝ} {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) (hab : a = b) : ScaledDerivBigONearOrigin b ρ f := hab ▸ h

variable [Fact ScaledDerivBigOCalculus] {ρ : ℝ}

theorem scaledDerivBigONearOrigin_mono_exponent_of_pos (hρ : 0 < ρ) {a a' : ℝ} {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) (ha : a' ≤ a) : ScaledDerivBigONearOrigin a' ρ f :=
  (((Fact.out : ScaledDerivBigOCalculus) A A A ρ hρ).1 a a' f h).1 ha

theorem scaledDerivBigONearOrigin_derivAlongReal_of_pos (hρ : 0 < ρ) {a : ℝ} {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) : ScaledDerivBigONearOrigin (a - 1) ρ (derivAlongReal f) :=
  (((Fact.out : ScaledDerivBigOCalculus) A A A ρ hρ).1 a a f h).2.2.1

theorem scaledDerivBigONearOrigin_derivAlongImag_of_pos (hρ : 0 < ρ) {a : ℝ} {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) : ScaledDerivBigONearOrigin (a - 1) ρ (derivAlongImag f) :=
  (((Fact.out : ScaledDerivBigOCalculus) A A A ρ hρ).1 a a f h).2.2.2.1

theorem scaledDerivBigONearOrigin_congr_of_pos (hρ : 0 < ρ) {a : ℝ} {f g : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) (hg : Set.EqOn f g (puncturedDisc (2 * ρ))) :
    ScaledDerivBigONearOrigin a ρ g :=
  (((Fact.out : ScaledDerivBigOCalculus) A A A ρ hρ).1 a a f h).2.2.2.2.1 g hg

theorem scaledDerivBigONearOrigin_add_of_pos (hρ : 0 < ρ) {a : ℝ} {f g : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) (hg : ScaledDerivBigONearOrigin a ρ g) :
    ScaledDerivBigONearOrigin a ρ fun z => f z + g z :=
  (((Fact.out : ScaledDerivBigOCalculus) A A A ρ hρ).1 a a f h).2.2.2.2.2.1 g hg

theorem scaledDerivBigONearOrigin_clm_apply (hρ : 0 < ρ) {a : ℝ} {f : ℂ → A} (L : A →L[ℝ] A') (h : ScaledDerivBigONearOrigin a ρ f) :
    ScaledDerivBigONearOrigin a ρ fun z => L (f z) :=
  (((Fact.out : ScaledDerivBigOCalculus) A A' A ρ hρ).1 a a f h).2.2.2.2.2.2.1 L

theorem scaledDerivBigONearOrigin_bilin_add (hρ : 0 < ρ) {a a' : ℝ} {f : ℂ → A} {g : ℂ → A'} (L : A →L[ℝ] A' →L[ℝ] A'')
    (h : ScaledDerivBigONearOrigin a ρ f) (hg : ScaledDerivBigONearOrigin a' ρ g) : ScaledDerivBigONearOrigin (a + a') ρ fun z => L (f z) (g z) :=
  (((Fact.out : ScaledDerivBigOCalculus) A A' A'' ρ hρ).1 a a' f h).2.2.2.2.2.2.2.1 L g hg

theorem scaledDerivBigONearOrigin_prodMk (hρ : 0 < ρ) {a : ℝ} {f : ℂ → A} {g : ℂ → A'} (h : ScaledDerivBigONearOrigin a ρ f) (hg : ScaledDerivBigONearOrigin a ρ g) :
    ScaledDerivBigONearOrigin a ρ fun z => (f z, g z) :=
  (((Fact.out : ScaledDerivBigOCalculus) A A' A ρ hρ).1 a a f h).2.2.2.2.2.2.2.2.1 g hg

theorem exists_scaledDerivBound_of_scaledDerivBigO (hρ : 0 < ρ) {a : ℝ} {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) (hs : ContDiffOn ℝ ∞ f puncturedPlane) :
    ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C f :=
  (((Fact.out : ScaledDerivBigOCalculus) A A A ρ hρ).1 a a f h).2.2.2.2.2.2.2.2.2.2 hs

theorem scaledDerivBigO_of_forall_exists_scaledDerivBound (hρ : 0 < ρ) {a : ℝ} {f : ℂ → A} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (h : ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C f)
    (h1 : ρ ≤ 1) : ScaledDerivBigONearOrigin a ρ f :=
  ((Fact.out : ScaledDerivBigOCalculus) A A A ρ hρ).2.1 a f hs h h1

theorem scaledDerivBigONearOrigin_const (hρ : 0 < ρ) (c : A) : ScaledDerivBigONearOrigin 0 ρ fun _ : ℂ => c :=
  (((Fact.out : ScaledDerivBigOCalculus) A A A ρ hρ).2.2.2.1 (fun _ => c) contDiffOn_const).1

theorem scaledDerivBigONearOrigin_fun_norm_rpow (hρ : 0 < ρ) (b : ℝ) : ScaledDerivBigONearOrigin b ρ fun z : ℂ => ‖z‖ ^ b :=
  ((Fact.out : ScaledDerivBigOCalculus) ℝ ℝ ℝ ρ hρ).2.2.2.2.1 b

theorem scaledDerivBigONearOrigin_re (hρ : 0 < ρ) : ScaledDerivBigONearOrigin 1 ρ fun z : ℂ => z.re :=
  ((Fact.out : ScaledDerivBigOCalculus) ℝ ℝ ℝ ρ hρ).2.2.2.2.2.1

theorem scaledDerivBigONearOrigin_im (hρ : 0 < ρ) : ScaledDerivBigONearOrigin 1 ρ fun z : ℂ => z.im :=
  ((Fact.out : ScaledDerivBigOCalculus) ℝ ℝ ℝ ρ hρ).2.2.2.2.2.2.1

end

section
variable {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A']
  [NormedAddCommGroup A''] [NormedSpace ℝ A''] [FiniteDimensional ℝ A''] [Fact AwayFromOriginCalculus]

theorem allDerivsBounded_of_allDerivsWeightedL2 {f : ℂ → A} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (h : AllDerivsWeightedL2AwayFromOrigin f) : AllDerivsBoundedAwayFromOrigin f :=
  ((Fact.out : AwayFromOriginCalculus) A A A).1 f hs h |>.1

theorem allDerivsWeightedL2AwayFromOrigin_congr {f g : ℂ → A} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (h : AllDerivsWeightedL2AwayFromOrigin f) (hg : Set.EqOn f g puncturedPlane) : AllDerivsWeightedL2AwayFromOrigin g :=
  (((Fact.out : AwayFromOriginCalculus) A A A).1 f hs h).2.2.2.2.1 g hg

theorem allDerivsWeightedL2AwayFromOrigin_add {f g : ℂ → A} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (h : AllDerivsWeightedL2AwayFromOrigin f) (hgs : ContDiffOn ℝ ∞ g puncturedPlane)
    (hg : AllDerivsWeightedL2AwayFromOrigin g) : AllDerivsWeightedL2AwayFromOrigin fun z => f z + g z :=
  (((Fact.out : AwayFromOriginCalculus) A A A).1 f hs h).2.2.2.2.2.1 g hgs hg

theorem allDerivsWeightedL2AwayFromOrigin_clm_apply {f : ℂ → A} (L : A →L[ℝ] A') (hs : ContDiffOn ℝ ∞ f puncturedPlane) (h : AllDerivsWeightedL2AwayFromOrigin f) :
    AllDerivsWeightedL2AwayFromOrigin fun z => L (f z) :=
  (((Fact.out : AwayFromOriginCalculus) A A' A).1 f hs h).2.2.2.2.2.2.1 L

theorem allDerivsWeightedL2_bilin_of_allDerivsBounded {f : ℂ → A} {g : ℂ → A'} (L : A →L[ℝ] A' →L[ℝ] A'') (hs : ContDiffOn ℝ ∞ f puncturedPlane) (h : AllDerivsWeightedL2AwayFromOrigin f)
    (hgs : ContDiffOn ℝ ∞ g puncturedPlane) (hg : AllDerivsBoundedAwayFromOrigin g) : AllDerivsWeightedL2AwayFromOrigin fun z => L (f z) (g z) :=
  (((Fact.out : AwayFromOriginCalculus) A A' A'').1 f hs h).2.2.2.2.2.2.2.1 L g hgs hg

theorem allDerivsBoundedAwayFromOrigin_comp_contDiff {f : ℂ → A} (G : A → A'') (hG : ContDiff ℝ ∞ G) (hs : ContDiffOn ℝ ∞ f puncturedPlane) (hb : AllDerivsBoundedAwayFromOrigin f) :
    AllDerivsBoundedAwayFromOrigin fun z => G (f z) :=
  (((Fact.out : AwayFromOriginCalculus) A A A'').2.2.2.1 f f hs hs hb hb).2.2 G hG

end

end WeightedDerivativeClosure
end MonopoleEquations
