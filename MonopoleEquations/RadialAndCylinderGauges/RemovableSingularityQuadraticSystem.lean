import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations

namespace SingularExpansionCalculus

section
variable {β ρ : ℝ} {j : ℕ}

theorem bilinear_comp (hS : DerivsConstPlusBigOCalculus) (hβ : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (L : X →L[ℝ] Y →L[ℝ] Z) (f : ℂ → X) (g : ℂ → Y) (hf : DerivsConstPlusBigOUpTo β ρ j f) (hg : DerivsConstPlusBigOUpTo β ρ j g) :
    DerivsConstPlusBigOUpTo β ρ j (fun z => L (f z) (g z)) := by
  obtain ⟨-, -, -, -, -, -, hB, -⟩ := (hS X Y Z β ρ hβ hβ1 hρ j).2 f hf
  exact hB L g hg

theorem add (hS : DerivsConstPlusBigOCalculus) (hβ : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (f g : ℂ → X) (hf : DerivsConstPlusBigOUpTo β ρ j f) (hg : DerivsConstPlusBigOUpTo β ρ j g) :
    DerivsConstPlusBigOUpTo β ρ j (fun z => f z + g z) := by
  obtain ⟨-, -, -, -, hA, -⟩ := (hS X X X β ρ hβ hβ1 hρ j).2 f hf
  exact hA g hg

theorem congr_of_eqOn (hS : DerivsConstPlusBigOCalculus) (hβ : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (f g : ℂ → X) (hf : DerivsConstPlusBigOUpTo β ρ j f) (h : Set.EqOn f g (puncturedDisc (2 * ρ))) : DerivsConstPlusBigOUpTo β ρ j g := by
  obtain ⟨-, -, -, hE, -⟩ := (hS X X X β ρ hβ hβ1 hρ j).2 f hf
  exact hE g h

theorem singularExpansion_radialMomentIntegral (hS : DerivsConstPlusBigOCalculus) (hβ : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (f : ℂ → X) (hf : DerivsConstPlusBigOUpTo β ρ j f) (k : ℕ) : DerivsConstPlusBigOUpTo β ρ j (radialMomentIntegral k f) := by
  obtain ⟨-, -, -, -, -, -, -, hR⟩ := (hS X X X β ρ hβ hβ1 hρ j).2 f hf
  exact hR k

theorem scaledDerivBigONearOrigin_zero (hS : DerivsConstPlusBigOCalculus) (hβ : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (f : ℂ → X) (hf : DerivsConstPlusBigOUpTo β ρ j f) : ScaledDerivBigONearOrigin 0 ρ f :=
  ((hS X X X β ρ hβ hβ1 hρ j).2 f hf).1

theorem of_contDiff (hS : DerivsConstPlusBigOCalculus) (hβ : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (f : ℂ → X) (hf : ContDiff ℝ ∞ f) : DerivsConstPlusBigOUpTo β ρ j f :=
  (hS X X X β ρ hβ hβ1 hρ j).1 f hf.contDiffOn

theorem radialIntegral_zero_eq_radialMomentIntegral_one (hS : DerivsConstPlusBigOCalculus) (hRO : RadialMomentIntegralBounds) (hβ : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (f : ℂ → X) (hf : DerivsConstPlusBigOUpTo β ρ j f) : radialIntegral 0 f = radialMomentIntegral 1 f :=
  (hRO X 0 ρ 1 f hρ (by norm_num) (scaledDerivBigONearOrigin_zero hS hβ hβ1 hρ f hf)).2.2

end
end SingularExpansionCalculus
end MonopoleEquations

namespace MonopoleEquations
open PlanarFieldEquations
namespace SingularExpansionCalculus

theorem derivsConstPlusBigOUpTo_components_and_dbar (hS : DerivsConstPlusBigOCalculus) (hRO : RadialMomentIntegralBounds)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (J : E →L[ℝ] E)
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B₁ B₂ : A →L[ℝ] E →L[ℝ] E) (G : E →L[ℝ] E →L[ℝ] A) (H : E →L[ℝ] E →L[ℝ] E)
    {β ρ : ℝ} (f : ℂ → E) (a b : ℂ → A) (hβ : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    (h : ∀ z ∈ puncturedDisc (2 * ρ), a z = -z.im • radialIntegral 0 (fun x => G (f x) (f x)) z ∧
      b z = z.re • radialIntegral 0 (fun x => G (f x) (f x)) z ∧
      dbar J f z = B₁ (a z) (f z) + B₂ (b z) (f z) + H (f z) (f z))
    (j : ℕ) (hf : DerivsConstPlusBigOUpTo β ρ j f) : DerivsConstPlusBigOUpTo β ρ j a ∧ DerivsConstPlusBigOUpTo β ρ j b ∧ DerivsConstPlusBigOUpTo β ρ j (dbar J f) := by
  have hG : DerivsConstPlusBigOUpTo β ρ j (fun x => G (f x) (f x)) := bilinear_comp hS hβ hβ1 hρ G f f hf hf
  have hI : radialIntegral 0 (fun x => G (f x) (f x)) = radialMomentIntegral 1 (fun x => G (f x) (f x)) :=
    radialIntegral_zero_eq_radialMomentIntegral_one hS hRO hβ hβ1 hρ _ hG
  have hK : DerivsConstPlusBigOUpTo β ρ j (radialMomentIntegral 1 (fun x => G (f x) (f x))) := singularExpansion_radialMomentIntegral hS hβ hβ1 hρ _ hG 1
  have him : DerivsConstPlusBigOUpTo β ρ j (fun z : ℂ => -z.im) :=
    of_contDiff hS hβ hβ1 hρ _ (Complex.imCLM.contDiff.neg)
  have hre : DerivsConstPlusBigOUpTo β ρ j (fun z : ℂ => z.re) := of_contDiff hS hβ hβ1 hρ _ Complex.reCLM.contDiff
  have ha : DerivsConstPlusBigOUpTo β ρ j a := by
    refine congr_of_eqOn hS hβ hβ1 hρ _ a (bilinear_comp hS hβ hβ1 hρ (ContinuousLinearMap.lsmul ℝ ℝ) _ _ him hK) ?_
    intro z hz
    simp only [ContinuousLinearMap.lsmul_apply]
    rw [(h z hz).1, hI]
  have hb : DerivsConstPlusBigOUpTo β ρ j b := by
    refine congr_of_eqOn hS hβ hβ1 hρ _ b (bilinear_comp hS hβ hβ1 hρ (ContinuousLinearMap.lsmul ℝ ℝ) _ _ hre hK) ?_
    intro z hz
    simp only [ContinuousLinearMap.lsmul_apply]
    rw [(h z hz).2.1, hI]
  refine ⟨ha, hb, ?_⟩
  refine congr_of_eqOn hS hβ hβ1 hρ _ (dbar J f) (add hS hβ hβ1 hρ _ _ (add hS hβ hβ1 hρ _ _
    (bilinear_comp hS hβ hβ1 hρ B₁ a f ha hf) (bilinear_comp hS hβ hβ1 hρ B₂ b f hb hf)) (bilinear_comp hS hβ hβ1 hρ H f f hf hf)) ?_
  intro z hz
  exact ((h z hz).2.2).symm

theorem derivsConstPlusBigOUpTo_of_quadraticSystem (hS : DerivsConstPlusBigOCalculus) (hRO : RadialMomentIntegralBounds) (hSt : DerivsConstPlusBigOSuccOfDbar)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (J : E →L[ℝ] E) (hJ : IsOrthogonalComplexStructure J)
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B₁ B₂ : A →L[ℝ] E →L[ℝ] E) (G : E →L[ℝ] E →L[ℝ] A) (H : E →L[ℝ] E →L[ℝ] E)
    {β ρ : ℝ} (f : ℂ → E) (a b : ℂ → A) (hβ : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ) (hf0 : DerivsConstPlusBigOUpTo β ρ 0 f)
    (h : ∀ z ∈ puncturedDisc (2 * ρ), a z = -z.im • radialIntegral 0 (fun x => G (f x) (f x)) z ∧
      b z = z.re • radialIntegral 0 (fun x => G (f x) (f x)) z ∧
      dbar J f z = B₁ (a z) (f z) + B₂ (b z) (f z) + H (f z) (f z)) (j : ℕ) : DerivsConstPlusBigOUpTo β ρ j f := by
  induction j with
  | zero => exact hf0
  | succ j ih =>
    exact hSt E J hJ β ρ hβ hβ1 hρ j f ih (derivsConstPlusBigOUpTo_components_and_dbar hS hRO J B₁ B₂ G H f a b hβ hβ1 hρ h j ih).2.2

end SingularExpansionCalculus

theorem removableSingularityQuadraticSystem [Fact DerivsConstPlusBigOCalculus] [Fact DerivsConstPlusBigOSuccOfDbar] [Fact ExtendsSmoothlyOfDerivsConstPlusBigO] [Fact RadialMomentIntegralBounds] : RemovableSingularityQuadraticSystem := by
  intro E _ _ _ J hJ A _ _ _ B₁ B₂ G H β ρ f a b hβ hβ1 hρ hf0 h
  have hS : DerivsConstPlusBigOCalculus := Fact.out
  have hRO : RadialMomentIntegralBounds := Fact.out
  have hSt : DerivsConstPlusBigOSuccOfDbar := Fact.out
  have hX : ExtendsSmoothlyOfDerivsConstPlusBigO := Fact.out
  have hall := SingularExpansionCalculus.derivsConstPlusBigOUpTo_of_quadraticSystem hS hRO hSt J hJ B₁ B₂ G H f a b hβ hβ1 hρ hf0 h
  have hst := fun j => SingularExpansionCalculus.derivsConstPlusBigOUpTo_components_and_dbar hS hRO J B₁ B₂ G H f a b hβ hβ1 hρ h j (hall j)
  exact ⟨hX E β ρ hβ hβ1 hρ f hall, hX A β ρ hβ hβ1 hρ a (fun j => (hst j).1),
    hX A β ρ hβ hβ1 hρ b (fun j => (hst j).2.1)⟩

instance instFactRemovableSingularityQuadraticSystem [Fact DerivsConstPlusBigOCalculus] [Fact DerivsConstPlusBigOSuccOfDbar] [Fact ExtendsSmoothlyOfDerivsConstPlusBigO]
    [Fact RadialMomentIntegralBounds] : Fact RemovableSingularityQuadraticSystem := ⟨removableSingularityQuadraticSystem⟩

end MonopoleEquations
