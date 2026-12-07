import MonopoleEquations.RadialAndCylinderGauges.DbarDerivativeCommutation
open scoped ContDiff Topology
open Metric
noncomputable section
namespace MonopoleEquations
namespace DbarDerivativeCommutation
open PlanarFieldEquations

lemma derivsConstPlusBigOUpTo_zero_fderiv_of_dbar [Fact ScaledBigOSubConstOfDbarBound] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (J : E →L[ℝ] E) (hJ : IsOrthogonalComplexStructure J) {β ρ : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ) (v : ℂ)
    (hD : ∀ (a : ℝ) (g : ℂ → E), ScaledDerivBigONearOrigin a ρ g → ScaledDerivBigONearOrigin (a - 1) ρ fun z => fderiv ℝ g z v)
    (hEq : ∀ (a : ℝ) (g g' : ℂ → E), ScaledDerivBigONearOrigin a ρ g → Set.EqOn g g' (puncturedDisc (2 * ρ)) → ScaledDerivBigONearOrigin a ρ g')
    {f : ℂ → E} (hf : DerivsConstPlusBigOUpTo β ρ 0 f) (hdb : DerivsConstPlusBigOUpTo β ρ 0 (dbar J f)) :
    DerivsConstPlusBigOUpTo β ρ 0 (fun z => fderiv ℝ f z v) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c', hc'⟩ := hdb
  have sm := contDiffOn_puncturedDisc_of_sub_const hc
  have h1 : ScaledDerivBigONearOrigin (-(1 - β)) ρ (fun z => fderiv ℝ f z v) := by
    rw [neg_sub]; have := hD β _ hc; rwa [fderiv_sub_const_apply] at this
  have h2 : ScaledDerivBigONearOrigin (β - 1) ρ (dbar J fun z => fderiv ℝ f z v) := by
    have := hD β _ hc'; rw [fderiv_sub_const_apply] at this
    exact hEq _ _ _ this fun z hz => (dbar_fderiv_apply_eq_fderiv_dbar (isOpen_puncturedDisc _) J sm hz v).symm
  exact (Fact.out : ScaledBigOSubConstOfDbarBound) E J hJ _ (1 - β) β ρ (by linarith) hβ hβ1 hρ h1 h2

end DbarDerivativeCommutation
open PlanarFieldEquations DbarDerivativeCommutation

theorem derivsConstPlusBigOSuccOfDbar_holds [Fact ScaledBigOSubConstOfDbarBound] [Fact ScaledDerivBigOCalculus] [Fact DerivsConstPlusBigOCalculus] : DerivsConstPlusBigOSuccOfDbar := by
  intro E _ _ _ J hJ β ρ hβ hβ1 hρ j
  have oc := (Fact.out : ScaledDerivBigOCalculus) E E E ρ hρ
  have hEq : ∀ (a : ℝ) (g g' : ℂ → E), ScaledDerivBigONearOrigin a ρ g → Set.EqOn g g' (puncturedDisc (2 * ρ)) → ScaledDerivBigONearOrigin a ρ g' :=
    fun a g g' h he => (oc.1 a a g h).2.2.2.2.1 g' he
  have ht : ∀ (a : ℝ) (g : ℂ → E), ScaledDerivBigONearOrigin a ρ g → ScaledDerivBigONearOrigin (a - 1) ρ fun z => fderiv ℝ g z 1 :=
    fun a g h => (oc.1 a a g h).2.2.1
  have hh : ∀ (a : ℝ) (g : ℂ → E), ScaledDerivBigONearOrigin a ρ g → ScaledDerivBigONearOrigin (a - 1) ρ fun z => fderiv ℝ g z Complex.I :=
    fun a g h => (oc.1 a a g h).2.2.2.1
  induction j with
  | zero =>
    intro f hf hdb
    exact ⟨hf, derivsConstPlusBigOUpTo_zero_fderiv_of_dbar J hJ hβ hβ1 hρ 1 ht hEq hf hdb, derivsConstPlusBigOUpTo_zero_fderiv_of_dbar J hJ hβ hβ1 hρ Complex.I hh hEq hf hdb⟩
  | succ j ih =>
    intro f hf hdb
    obtain ⟨h0, hft, hfh⟩ := hf
    obtain ⟨-, hdt, hdh⟩ := hdb
    obtain ⟨c, hc⟩ := h0
    have sm := contDiffOn_puncturedDisc_of_sub_const hc
    have sc := (Fact.out : DerivsConstPlusBigOCalculus) E E E β ρ hβ hβ1 hρ j
    refine ⟨⟨c, hc⟩, ih _ hft ?_, ih _ hfh ?_⟩
    · exact (sc.2 _ hdt).2.2.2.1 _ fun z hz => (dbar_fderiv_apply_eq_fderiv_dbar (isOpen_puncturedDisc _) J sm hz 1).symm
    · exact (sc.2 _ hdh).2.2.2.1 _ fun z hz => (dbar_fderiv_apply_eq_fderiv_dbar (isOpen_puncturedDisc _) J sm hz Complex.I).symm

instance instFactDerivsConstPlusBigOSuccOfDbar [Fact ScaledBigOSubConstOfDbarBound] [Fact ScaledDerivBigOCalculus] [Fact DerivsConstPlusBigOCalculus] :
    Fact DerivsConstPlusBigOSuccOfDbar := ⟨derivsConstPlusBigOSuccOfDbar_holds⟩

end MonopoleEquations
