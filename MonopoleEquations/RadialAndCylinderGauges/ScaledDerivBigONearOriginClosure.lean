import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace DerivsConstPlusBigOUpTo

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
variable {A' : Type} [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A']
variable {A'' : Type} [NormedAddCommGroup A''] [NormedSpace ℝ A''] [FiniteDimensional ℝ A'']

theorem isOpen_puncturedDisc (ρ : ℝ) : IsOpen (puncturedDisc ρ) := isOpen_ball.sdiff isClosed_singleton

theorem scaledDerivBigONearOrigin_of_le (hO : ScaledDerivBigOCalculus) {ρ : ℝ} (hρ : 0 < ρ) {a a' : ℝ} {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f)
    (hle : a' ≤ a) : ScaledDerivBigONearOrigin a' ρ f :=
  ((hO A A A ρ hρ).1 a a' f h).1 hle
theorem scaledDerivBigONearOrigin_congr (hO : ScaledDerivBigOCalculus) {ρ : ℝ} (hρ : 0 < ρ) {a : ℝ} {f g : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f)
    (he : Set.EqOn f g (puncturedDisc (2 * ρ))) : ScaledDerivBigONearOrigin a ρ g :=
  ((hO A A A ρ hρ).1 a a f h).2.2.2.2.1 g he
theorem scaledDerivBigONearOrigin_add (hO : ScaledDerivBigOCalculus) {ρ : ℝ} (hρ : 0 < ρ) {a : ℝ} {f g : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f)
    (hg : ScaledDerivBigONearOrigin a ρ g) : ScaledDerivBigONearOrigin a ρ fun z => f z + g z :=
  ((hO A A A ρ hρ).1 a a f h).2.2.2.2.2.1 g hg
theorem scaledDerivBigONearOrigin_clm_comp (hO : ScaledDerivBigOCalculus) {ρ : ℝ} (hρ : 0 < ρ) {a : ℝ} {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f)
    (L : A →L[ℝ] A') : ScaledDerivBigONearOrigin a ρ fun z => L (f z) :=
  ((hO A A' A ρ hρ).1 a a f h).2.2.2.2.2.2.1 L
theorem scaledDerivBigONearOrigin_bilinear (hO : ScaledDerivBigOCalculus) {ρ : ℝ} (hρ : 0 < ρ) {a a' : ℝ} {f : ℂ → A} {g : ℂ → A'}
    (h : ScaledDerivBigONearOrigin a ρ f) (hg : ScaledDerivBigONearOrigin a' ρ g) (L : A →L[ℝ] A' →L[ℝ] A'') :
    ScaledDerivBigONearOrigin (a + a') ρ fun z => L (f z) (g z) :=
  ((hO A A' A'' ρ hρ).1 a a' f h).2.2.2.2.2.2.2.1 L g hg
theorem scaledDerivBigONearOrigin_of_contDiffOn (hO : ScaledDerivBigOCalculus) {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → A}
    (h : ContDiffOn ℝ ∞ f (ball 0 (2 * ρ))) : ScaledDerivBigONearOrigin 0 ρ f ∧ ScaledDerivBigONearOrigin 1 ρ fun z => f z - f 0 :=
  (hO A A A ρ hρ).2.2.2.1 f h
theorem scaledDerivBigONearOrigin_const (hO : ScaledDerivBigOCalculus) {ρ : ℝ} (hρ : 0 < ρ) (c : A) : ScaledDerivBigONearOrigin 0 ρ fun _ : ℂ => c :=
  (scaledDerivBigONearOrigin_of_contDiffOn hO hρ contDiffOn_const).1

theorem fderiv_add_apply {f g : ℂ → A} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (v : ℂ) : fderiv ℝ (fun x => f x + g x) z v = fderiv ℝ f z v + fderiv ℝ g z v := by
  show fderiv ℝ (f + g) z v = _
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]; rfl
theorem fderiv_clm_comp_apply {f : ℂ → A} {z : ℂ} (hf : DifferentiableAt ℝ f z) (L : A →L[ℝ] A') (v : ℂ) :
    fderiv ℝ (fun x => L (f x)) z v = L (fderiv ℝ f z v) := by
  have h := (L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [show (fun x => L (f x)) = ⇑L ∘ f from rfl, h]; rfl
theorem fderiv_bilinear_apply {f : ℂ → A} {g : ℂ → A'} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (L : A →L[ℝ] A' →L[ℝ] A'') (v : ℂ) :
    fderiv ℝ (fun x => L (f x) (g x)) z v = L (fderiv ℝ f z v) (g z) + L (f z) (fderiv ℝ g z v) := by
  have h := ((L.hasFDerivAt.comp z hf.hasFDerivAt).clm_apply hg.hasFDerivAt).fderiv
  rw [show (fun x => L (f x) (g x)) = fun x => (⇑L ∘ f) x (g x) from rfl, h]
  simp [add_comm]
theorem contDiffOn_fderiv_apply {f : ℂ → A} {U : Set ℂ} (hU : IsOpen U) (h : ContDiffOn ℝ ∞ f U) (v : ℂ) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z v) U :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 h).2.clm_apply contDiffOn_const

theorem derivsConstPlusBigOUpTo_exists_sub_const {β ρ : ℝ} : ∀ {j : ℕ} {f : ℂ → A}, DerivsConstPlusBigOUpTo β ρ j f → ∃ c, ScaledDerivBigONearOrigin β ρ fun z => f z - c
  | 0, _, h => h
  | _ + 1, _, h => h.1
theorem derivsConstPlusBigOUpTo_of_succ {β ρ : ℝ} : ∀ (j : ℕ) {f : ℂ → A}, DerivsConstPlusBigOUpTo β ρ (j + 1) f → DerivsConstPlusBigOUpTo β ρ j f
  | 0, _, h => h.1
  | j + 1, _, h => ⟨h.1, derivsConstPlusBigOUpTo_of_succ j h.2.1, derivsConstPlusBigOUpTo_of_succ j h.2.2⟩
theorem derivsConstPlusBigOUpTo_of_le {β ρ : ℝ} {f : ℂ → A} {i j : ℕ} (hij : i ≤ j) (h : DerivsConstPlusBigOUpTo β ρ j f) : DerivsConstPlusBigOUpTo β ρ i f := by
  induction hij with
  | refl => exact h
  | step _ ih => exact ih (derivsConstPlusBigOUpTo_of_succ _ h)
theorem contDiffOn_of_derivsConstPlusBigOUpTo {β ρ : ℝ} {j : ℕ} {f : ℂ → A} (h : DerivsConstPlusBigOUpTo β ρ j f) :
    ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ)) := by
  obtain ⟨c, hc⟩ := derivsConstPlusBigOUpTo_exists_sub_const h
  have := hc.1.add (contDiffOn_const (c := c))
  simpa using this
theorem differentiableAt_of_derivsConstPlusBigOUpTo {β ρ : ℝ} {j : ℕ} {f : ℂ → A} (h : DerivsConstPlusBigOUpTo β ρ j f) {z : ℂ} (hz : z ∈ puncturedDisc (2 * ρ)) :
    DifferentiableAt ℝ f z :=
  ((contDiffOn_of_derivsConstPlusBigOUpTo h).differentiableOn (by simp)).differentiableAt ((isOpen_puncturedDisc _).mem_nhds hz)
theorem scaledDerivBigONearOrigin_zero_of_derivsConstPlusBigOUpTo (hO : ScaledDerivBigOCalculus) {β ρ : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) {j : ℕ} {f : ℂ → A}
    (h : DerivsConstPlusBigOUpTo β ρ j f) : ScaledDerivBigONearOrigin 0 ρ f := by
  obtain ⟨c, hc⟩ := derivsConstPlusBigOUpTo_exists_sub_const h
  exact scaledDerivBigONearOrigin_congr hO hρ (scaledDerivBigONearOrigin_add hO hρ (scaledDerivBigONearOrigin_of_le hO hρ hc hβ.le) (scaledDerivBigONearOrigin_const hO hρ c)) fun z _ => by simp

end DerivsConstPlusBigOUpTo
end MonopoleEquations
