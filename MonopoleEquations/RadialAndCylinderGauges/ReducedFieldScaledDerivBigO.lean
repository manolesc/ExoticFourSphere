import MonopoleEquations.RadialAndCylinderGauges.ReducedFieldEquationIdentities
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Filter
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace ReducedFieldEquations

section
variable [Fact ScaledDerivBigOCalculus] {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A']
  [NormedAddCommGroup A''] [NormedSpace ℝ A''] [FiniteDimensional ℝ A''] {ρ a a' : ℝ}

lemma scaledDerivBigONearOrigin_mono (hρ : 0 < ρ) {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) (ha : a' ≤ a) : ScaledDerivBigONearOrigin a' ρ f :=
  (((Fact.out : ScaledDerivBigOCalculus) A ℝ ℝ ρ hρ).1 a a' f h).1 ha
lemma scaledDerivBigONearOrigin_congr (hρ : 0 < ρ) {f g : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) (hg : ∀ z ∈ puncturedDisc (2 * ρ), f z = g z) :
    ScaledDerivBigONearOrigin a ρ g :=
  (((Fact.out : ScaledDerivBigOCalculus) A ℝ ℝ ρ hρ).1 a a f h).2.2.2.2.1 g hg
lemma scaledDerivBigONearOrigin_add (hρ : 0 < ρ) {f g : ℂ → A} (hf : ScaledDerivBigONearOrigin a ρ f) (hg : ScaledDerivBigONearOrigin a ρ g) : ScaledDerivBigONearOrigin a ρ fun z => f z + g z :=
  (((Fact.out : ScaledDerivBigOCalculus) A ℝ ℝ ρ hρ).1 a a f hf).2.2.2.2.2.1 g hg
lemma scaledDerivBigONearOrigin_clm_comp (hρ : 0 < ρ) (L : A →L[ℝ] A') {f : ℂ → A} (hf : ScaledDerivBigONearOrigin a ρ f) : ScaledDerivBigONearOrigin a ρ fun z => L (f z) :=
  (((Fact.out : ScaledDerivBigOCalculus) A A' ℝ ρ hρ).1 a a f hf).2.2.2.2.2.2.1 L
lemma scaledDerivBigONearOrigin_bilinear (hρ : 0 < ρ) (L : A →L[ℝ] A' →L[ℝ] A'') {f : ℂ → A} {g : ℂ → A'} (hf : ScaledDerivBigONearOrigin a ρ f)
    (hg : ScaledDerivBigONearOrigin a' ρ g) : ScaledDerivBigONearOrigin (a + a') ρ fun z => L (f z) (g z) :=
  (((Fact.out : ScaledDerivBigOCalculus) A A' A'' ρ hρ).1 a a' f hf).2.2.2.2.2.2.2.1 L g hg
lemma scaledDerivBigONearOrigin_prod_mk (hρ : 0 < ρ) {f : ℂ → A} {g : ℂ → A'} (hf : ScaledDerivBigONearOrigin a ρ f) (hg : ScaledDerivBigONearOrigin a ρ g) :
    ScaledDerivBigONearOrigin a ρ fun z => (f z, g z) :=
  (((Fact.out : ScaledDerivBigOCalculus) A A' ℝ ρ hρ).1 a a f hf).2.2.2.2.2.2.2.2.1 g hg
lemma scaledDerivBigONearOrigin_const (hρ : 0 < ρ) (c : A) : ScaledDerivBigONearOrigin 0 ρ fun _ : ℂ => c :=
  (((Fact.out : ScaledDerivBigOCalculus) A ℝ ℝ ρ hρ).2.2.2.1 _ contDiffOn_const).1
lemma scaledDerivBigONearOrigin_re (hρ : 0 < ρ) : ScaledDerivBigONearOrigin 1 ρ fun z : ℂ => z.re := ((Fact.out : ScaledDerivBigOCalculus) ℝ ℝ ℝ ρ hρ).2.2.2.2.2.1
lemma scaledDerivBigONearOrigin_im (hρ : 0 < ρ) : ScaledDerivBigONearOrigin 1 ρ fun z : ℂ => z.im := ((Fact.out : ScaledDerivBigOCalculus) ℝ ℝ ℝ ρ hρ).2.2.2.2.2.2.1
lemma scaledDerivBigONearOrigin_neg (hρ : 0 < ρ) {f : ℂ → A} (hf : ScaledDerivBigONearOrigin a ρ f) : ScaledDerivBigONearOrigin a ρ fun z => -f z :=
  scaledDerivBigONearOrigin_congr hρ (scaledDerivBigONearOrigin_clm_comp hρ (-ContinuousLinearMap.id ℝ A) hf) (fun z _ => by simp)
lemma scaledDerivBigONearOrigin_smul (hρ : 0 < ρ) (c : ℝ) {f : ℂ → A} (hf : ScaledDerivBigONearOrigin a ρ f) : ScaledDerivBigONearOrigin a ρ fun z => c • f z :=
  scaledDerivBigONearOrigin_congr hρ (scaledDerivBigONearOrigin_clm_comp hρ (c • ContinuousLinearMap.id ℝ A) hf) (fun z _ => by simp)
lemma scaledDerivBigONearOrigin_sub (hρ : 0 < ρ) {f g : ℂ → A} (hf : ScaledDerivBigONearOrigin a ρ f) (hg : ScaledDerivBigONearOrigin a ρ g) : ScaledDerivBigONearOrigin a ρ fun z => f z - g z :=
  scaledDerivBigONearOrigin_congr hρ (scaledDerivBigONearOrigin_add hρ hf (scaledDerivBigONearOrigin_neg hρ hg)) (fun z _ => by simp [sub_eq_add_neg])
end

lemma norm_lt_and_ne_zero_of_mem_puncturedDisc {ρ : ℝ} {z : ℂ} (hz : z ∈ puncturedDisc (2 * ρ)) : ‖z‖ < 2 * ρ ∧ z ≠ 0 := by
  obtain ⟨h1, h2⟩ := hz
  exact ⟨by simpa using h1, h2⟩

lemma radialIntegral_congr_of_eqOn_puncturedDisc {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f g : ℂ → A) (ρ : ℝ)
    (hfg : ∀ x ∈ puncturedDisc (2 * ρ), f x = g x) (z : ℂ) (hz : z ∈ puncturedDisc (2 * ρ)) : radialIntegral 0 f z = radialIntegral 0 g z := by
  obtain ⟨hz1, hz0⟩ := norm_lt_and_ne_zero_of_mem_puncturedDisc hz
  unfold radialIntegral
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall (fun s hs => ?_)
  rw [Set.uIoc_of_le zero_le_one] at hs
  obtain ⟨hs0, hs1⟩ := hs
  rw [hfg]
  refine ⟨?_, ?_⟩
  · simp only [sub_zero, zero_add, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    calc s * ‖z‖ ≤ 1 * ‖z‖ := by gcongr
      _ < 2 * ρ := by linarith
  · simp only [sub_zero, zero_add, Set.mem_singleton_iff, smul_eq_zero, not_or]
    exact ⟨hs0.ne', hz0⟩

end ReducedFieldEquations
end MonopoleEquations
