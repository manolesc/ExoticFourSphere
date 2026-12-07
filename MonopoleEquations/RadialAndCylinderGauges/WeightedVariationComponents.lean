import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedVariationComponents
open PlanarFieldEquations

section
variable {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A']
  [NormedAddCommGroup A''] [NormedSpace ℝ A''] [FiniteDimensional ℝ A'']

lemma scaledDerivBigONearOrigin_of_exponent_le (hO : ScaledDerivBigOCalculus) {a a' ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) (ha : a' ≤ a) :
    ScaledDerivBigONearOrigin a' ρ f := ((hO A ℝ ℝ ρ hρ).1 a a' f h).1 ha

lemma scaledDerivBigONearOrigin_of_radius_le (hO : ScaledDerivBigOCalculus) {a ρ ρ' : ℝ} (hρ : 0 < ρ) {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) (h1 : 0 < ρ')
    (h2 : ρ' ≤ ρ) : ScaledDerivBigONearOrigin a ρ' f := ((hO A ℝ ℝ ρ hρ).1 a a f h).2.1 ρ' h1 h2

lemma scaledDerivBigONearOrigin_congr (hO : ScaledDerivBigOCalculus) {a ρ : ℝ} (hρ : 0 < ρ) {f g : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f)
    (he : Set.EqOn f g (puncturedDisc (2 * ρ))) : ScaledDerivBigONearOrigin a ρ g := ((hO A ℝ ℝ ρ hρ).1 a a f h).2.2.2.2.1 g he

lemma scaledDerivBigONearOrigin_add (hO : ScaledDerivBigOCalculus) {a ρ : ℝ} (hρ : 0 < ρ) {f g : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) (hg : ScaledDerivBigONearOrigin a ρ g) :
    ScaledDerivBigONearOrigin a ρ (fun z => f z + g z) := ((hO A ℝ ℝ ρ hρ).1 a a f h).2.2.2.2.2.1 g hg

lemma scaledDerivBigONearOrigin_clm_apply (hO : ScaledDerivBigOCalculus) {a ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) (L : A →L[ℝ] A') :
    ScaledDerivBigONearOrigin a ρ (fun z => L (f z)) := ((hO A A' ℝ ρ hρ).1 a a f h).2.2.2.2.2.2.1 L

lemma scaledDerivBigONearOrigin_bilinear (hO : ScaledDerivBigOCalculus) {a a' ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → A} {g : ℂ → A'} (h : ScaledDerivBigONearOrigin a ρ f)
    (hg : ScaledDerivBigONearOrigin a' ρ g) (L : A →L[ℝ] A' →L[ℝ] A'') : ScaledDerivBigONearOrigin (a + a') ρ (fun z => L (f z) (g z)) :=
  ((hO A A' A'' ρ hρ).1 a a' f h).2.2.2.2.2.2.2.1 L g hg

lemma scaledDerivBigONearOrigin_prodMk (hO : ScaledDerivBigOCalculus) {a ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → A} {g : ℂ → A'} (h : ScaledDerivBigONearOrigin a ρ f)
    (hg : ScaledDerivBigONearOrigin a ρ g) : ScaledDerivBigONearOrigin a ρ (fun z => (f z, g z)) :=
  ((hO A A' ℝ ρ hρ).1 a a f h).2.2.2.2.2.2.2.2.1 g hg

lemma exists_scaledDerivBound_of_scaledDerivBigO (hO : ScaledDerivBigOCalculus) {a ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f)
    (hs : ContDiffOn ℝ ∞ f puncturedPlane) : ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C f :=
  ((hO A ℝ ℝ ρ hρ).1 a a f h).2.2.2.2.2.2.2.2.2.2 hs

lemma scaledDerivBigONearOrigin_of_forall_bound (hO : ScaledDerivBigOCalculus) {a ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) {f : ℂ → A}
    (hs : ContDiffOn ℝ ∞ f puncturedPlane) (h : ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C f) : ScaledDerivBigONearOrigin a ρ f :=
  (hO A ℝ ℝ ρ hρ).2.1 a f hs h h1

lemma scaledDerivBigONearOrigin_of_exponent_eq {a b ρ : ℝ} {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) (e : a = b) : ScaledDerivBigONearOrigin b ρ f := e ▸ h

lemma scaledDerivBigONearOrigin_neg (hO : ScaledDerivBigOCalculus) {a ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) :
    ScaledDerivBigONearOrigin a ρ (fun z => -f z) := by
  have := scaledDerivBigONearOrigin_clm_apply hO hρ h (-ContinuousLinearMap.id ℝ A)
  simpa using this

lemma scaledDerivBoundNearOrigin_mono_const {a C C' : ℝ} {j : ℕ} {f : ℂ → A} (h : ScaledDerivBoundNearOrigin a j C f) (hC : C ≤ C') : ScaledDerivBoundNearOrigin a j C' f :=
  fun z hz h1 => (h z hz h1).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (norm_nonneg _) _))

lemma weightedL2BoundAwayFromOrigin_mono_const {d C C' : ℝ} {j : ℕ} {f : ℂ → A} (h : WeightedL2BoundAwayFromOrigin d j C f) (hC : C ≤ C') : WeightedL2BoundAwayFromOrigin d j C' f :=
  ⟨h.1, h.2.trans hC⟩

lemma isOpen_re_lt (s₁ : ℝ) : IsOpen {w : ℂ | w.re < s₁} := isOpen_lt Complex.continuous_re continuous_const

lemma expBoundedOnLeftHalfPlane_mono_const {a s₀ : ℝ} {C C' : ℕ → ℝ} {f : ℂ → A} (h : ExpBoundedOnLeftHalfPlane a s₀ C f) (hC : ∀ j, C j ≤ C' j) :
    ExpBoundedOnLeftHalfPlane a s₀ C' f := fun j w hw =>
  (h j w hw).trans (mul_le_mul_of_nonneg_right (hC j) (Real.exp_pos _).le)

lemma expBoundedOnLeftHalfPlane_congr {a s₀ s₁ : ℝ} {C : ℕ → ℝ} {f g : ℂ → A} (hs : s₀ < s₁) (h : ExpBoundedOnLeftHalfPlane a s₀ C f)
    (hfg : Set.EqOn f g {w : ℂ | w.re < s₁}) : ExpBoundedOnLeftHalfPlane a s₀ C g := by
  intro j w hw
  have hw' : w ∈ {w : ℂ | w.re < s₁} := lt_of_le_of_lt hw hs
  have he : f =ᶠ[𝓝 w] g := Filter.eventuallyEq_of_mem ((isOpen_re_lt s₁).mem_nhds hw') hfg
  have := (he.iteratedFDeriv ℝ j).eq_of_nhds
  have hj := h j w hw
  simp only [iteratedFDerivNorm] at hj ⊢
  rw [← this]; exact hj
end

lemma scaledDerivBigONearOrigin_norm_rpow (hO : ScaledDerivBigOCalculus) {ρ : ℝ} (hρ : 0 < ρ) (b : ℝ) : ScaledDerivBigONearOrigin b ρ (fun z : ℂ => ‖z‖ ^ b) :=
  (hO ℝ ℝ ℝ ρ hρ).2.2.2.2.1 b
lemma scaledDerivBigONearOrigin_re (hO : ScaledDerivBigOCalculus) {ρ : ℝ} (hρ : 0 < ρ) : ScaledDerivBigONearOrigin 1 ρ (fun z : ℂ => z.re) :=
  (hO ℝ ℝ ℝ ρ hρ).2.2.2.2.2.1
lemma scaledDerivBigONearOrigin_im (hO : ScaledDerivBigOCalculus) {ρ : ℝ} (hρ : 0 < ρ) : ScaledDerivBigONearOrigin 1 ρ (fun z : ℂ => z.im) :=
  (hO ℝ ℝ ℝ ρ hρ).2.2.2.2.2.2.1

def connectionComponent (i : Fin 4) : FieldSpace →L[ℝ] GaugeAlgebra := piLpProj GaugeAlgebra i ∘L orthogonalSumFst _ _
lemma connectionComponent_apply (i : Fin 4) (w : FieldSpace) : connectionComponent i w = w.fst i := rfl
def evenConnectionComponents : FieldSpace →L[ℝ] GaugeAlgebra × GaugeAlgebra := (connectionComponent 0).prod (connectionComponent 2)
def oddConnectionComponents : FieldSpace →L[ℝ] GaugeAlgebra × GaugeAlgebra := (connectionComponent 1).prod (connectionComponent 3)
def spinorComponent : FieldSpace →L[ℝ] MatterSpace := orthogonalSumSnd _ _
lemma evenConnectionComponents_apply (w : FieldSpace) : evenConnectionComponents w = (w.fst 0, w.fst 2) := rfl
lemma oddConnectionComponents_apply (w : FieldSpace) : oddConnectionComponents w = (w.fst 1, w.fst 3) := rfl
lemma spinorComponent_apply (w : FieldSpace) : spinorComponent w = w.snd := rfl
lemma fst_add (v w : FieldSpace) (i : Fin 4) : (v + w).fst i = v.fst i + w.fst i := by
  rw [← connectionComponent_apply, map_add]; rfl
lemma snd_add (v w : FieldSpace) : (v + w).snd = v.snd + w.snd := by
  rw [← spinorComponent_apply, map_add]; rfl
lemma hyperbolicProductSeed_fst_zero (z : ℂ) : (hyperbolicProductSeed z).fst 0 = 0 := by simp [hyperbolicProductSeed]
lemma hyperbolicProductSeed_fst_two (z : ℂ) : (hyperbolicProductSeed z).fst 2 = 0 := by simp [hyperbolicProductSeed]

lemma exp_neg_two_lt : Real.exp (-2) < 1 / 4 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp (-2) = (Real.exp 1)⁻¹ ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
  rw [this]
  have h1 : (Real.exp 1)⁻¹ < 1 / 2 := by
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have h0 : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
  nlinarith

lemma exp_neg_one_lt : Real.exp (-1) < 1 / 2 := by
  have h := Real.exp_one_gt_d9
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith

end WeightedVariationComponents
end MonopoleEquations
