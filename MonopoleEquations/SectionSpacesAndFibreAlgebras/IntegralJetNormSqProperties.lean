import MonopoleEquations.SectionSpacesAndFibreAlgebras.FirstOrderOperatorCommutator
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorEstimate

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem integrableOn_jetNormSq {K : Set RealFourSpace} (hK : IsCompact K) {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    IntegrableOn (jetNormSq k f) K := (continuous_jetNormSq hf).continuousOn.integrableOn_compact hK

theorem integrableOn_jetNormSq_of_contDiffOn {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {f : RealFourSpace → A}
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) : IntegrableOn (jetNormSq k f) K :=
  ((continuousOn_jetNormSq hU hf).mono hKU).integrableOn_compact hK

theorem integralJetNormSq_nonneg {K : Set RealFourSpace} (hK : IsCompact K) (k : ℕ) (f : RealFourSpace → A) : 0 ≤ integralJetNormSq K k f :=
  setIntegral_nonneg hK.isClosed.measurableSet fun x _ => jetNormSq_nonneg k f x

theorem integralJetNormSq_mono_set {K K' : Set RealFourSpace} (hK' : IsCompact K') (hKK : K ⊆ K') {k : ℕ} {f : RealFourSpace → A}
    (hi : IntegrableOn (jetNormSq k f) K') : integralJetNormSq K k f ≤ integralJetNormSq K' k f :=
  setIntegral_mono_set_of_nonneg hK' hKK hi fun x _ => jetNormSq_nonneg k f x

theorem integralJetNormSq_le_succ {K : Set RealFourSpace} (hK : IsCompact K) {k : ℕ} {f : RealFourSpace → A}
    (hi : IntegrableOn (jetNormSq (k + 1) f) K) : integralJetNormSq K k f ≤ integralJetNormSq K (k + 1) f :=
  setIntegral_mono_of_nonneg hK (fun x _ => jetNormSq_nonneg k f x) hi fun x _ => jetNormSq_le_succ k f x

theorem integralJetNormSq_congr {K : Set RealFourSpace} (hK : IsCompact K) {k : ℕ} {f g : RealFourSpace → A}
    (h : ∀ x ∈ K, f =ᶠ[𝓝 x] g) : integralJetNormSq K k f = integralJetNormSq K k g :=
  setIntegral_congr_fun hK.isClosed.measurableSet fun x hx => jetNormSq_congr_of_eventuallyEq (h x hx)
end

theorem setIntegral_le_linear_combination {K : Set RealFourSpace} (hK : IsCompact K) {h F G : RealFourSpace → ℝ} (a c : ℝ) (h0 : ∀ x ∈ K, 0 ≤ h x)
    (hF : IntegrableOn F K) (hG : IntegrableOn G K) (hle : ∀ x ∈ K, h x ≤ a * F x + c * G x) :
    ∫ x in K, h x ≤ a * (∫ x in K, F x) + c * (∫ x in K, G x) := by
  refine (setIntegral_mono_of_nonneg hK h0 ((hF.const_mul a).add (hG.const_mul c)) hle).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hF.const_mul a) (hG.const_mul c), integral_const_mul, integral_const_mul]

theorem le_max_zero_mul_of_le_mul {a C s : ℝ} (h : a ≤ C * s) (hs : 0 ≤ s) : a ≤ max C 0 * s :=
  h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)

theorem sq_le_two_mul_sq_add_of_le_add (u v : ℝ) (huv : 0 ≤ u) (hv : 0 ≤ v) {w : ℝ} (hw : 0 ≤ w) (h : w ≤ u + v) :
    w ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (u - v)]

end FirstOrderOperatorEstimate
end MonopoleEquations
