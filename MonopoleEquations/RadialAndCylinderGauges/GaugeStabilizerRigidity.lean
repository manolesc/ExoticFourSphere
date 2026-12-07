import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace CommutatorOrthogonality

theorem eq_of_inner_sub_fderiv_eq_zero {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : Set ℂ) (f : ℂ → F) (p : F) (hU : IsOpen U) (hU' : IsPreconnected U)
    (hf : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (horth : ∀ z ∈ U, ∀ v, ⟪f z - p, fderiv ℝ f z v⟫ = 0)
    (z₀ : ℂ) (hz₀ : z₀ ∈ U) (h0 : f z₀ = p) : ∀ z ∈ U, f z = p := by
  intro z hz
  have hd : ∀ y ∈ U, HasFDerivAt (fun x => ‖f x - p‖ ^ 2)
      (2 • (innerSL ℝ (f y - p)).comp (fderiv ℝ f y)) y := fun y hy =>
    ((hf y hy).hasFDerivAt.sub_const p).norm_sq
  have hc := hU.is_const_of_fderiv_eq_zero (f := fun x => ‖f x - p‖ ^ 2) hU'
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      rw [(hd y hy).fderiv]
      ext v
      simpa [inner_sub_left] using horth y hy v) hz hz₀
  simp only [h0, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hc
  have : ‖f z - p‖ = 0 := by nlinarith [norm_nonneg (f z - p)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

theorem inner_mul_sub_mul_eq_zero_of_star_eq_neg (d A : ℍ) (hA : star A = -A) : ⟪d, d * A - A * d⟫ = 0 := by
  have hre : A.re = 0 := by
    have := congrArg (fun q : ℍ => q.re) hA
    simp at this; linarith
  rw [Quaternion.inner_def]
  simp [Quaternion.re_mul, hre]
  ring

theorem inner_mul_sub_mul_eq_zero_complex (d A : ℂ) : ⟪d, d * A - A * d⟫ = 0 := by
  rw [mul_comm, sub_self, inner_zero_right]

end CommutatorOrthogonality

namespace CommutatorOrthogonality

theorem eq_mul_toGaugeAlgebra_sub_of_eq_adjointAction_sub (S S' : GaugeAmbientAlgebra 2 2) (A : GaugeAlgebra) (hS : S ∈ unitary (GaugeAmbientAlgebra 2 2))
    (h : A = InfinitesimalGaugeAlgebra.adjointAction S A - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (S' * star S))
    (hT : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (S' * star S)) = S' * star S) :
    S' = S * InfinitesimalGaugeAlgebra.toGaugeAlgebra A - InfinitesimalGaugeAlgebra.toGaugeAlgebra A * S := by
  have h1 := congrArg InfinitesimalGaugeAlgebra.toGaugeAlgebra h
  rw [map_sub, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, hT] at h1
  have h2 : S' * star S = S * InfinitesimalGaugeAlgebra.toGaugeAlgebra A * star S - InfinitesimalGaugeAlgebra.toGaugeAlgebra A := by
    rw [eq_sub_iff_add_eq] at h1 ⊢; rw [add_comm]; exact h1
  have hu : star S * S = 1 := Unitary.star_mul_self_of_mem hS
  calc S' = S' * star S * S := by rw [mul_assoc, hu, mul_one]
    _ = (S * InfinitesimalGaugeAlgebra.toGaugeAlgebra A * star S - InfinitesimalGaugeAlgebra.toGaugeAlgebra A) * S := by rw [h2]
    _ = S * InfinitesimalGaugeAlgebra.toGaugeAlgebra A * (star S * S) - InfinitesimalGaugeAlgebra.toGaugeAlgebra A * S := by noncomm_ring
    _ = _ := by rw [hu, mul_one]

theorem fderiv_apply_eq_re_smul_add_im_smul (s : ℂ → GaugeAmbientAlgebra 2 2) (z v : ℂ) : fderiv ℝ s z v = v.re • derivAlongReal s z + v.im • derivAlongImag s z := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]; rfl

end CommutatorOrthogonality
open CommutatorOrthogonality

theorem gaugeStabilizerRigidity_of_gaugeActionCoordFormulas (hGF : GaugeActionCoordFormulas) (hGam : ActionKernelProperties) : GaugeStabilizerRigidity := by
  intro m U s c hm hU hs hc hfix z₀ hz₀ hγ z hz
  have hcen : ∀ g, s z₀ * g = g * s z₀ := (hGam.2.2.1 (s z₀) hγ).1
  obtain ⟨-, -, -, hG⟩ := hGF m U hm s hs c hc
  have hdiff : ∀ y ∈ U, DifferentiableAt ℝ s y := fun y hy =>
    (hs.contDiffOn.differentiableOn (by simp)).differentiableAt (hm.isOpen.mem_nhds hy)
  have key : ∀ y ∈ U, ∀ v : ℂ, fderiv ℝ s y v = (s y - s z₀) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (v.re • potentialRe m c y + v.im • potentialIm m c y) -
      InfinitesimalGaugeAlgebra.toGaugeAlgebra (v.re • potentialRe m c y + v.im • potentialIm m c y) * (s y - s z₀) := by
    intro y hy v
    obtain ⟨hAt, hAh, -, -, -, -, hTt, hTh, -⟩ := hG y hy
    have e1 : potentialRe m (planarGaugeAction m s c) y = potentialRe m c y := by unfold potentialRe; rw [hfix y hy]
    have e2 : potentialIm m (planarGaugeAction m s c) y = potentialIm m c y := by unfold potentialIm; rw [hfix y hy]
    rw [e1] at hAt; rw [e2] at hAh
    have ht := eq_mul_toGaugeAlgebra_sub_of_eq_adjointAction_sub (s y) (derivAlongReal s y) (potentialRe m c y) (hs.mem_unitary y hy) hAt hTt
    have hh := eq_mul_toGaugeAlgebra_sub_of_eq_adjointAction_sub (s y) (derivAlongImag s y) (potentialIm m c y) (hs.mem_unitary y hy) hAh hTh
    rw [fderiv_apply_eq_re_smul_add_im_smul, ht, hh, map_add, map_smul, map_smul]
    simp only [sub_mul, mul_sub, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hcen, smul_sub]
    abel
  have hU0 := hm.isOpen
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · let L : GaugeAmbientAlgebra 2 2 →L[ℝ] ℍ := (ContinuousLinearMap.proj a).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℍ) (Fin 2 → ℂ))
    have hL : ∀ y ∈ U, HasFDerivAt (fun x => (s x).1 a) (L.comp (fderiv ℝ s y)) y := fun y hy =>
      L.hasFDerivAt.comp y (hdiff y hy).hasFDerivAt
    refine eq_of_inner_sub_fderiv_eq_zero U (fun x => (s x).1 a) ((s z₀).1 a) hU0 hU
      (fun y hy => (hL y hy).differentiableAt) (fun y hy v => ?_) z₀ hz₀ rfl z hz
    rw [(hL y hy).fderiv]
    change ⟪(s y).1 a - (s z₀).1 a, (fderiv ℝ s y v).1 a⟫ = 0
    rw [key y hy v]
    have hst := congrArg (fun g : GaugeAmbientAlgebra 2 2 => g.1 a) (InfinitesimalGaugeAlgebra.star_toGaugeAlgebra (v.re • potentialRe m c y + v.im • potentialIm m c y))
    simp only [Prod.fst_star, Pi.star_apply, Prod.fst_neg, Pi.neg_apply] at hst
    simpa only [Prod.fst_sub, Prod.fst_mul, Pi.sub_apply, Pi.mul_apply] using inner_mul_sub_mul_eq_zero_of_star_eq_neg _ _ hst
  · let L : GaugeAmbientAlgebra 2 2 →L[ℝ] ℂ := (ContinuousLinearMap.proj b).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℍ) (Fin 2 → ℂ))
    have hL : ∀ y ∈ U, HasFDerivAt (fun x => (s x).2 b) (L.comp (fderiv ℝ s y)) y := fun y hy =>
      L.hasFDerivAt.comp y (hdiff y hy).hasFDerivAt
    refine eq_of_inner_sub_fderiv_eq_zero U (fun x => (s x).2 b) ((s z₀).2 b) hU0 hU
      (fun y hy => (hL y hy).differentiableAt) (fun y hy v => ?_) z₀ hz₀ rfl z hz
    rw [(hL y hy).fderiv]
    change ⟪(s y).2 b - (s z₀).2 b, (fderiv ℝ s y v).2 b⟫ = 0
    rw [key y hy v]
    simpa only [Prod.snd_sub, Prod.snd_mul, Pi.sub_apply, Pi.mul_apply] using inner_mul_sub_mul_eq_zero_complex _ _

theorem gaugeStabilizerRigidity [Fact GaugeActionCoordFormulas] [Fact ActionKernelProperties] : GaugeStabilizerRigidity :=
  gaugeStabilizerRigidity_of_gaugeActionCoordFormulas (Fact.out : GaugeActionCoordFormulas) (Fact.out : ActionKernelProperties)

instance instFactGaugeStabilizerRigidity [Fact GaugeActionCoordFormulas] [Fact ActionKernelProperties] : Fact GaugeStabilizerRigidity :=
  ⟨gaugeStabilizerRigidity⟩

end MonopoleEquations
