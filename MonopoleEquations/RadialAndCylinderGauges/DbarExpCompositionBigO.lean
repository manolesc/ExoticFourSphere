import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped ContDiff Topology
open Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations

namespace DbarExpComposition

lemma continuousLinearMap_apply_eq_re_smul_add_im_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : ℂ →L[ℝ] E) (z : ℂ) :
    L z = z.re • L 1 + z.im • L Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  calc L z = L (z.re • (1 : ℂ) + z.im • Complex.I) := by rw [← hz]
    _ = _ := by rw [map_add, map_smul, map_smul]

lemma fderiv_comp_exp_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) (w : ℂ)
    (hf : DifferentiableAt ℝ f (Complex.exp w)) (v : ℂ) :
    fderiv ℝ (fun w => f (Complex.exp w)) w v = fderiv ℝ f (Complex.exp w) (v * Complex.exp w) := by
  have h1 : HasFDerivAt Complex.exp
      (((1 : ℂ →L[ℂ] ℂ).smulRight (Complex.exp w)).restrictScalars ℝ) w :=
    (Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ
  have h2 := hf.hasFDerivAt.comp w h1
  show fderiv ℝ (f ∘ Complex.exp) w v = _
  rw [h2.fderiv]
  simp

lemma dbar_comp_exp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : E →L[ℝ] E) (hJ : IsOrthogonalComplexStructure J)
    (f : ℂ → E) (w : ℂ) (hf : DifferentiableAt ℝ f (Complex.exp w)) :
    dbar J (fun w => f (Complex.exp w)) w =
      (Complex.exp w).re • dbar J f (Complex.exp w) + (Complex.exp w).im • J (dbar J f (Complex.exp w)) := by
  unfold dbar derivAlongReal derivAlongImag
  rw [fderiv_comp_exp_apply f w hf, fderiv_comp_exp_apply f w hf, one_mul,
    continuousLinearMap_apply_eq_re_smul_add_im_smul (fderiv ℝ f (Complex.exp w)) (Complex.exp w),
    continuousLinearMap_apply_eq_re_smul_add_im_smul (fderiv ℝ f (Complex.exp w)) (Complex.I * Complex.exp w)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    zero_add, map_add, map_smul, map_sub, hJ.1]
  module

end DbarExpComposition
open DbarExpComposition

theorem scaledBigOSubConstOfDbarBound_holds [Fact ExpBoundSubConstOfDbarBound] [Fact ScaledDerivBigOIffExpBound] [Fact LeftHalfPlaneExpBoundCalculus] [Fact ScaledDerivBigOCalculus] : ScaledBigOSubConstOfDbarBound := by
  intro E _ _ _ J hJ f a β ρ ha hβ0 hβ1 hρ hf hdb
  have hMC : ExpBoundSubConstOfDbarBound := Fact.out
  have hPO : ScaledDerivBigOIffExpBound := Fact.out
  have hcalc : LeftHalfPlaneExpBoundCalculus := Fact.out
  have hOC : ScaledDerivBigOCalculus := Fact.out
  set s₀ := Real.log ρ with hs₀
  set s₁ := Real.log (2 * ρ) with hs₁
  have hs : s₀ < s₁ := Real.log_lt_log hρ (by linarith)
  have hopen : IsOpen (puncturedDisc (2 * ρ)) := isOpen_ball.sdiff isClosed_singleton
  have hmaps : Set.MapsTo Complex.exp {w : ℂ | w.re < s₁} (puncturedDisc (2 * ρ)) := by
    intro w hw
    refine ⟨?_, Complex.exp_ne_zero w⟩
    rw [mem_ball_zero_iff, Complex.norm_exp]
    have := Real.exp_lt_exp.2 (show w.re < s₁ from hw)
    rwa [hs₁, Real.exp_log (by linarith)] at this
  have hexp : ContDiff ℝ ∞ Complex.exp := (Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ
  have hfs : ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ)) := hf.1
  have hFs : ContDiffOn ℝ ∞ (fun w => f (Complex.exp w)) {w : ℂ | w.re < s₁} :=
    hfs.comp hexp.contDiffOn hmaps
  set G : ℂ → E := fun z => z.re • dbar J f z + z.im • J (dbar J f z) with hG
  have hGO : ScaledDerivBigONearOrigin β ρ G := by
    obtain ⟨h1, -⟩ := hOC ℝ E E ρ hρ
    obtain ⟨h1', -⟩ := hOC E E E ρ hρ
    obtain ⟨-, -, -, -, hre, him, -⟩ := (hOC ℝ E E ρ hρ).2
    have hd := hdb
    obtain ⟨-, -, -, -, -, -, hJd, -⟩ := h1' (β - 1) (β - 1) (dbar J f) hd
    have hJd' := hJd J
    obtain ⟨-, -, -, -, -, -, -, hb1, -⟩ := h1 1 (β - 1) (fun z : ℂ => z.re) hre
    obtain ⟨-, -, -, -, -, -, -, hb2, -⟩ := h1 1 (β - 1) (fun z : ℂ => z.im) him
    have t1 := hb1 (ContinuousLinearMap.lsmul ℝ ℝ) (dbar J f) hd
    have t2 := hb2 (ContinuousLinearMap.lsmul ℝ ℝ) (fun z => J (dbar J f z)) hJd'
    obtain ⟨-, -, -, -, -, hadd, -⟩ := h1' (1 + (β - 1)) (1 + (β - 1)) _ t1
    have t3 := hadd _ t2
    have he : (1 : ℝ) + (β - 1) = β := by ring
    rw [he] at t3
    simpa [hG] using t3
  have hGs : ContDiffOn ℝ ∞ G (puncturedDisc (2 * ρ)) := hGO.1
  obtain ⟨CG, hCG⟩ := (hPO E β ρ G hρ hGs).1 hGO
  obtain ⟨CF, hCF⟩ := (hPO E (-a) ρ f hρ hfs).1 hf
  have hGE : ContDiffOn ℝ ∞ (fun w => G (Complex.exp w)) {w : ℂ | w.re < s₁} :=
    hGs.comp hexp.contDiffOn hmaps
  have hdbF : ExpBoundedOnLeftHalfPlane β s₀ CG (dbar J (fun w => f (Complex.exp w))) := by
    obtain ⟨h, -⟩ := hcalc E E E s₀ s₁ hs
    obtain ⟨-, -, -, -, -, heq, -⟩ := h β β _ CG hGE hCG
    apply heq
    intro w hw
    have hd : DifferentiableAt ℝ f (Complex.exp w) :=
      (hfs.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds (hmaps hw))
    rw [dbar_comp_exp J hJ f w hd]
  have hper : ∀ w : ℂ, w.re < s₁ →
      (fun w => f (Complex.exp w)) (w + 2 * Real.pi * Complex.I) = (fun w => f (Complex.exp w)) w := by
    intro w _
    simp only [Complex.exp_periodic w]
  obtain ⟨c, C'', hc⟩ := hMC E J hJ _ a β s₀ s₁ CF CG ha hβ0 hβ1 hs hFs hper hCF hdbF
  refine ⟨c, ?_⟩
  have hfc : ContDiffOn ℝ ∞ (fun z => f z - c) (puncturedDisc (2 * ρ)) := hfs.sub contDiffOn_const
  exact (hPO E β ρ (fun z => f z - c) hρ hfc).2 ⟨C'', hc⟩

instance instFactScaledBigOSubConstOfDbarBound
    [Fact ExpBoundSubConstOfDbarBound] [Fact ScaledDerivBigOIffExpBound] [Fact LeftHalfPlaneExpBoundCalculus] [Fact ScaledDerivBigOCalculus] : Fact ScaledBigOSubConstOfDbarBound := ⟨scaledBigOSubConstOfDbarBound_holds⟩

end MonopoleEquations
