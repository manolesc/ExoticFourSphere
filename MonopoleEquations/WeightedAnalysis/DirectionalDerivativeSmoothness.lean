import MonopoleEquations.WeightedAnalysis.CircleFluxEstimates
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace InfinitesimalGaugeActionComponents
open PlanarFieldEquations ModelDeformationComplex

section
variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

theorem fderiv_bilinear_apply (L : A →L[ℝ] B →L[ℝ] C) {f : ℂ → A} {g : ℂ → B} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (w : ℂ) :
    fderiv ℝ (fun y => L (f y) (g y)) z w = L (fderiv ℝ f z w) (g z) + L (f z) (fderiv ℝ g z w) := by
  rw [L.fderiv_of_bilinear hf hg]
  simp [add_comm]

theorem derivAlongReal_bilinear (L : A →L[ℝ] B →L[ℝ] C) {f : ℂ → A} {g : ℂ → B} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : derivAlongReal (fun y => L (f y) (g y)) z = L (derivAlongReal f z) (g z) + L (f z) (derivAlongReal g z) :=
  fderiv_bilinear_apply L hf hg 1

theorem derivAlongImag_bilinear (L : A →L[ℝ] B →L[ℝ] C) {f : ℂ → A} {g : ℂ → B} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : derivAlongImag (fun y => L (f y) (g y)) z = L (derivAlongImag f z) (g z) + L (f z) (derivAlongImag g z) :=
  fderiv_bilinear_apply L hf hg Complex.I

theorem derivAlongReal_congr {f g : ℂ → A} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : derivAlongReal f z = derivAlongReal g z := by
  simp only [derivAlongReal, h.fderiv_eq]

theorem derivAlongImag_congr {f g : ℂ → A} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : derivAlongImag f z = derivAlongImag g z := by
  simp only [derivAlongImag, h.fderiv_eq]

theorem derivAlongReal_neg (f : ℂ → A) (z : ℂ) : derivAlongReal (fun y => -f y) z = -derivAlongReal f z := by
  simp [derivAlongReal]

theorem derivAlongImag_neg (f : ℂ → A) (z : ℂ) : derivAlongImag (fun y => -f y) z = -derivAlongImag f z := by
  simp [derivAlongImag]

theorem derivAlongReal_add {f g : ℂ → A} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivAlongReal (fun y => f y + g y) z = derivAlongReal f z + derivAlongReal g z := by
  simp only [derivAlongReal]; rw [fderiv_fun_add hf hg]; rfl

theorem derivAlongImag_add {f g : ℂ → A} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivAlongImag (fun y => f y + g y) z = derivAlongImag f z + derivAlongImag g z := by
  simp only [derivAlongImag]; rw [fderiv_fun_add hf hg]; rfl

theorem derivAlongReal_derivAlongImag {f : ℂ → A} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) : derivAlongReal (derivAlongImag f) z = derivAlongImag (derivAlongReal f) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h1 : derivAlongReal (derivAlongImag f) z = fderiv ℝ (fderiv ℝ f) z 1 Complex.I := by
    show fderiv ℝ (fun y => fderiv ℝ f y Complex.I) z 1 = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
  have h2 : derivAlongImag (derivAlongReal f) z = fderiv ℝ (fderiv ℝ f) z Complex.I 1 := by
    show fderiv ℝ (fun y => fderiv ℝ f y 1) z Complex.I = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
  rw [h1, h2]
  exact hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) 1 Complex.I

variable {U : Set ℂ}
theorem differentiableAt_of_contDiffOn (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℝ f z := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)

theorem contDiffOn_derivAlongReal (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (derivAlongReal f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem contDiffOn_derivAlongImag (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (derivAlongImag f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem contDiffOn_bilinear_apply (L : A →L[ℝ] B →L[ℝ] C) {f : ℂ → A} {g : ℂ → B} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (fun y => L (f y) (g y)) U :=
  L.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.prodMk hg)

end

section
variable {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U)
include hm hc

theorem contDiffOn_fieldComponent (i : Fin 4) : ContDiffOn ℝ ∞ (fun y => (c y).fst i) U :=
  (connectionComponent i).contDiff.comp_contDiffOn hc

theorem contDiffOn_potentialRe : ContDiffOn ℝ ∞ (potentialRe m c) U :=
  hm.contDiffOn_logConformalFactor.exp.smul (contDiffOn_fieldComponent hm hc 0)

theorem contDiffOn_potentialIm : ContDiffOn ℝ ∞ (potentialIm m c) U :=
  hm.contDiffOn_logConformalFactor.exp.smul (contDiffOn_fieldComponent hm hc 2)

theorem contDiffOn_firstFiberPotential : ContDiffOn ℝ ∞ (firstFiberPotential c) U := contDiffOn_fieldComponent hm hc 1

theorem contDiffOn_secondFiberPotential : ContDiffOn ℝ ∞ (secondFiberPotential c) U := contDiffOn_fieldComponent hm hc 3

theorem contDiffOn_spinorField : ContDiffOn ℝ ∞ (spinorField c) U := spinorComponent.contDiff.comp_contDiffOn hc

end

end InfinitesimalGaugeActionComponents
end MonopoleEquations
