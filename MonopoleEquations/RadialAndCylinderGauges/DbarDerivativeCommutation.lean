import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped ContDiff Topology
open Metric
noncomputable section
namespace MonopoleEquations
namespace DbarDerivativeCommutation
open PlanarFieldEquations

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma isOpen_puncturedDisc (r : ℝ) : IsOpen (puncturedDisc r) := isOpen_ball.sdiff isClosed_singleton

lemma differentiableAt_fderiv_of_contDiffOn {U : Set ℂ} (hU : IsOpen U) {g : ℂ → E} (hg : ContDiffOn ℝ ∞ g U) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℝ (fderiv ℝ g) z :=
  ((hg.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)

lemma fderiv_fderiv_apply_comm {U : Set ℂ} (hU : IsOpen U) {g : ℂ → E} (hg : ContDiffOn ℝ ∞ g U) {z : ℂ} (hz : z ∈ U)
    (v w : ℂ) : fderiv ℝ (fun y => fderiv ℝ g y w) z v = fderiv ℝ (fun y => fderiv ℝ g y v) z w := by
  have hd := differentiableAt_fderiv_of_contDiffOn hU hg hz
  rw [fderiv_clm_apply hd (differentiableAt_const w), fderiv_clm_apply hd (differentiableAt_const v)]
  simp
  exact ((hg.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by simp; norm_cast)) v w

lemma differentiableAt_fderiv_apply_of_contDiffOn {U : Set ℂ} (hU : IsOpen U) {g : ℂ → E} (hg : ContDiffOn ℝ ∞ g U) {z : ℂ} (hz : z ∈ U)
    (v : ℂ) : DifferentiableAt ℝ (fun y => fderiv ℝ g y v) z :=
  (differentiableAt_fderiv_of_contDiffOn hU hg hz).clm_apply (differentiableAt_const v)

lemma dbar_fderiv_apply_eq_fderiv_dbar {U : Set ℂ} (hU : IsOpen U) (J : E →L[ℝ] E) {g : ℂ → E} (hg : ContDiffOn ℝ ∞ g U)
    {z : ℂ} (hz : z ∈ U) (v : ℂ) :
    dbar J (fun y => fderiv ℝ g y v) z = fderiv ℝ (dbar J g) z v := by
  have d1 : DifferentiableAt ℝ (derivAlongReal g) z := differentiableAt_fderiv_apply_of_contDiffOn hU hg hz 1
  have d2 : DifferentiableAt ℝ (derivAlongImag g) z := differentiableAt_fderiv_apply_of_contDiffOn hU hg hz Complex.I
  have hd : HasFDerivAt (fun y => derivAlongReal g y - J (derivAlongImag g y))
      (fderiv ℝ (derivAlongReal g) z - J.comp (fderiv ℝ (derivAlongImag g) z)) z :=
    d1.hasFDerivAt.sub (J.hasFDerivAt.comp z d2.hasFDerivAt)
  show derivAlongReal (fun y => fderiv ℝ g y v) z - J (derivAlongImag (fun y => fderiv ℝ g y v) z) =
    fderiv ℝ (fun y => derivAlongReal g y - J (derivAlongImag g y)) z v
  rw [hd.fderiv]
  show fderiv ℝ (fun y => fderiv ℝ g y v) z 1 - J (fderiv ℝ (fun y => fderiv ℝ g y v) z Complex.I) =
    fderiv ℝ (fun y => fderiv ℝ g y 1) z v - J (fderiv ℝ (fun y => fderiv ℝ g y Complex.I) z v)
  rw [fderiv_fderiv_apply_comm hU hg hz 1 v, fderiv_fderiv_apply_comm hU hg hz Complex.I v]

lemma contDiffOn_puncturedDisc_of_sub_const {β ρ : ℝ} {f : ℂ → E} {c : E} (h : ScaledDerivBigONearOrigin β ρ fun z => f z - c) :
    ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ)) := by
  have := h.1.add (contDiffOn_const (c := c))
  simpa using this

lemma fderiv_sub_const_apply (f : ℂ → E) (c : E) (v : ℂ) :
    (fun z => fderiv ℝ (fun y => f y - c) z v) = fun z => fderiv ℝ f z v := by
  funext z; rw [fderiv_sub_const]

end DbarDerivativeCommutation
end MonopoleEquations
