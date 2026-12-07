import MonopoleEquations.RadialAndCylinderGauges.HalfCylinderDerivatives
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace HalfCylinderDbarDecay
open PlanarFieldEquations

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def HalfCylinderDbarHypotheses (J : E →L[ℝ] E) (a β s₀ s₁ : ℝ) (g : ℂ → E) : Prop :=
  ContDiffOn ℝ ∞ g {w : ℂ | w.re < s₁} ∧ (∀ w : ℂ, w.re < s₁ → g (w + 2 * Real.pi * Complex.I) = g w) ∧
  (∃ C, ExpBoundedOnLeftHalfPlane (-a) s₀ C g) ∧ ∃ C, ExpBoundedOnLeftHalfPlane β s₀ C (dbar J g)

lemma isOpen_setOf_re_lt (s₁ : ℝ) : IsOpen {w : ℂ | w.re < s₁} := isOpen_lt Complex.continuous_re continuous_const

lemma contDiffOn_dbar (J : E →L[ℝ] E) {g : ℂ → E} {s₁ : ℝ} (hg : ContDiffOn ℝ ∞ g {w : ℂ | w.re < s₁}) :
    ContDiffOn ℝ ∞ (dbar J g) {w : ℂ | w.re < s₁} :=
  (contDiffOn_derivAlongReal hg (isOpen_setOf_re_lt s₁)).sub (J.contDiff.comp_contDiffOn (contDiffOn_derivAlongImag hg (isOpen_setOf_re_lt s₁)))

lemma fderiv_dbar_apply (J : E →L[ℝ] E) {g : ℂ → E} {s₁ : ℝ} (hg : ContDiffOn ℝ ∞ g {w : ℂ | w.re < s₁})
    (v : ℂ) {z : ℂ} (hz : z.re < s₁) :
    fderiv ℝ (dbar J g) z v = dbar J (fun y => fderiv ℝ g y v) z := by
  have hU := isOpen_setOf_re_lt s₁
  have h1 : DifferentiableAt ℝ (derivAlongReal g) z :=
    (contDiffAt_of_contDiffOn_isOpen (contDiffOn_derivAlongReal hg hU) hU hz).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (derivAlongImag g) z :=
    (contDiffAt_of_contDiffOn_isOpen (contDiffOn_derivAlongImag hg hU) hU hz).differentiableAt (by simp)
  have hD : HasFDerivAt (dbar J g) (fderiv ℝ (derivAlongReal g) z - J.comp (fderiv ℝ (derivAlongImag g) z)) z :=
    h1.hasFDerivAt.sub (J.hasFDerivAt.comp z h2.hasFDerivAt)
  rw [hD.fderiv]
  show fderiv ℝ (fun y => fderiv ℝ g y 1) z v - J (fderiv ℝ (fun y => fderiv ℝ g y Complex.I) z v) =
    fderiv ℝ (fun y => fderiv ℝ g y v) z 1 - J (fderiv ℝ (fun y => fderiv ℝ g y v) z Complex.I)
  rw [fderiv_fderiv_apply_comm hg hU hz 1 v, fderiv_fderiv_apply_comm hg hU hz Complex.I v]

lemma halfCylinderDbarHypotheses_derivAlongReal_derivAlongImag [Fact LeftHalfPlaneExpBoundCalculus] (J : E →L[ℝ] E) {a β s₀ s₁ : ℝ} (hs : s₀ < s₁) {g : ℂ → E}
    (hg : HalfCylinderDbarHypotheses J a β s₀ s₁ g) : HalfCylinderDbarHypotheses J a β s₀ s₁ (derivAlongReal g) ∧ HalfCylinderDbarHypotheses J a β s₀ s₁ (derivAlongImag g) := by
  obtain ⟨hsm, hper, ⟨C, hC⟩, ⟨C', hC'⟩⟩ := hg
  have hU := isOpen_setOf_re_lt s₁
  have hcalc := (Fact.out : LeftHalfPlaneExpBoundCalculus) E E E s₀ s₁ hs
  obtain ⟨D, hD1, hD2⟩ := (hcalc.1 (-a) (-a) g C hsm hC).2.1
  obtain ⟨D', hD1', hD2'⟩ := (hcalc.1 β β (dbar J g) C' (contDiffOn_dbar J hsm) hC').2.1
  have hper' : ∀ v : ℂ, ∀ w : ℂ, w.re < s₁ →
      fderiv ℝ g (w + 2 * Real.pi * Complex.I) v = fderiv ℝ g w v := fun v w hw =>
    fderiv_apply_add_of_periodic hU _ (fun y hy => hper y hy) hw v
  have hcomm : ∀ v : ℂ, Set.EqOn (fun z => fderiv ℝ (dbar J g) z v) (dbar J (fun y => fderiv ℝ g y v))
      {w : ℂ | w.re < s₁} := fun v z hz => fderiv_dbar_apply J hsm v hz
  refine ⟨⟨contDiffOn_derivAlongReal hsm hU, hper' 1, ⟨D, hD1⟩, ⟨D', ?_⟩⟩, ⟨contDiffOn_derivAlongImag hsm hU, hper' Complex.I, ⟨D, hD2⟩, ⟨D', ?_⟩⟩⟩
  · exact (hcalc.1 β β (derivAlongReal (dbar J g)) D' (contDiffOn_derivAlongReal (contDiffOn_dbar J hsm) hU) hD1').2.2.2.2.2.1 _ (hcomm 1)
  · exact (hcalc.1 β β (derivAlongImag (dbar J g)) D' (contDiffOn_derivAlongImag (contDiffOn_dbar J hsm) hU) hD2').2.2.2.2.2.1 _
      (hcomm Complex.I)

end
end HalfCylinderDbarDecay
end MonopoleEquations
