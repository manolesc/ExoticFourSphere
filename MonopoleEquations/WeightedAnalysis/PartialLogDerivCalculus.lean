import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace NormalizedDeformationOperator
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem deformationTarget_ext {w w' : DeformationTarget} (h1 : w.fst.fst = w'.fst.fst) (h2 : ∀ k, w.fst.snd k = w'.fst.snd k)
    (h3 : w.snd = w'.snd) : w = w' := by
  have e1 : w = WithLp.toLp 2 (WithLp.toLp 2 (w.fst.fst, w.fst.snd), w.snd) := rfl
  have e2 : w' = WithLp.toLp 2 (WithLp.toLp 2 (w'.fst.fst, w'.fst.snd), w'.snd) := rfl
  have h2' : w.fst.snd = w'.fst.snd := PiLp.ext h2
  rw [e1, e2, h1, h2', h3]

theorem fderiv_coordDirection_eq_mul_partialLogDeriv {f : ℂ → ℝ} {z : ℂ} (h : f z ≠ 0) (j : Fin 2) :
    fderiv ℝ f z (coordDirection j) = f z * partialLogDeriv f z j := by
  unfold partialLogDeriv; field_simp

theorem fderiv_one_eq_mul_partialLogDeriv_zero {f : ℂ → ℝ} {z : ℂ} (h : f z ≠ 0) : fderiv ℝ f z 1 = f z * partialLogDeriv f z 0 := by
  have := fderiv_coordDirection_eq_mul_partialLogDeriv h 0; simpa [coordDirection] using this

theorem fderiv_I_eq_mul_partialLogDeriv_one {f : ℂ → ℝ} {z : ℂ} (h : f z ≠ 0) : fderiv ℝ f z Complex.I = f z * partialLogDeriv f z 1 := by
  have := fderiv_coordDirection_eq_mul_partialLogDeriv h 1; simpa [coordDirection] using this

theorem partialLogDeriv_mul {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (f0 : f z ≠ 0) (g0 : g z ≠ 0) (j : Fin 2) :
    partialLogDeriv (fun x => f x * g x) z j = partialLogDeriv f z j + partialLogDeriv g z j := by
  unfold partialLogDeriv; rw [fderiv_fun_mul hf hg]; simp; field_simp; ring

theorem partialLogDeriv_div {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (f0 : f z ≠ 0) (g0 : g z ≠ 0) (j : Fin 2) :
    partialLogDeriv (fun x => f x / g x) z j = partialLogDeriv f z j - partialLogDeriv g z j := by
  have hi : HasFDerivAt (fun x => (g x)⁻¹) ((-(g z ^ 2)⁻¹) • fderiv ℝ g z) z :=
    (hasDerivAt_inv g0).comp_hasFDerivAt z hg.hasFDerivAt
  have e : (fun x => f x / g x) = fun x => f x * (g x)⁻¹ := by funext x; rw [div_eq_mul_inv]
  rw [e, partialLogDeriv_mul hf hi.differentiableAt f0 (inv_ne_zero g0)]
  unfold partialLogDeriv; rw [hi.fderiv]; simp; field_simp; ring

theorem partialLogDeriv_sqrt {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z) (g0 : 0 < g z) (j : Fin 2) :
    partialLogDeriv (fun x => √(g x)) z j = partialLogDeriv g z j / 2 := by
  unfold partialLogDeriv; rw [fderiv_sqrt hg g0.ne']; simp
  have : √(g z) ≠ 0 := (Real.sqrt_pos.2 g0).ne'
  field_simp
  rw [Real.sq_sqrt g0.le]; ring

theorem partialLogDeriv_exp {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z) (j : Fin 2) :
    partialLogDeriv (fun x => Real.exp (g x)) z j = fderiv ℝ g z (coordDirection j) := by
  unfold partialLogDeriv; rw [fderiv_exp hg]; simp

theorem fderiv_log_eq_partialLogDeriv {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z) (g0 : g z ≠ 0) (j : Fin 2) :
    fderiv ℝ (fun x => Real.log (g x)) z (coordDirection j) = partialLogDeriv g z j := by
  unfold partialLogDeriv; rw [fderiv.log hg g0]; simp; field_simp

theorem fderiv_smul_clm_comp {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → ℝ} {L : FieldSpace →L[ℝ] A}
    {u : ℂ → FieldSpace} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hu : DifferentiableAt ℝ u z) (d : ℂ) :
    fderiv ℝ (fun x => f x • L (u x)) z d = fderiv ℝ f z d • L (u z) + f z • L (fderiv ℝ u z d) := by
  have h : HasFDerivAt (fun x => f x • L (u x))
      (f z • (L.comp (fderiv ℝ u z)) + (fderiv ℝ f z).smulRight (L (u z))) z :=
    hf.hasFDerivAt.smul (L.hasFDerivAt.comp z hu.hasFDerivAt)
  rw [h.fderiv]; simp; abel

theorem differentiableAt_of_isWeightFamily {m : ℝ → ℂ → ℝ} (h : IsWeightFamily m) (s : ℝ) {z : ℂ} (hz : z ∈ originComplement) :
    DifferentiableAt ℝ (m s) z := by
  have h1 : ContDiffOn ℝ ∞ (fun x => m s x) originComplement :=
    h.contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx => ⟨Set.mem_univ _, hx⟩)
  exact (h1.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)

theorem differentiableAt_of_isWeight {m : ℂ → ℝ} (h : IsWeight m) {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ m z :=
  (h.contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)

theorem lengthScale_pos (z : ℂ) : 0 < lengthScale z := Real.exp_pos _

theorem doubledLengthScale_pos (z : ℂ) : 0 < doubledLengthScale z := Real.exp_pos _

theorem sqrt_coshWeight_pos (z : ℂ) : 0 < √(coshWeight z) := Real.sqrt_pos.2 (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))

theorem differentiableAt_of_isSmoothPositiveOn {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℝ m.logConformalFactor z ∧ DifferentiableAt ℝ m.firstFiberWarp z ∧ DifferentiableAt ℝ m.secondFiberWarp z := by
  have hn := hm.isOpen.mem_nhds hz
  exact ⟨(hm.contDiffOn_logConformalFactor.contDiffAt hn).differentiableAt (by simp), (hm.contDiffOn_firstFiberWarp.contDiffAt hn).differentiableAt (by simp),
    (hm.contDiffOn_secondFiberWarp.contDiffAt hn).differentiableAt (by simp)⟩

theorem derivAlongReal_smul_clm_comp {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → ℝ} {L : FieldSpace →L[ℝ] A}
    {u : ℂ → FieldSpace} {z : ℂ} (hf : DifferentiableAt ℝ f z) (h0 : f z ≠ 0) (hu : DifferentiableAt ℝ u z) :
    derivAlongReal (fun x => f x • L (u x)) z = (f z * partialLogDeriv f z 0) • L (u z) + f z • L (derivAlongReal u z) := by
  unfold derivAlongReal; rw [fderiv_smul_clm_comp hf hu, fderiv_one_eq_mul_partialLogDeriv_zero h0]

theorem derivAlongImag_smul_clm_comp {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → ℝ} {L : FieldSpace →L[ℝ] A}
    {u : ℂ → FieldSpace} {z : ℂ} (hf : DifferentiableAt ℝ f z) (h0 : f z ≠ 0) (hu : DifferentiableAt ℝ u z) :
    derivAlongImag (fun x => f x • L (u x)) z = (f z * partialLogDeriv f z 1) • L (u z) + f z • L (derivAlongImag u z) := by
  unfold derivAlongImag; rw [fderiv_smul_clm_comp hf hu, fderiv_I_eq_mul_partialLogDeriv_one h0]

end NormalizedDeformationOperator
end MonopoleEquations
