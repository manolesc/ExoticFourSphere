import MonopoleEquations.SectionSpacesAndFibreAlgebras.CoordDerivJetNormBound
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorEstimate

variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

def firstOrderOperator (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W') (f : RealFourSpace → W) (x : RealFourSpace) : W' :=
  ∑ i, γ i (e.directionalDeriv i f x) + b x (f x)

def commutatorFirstOrderCoeff (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (m : Fin 4) (x : RealFourSpace) : (RealFourSpace →L[ℝ] W) →L[ℝ] W' :=
  ∑ i, γ i ∘L ContinuousLinearMap.apply ℝ W (fderiv ℝ (e.basisVector i) x (coordVector m))

def commutatorZerothOrderCoeff (b : RealFourSpace → W →L[ℝ] W') (m : Fin 4) (x : RealFourSpace) : W →L[ℝ] W' := fderiv ℝ b x (coordVector m)

theorem infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp

variable {e : Frame} {U : Set RealFourSpace}

theorem contDiffOn_basisVector (he : ContDiffOn ℝ ∞ e U) (i : Fin 4) : ContDiffOn ℝ ∞ (e.basisVector i) U :=
  he.clm_apply contDiffOn_const

theorem contDiffOn_commutatorFirstOrderCoeff (hU : IsOpen U) (he : ContDiffOn ℝ ∞ e U) (γ : Fin 4 → W →L[ℝ] W') (m : Fin 4) :
    ContDiffOn ℝ ∞ (commutatorFirstOrderCoeff e γ m) U := by
  unfold commutatorFirstOrderCoeff
  refine ContDiffOn.sum fun i _ => ?_
  have h1 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (e.basisVector i) x (coordVector m)) U :=
    ((contDiffOn_basisVector he i).fderiv_of_isOpen hU infty_add_one_le).clm_apply contDiffOn_const
  exact contDiffOn_const.clm_comp ((ContinuousLinearMap.apply ℝ W).contDiff.comp_contDiffOn h1)

theorem contDiffOn_commutatorZerothOrderCoeff (hU : IsOpen U) {b : RealFourSpace → W →L[ℝ] W'} (hb : ContDiffOn ℝ ∞ b U) (m : Fin 4) :
    ContDiffOn ℝ ∞ (commutatorZerothOrderCoeff b m) U :=
  (hb.fderiv_of_isOpen hU infty_add_one_le).clm_apply contDiffOn_const

theorem contDiffOn_firstOrderOperator (hU : IsOpen U) (he : ContDiffOn ℝ ∞ e U) (γ : Fin 4 → W →L[ℝ] W')
    {b : RealFourSpace → W →L[ℝ] W'} (hb : ContDiffOn ℝ ∞ b U) {f : RealFourSpace → W} (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (firstOrderOperator e γ b f) U := by
  unfold firstOrderOperator Frame.directionalDeriv
  refine ContDiffOn.add (ContDiffOn.sum fun i _ => ?_) (hb.clm_apply hf.contDiffOn)
  exact (γ i).contDiff.comp_contDiffOn
    ((hf.fderiv_right infty_add_one_le).contDiffOn.clm_apply (contDiffOn_basisVector he i))

theorem hasFDerivAt_firstOrderOperator (hU : IsOpen U) (he : ContDiffOn ℝ ∞ e U) (γ : Fin 4 → W →L[ℝ] W')
    {b : RealFourSpace → W →L[ℝ] W'} (hb : ContDiffOn ℝ ∞ b U) {f : RealFourSpace → W} (hf : ContDiff ℝ ∞ f)
    {x : RealFourSpace} (hx : x ∈ U) :
    HasFDerivAt (firstOrderOperator e γ b f) (∑ i, (γ i).comp ((fderiv ℝ f x).comp (fderiv ℝ (e.basisVector i) x) +
      (fderiv ℝ (fderiv ℝ f) x).flip (e.basisVector i x)) +
      ((b x).comp (fderiv ℝ f x) + (fderiv ℝ b x).flip (f x))) x := by
  have hff : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right infty_add_one_le).differentiable infty_ne_zero x).hasFDerivAt
  have hv : ∀ i, HasFDerivAt (e.basisVector i) (fderiv ℝ (e.basisVector i) x) x := fun i =>
    (((contDiffOn_basisVector he i).contDiffAt (hU.mem_nhds hx)).differentiableAt infty_ne_zero).hasFDerivAt
  have hbx : HasFDerivAt b (fderiv ℝ b x) x :=
    ((hb.contDiffAt (hU.mem_nhds hx)).differentiableAt infty_ne_zero).hasFDerivAt
  have hfx : HasFDerivAt f (fderiv ℝ f x) x := (hf.differentiable infty_ne_zero x).hasFDerivAt
  have := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (γ i).hasFDerivAt.comp x (hff.clm_apply (hv i))).add
    (hbx.clm_apply hfx)
  exact this

theorem firstOrderOperator_coordDeriv_eq_sub (hU : IsOpen U) (he : ContDiffOn ℝ ∞ e U) (γ : Fin 4 → W →L[ℝ] W')
    {b : RealFourSpace → W →L[ℝ] W'} (hb : ContDiffOn ℝ ∞ b U) {f : RealFourSpace → W} (hf : ContDiff ℝ ∞ f) (m : Fin 4)
    {x : RealFourSpace} (hx : x ∈ U) :
    firstOrderOperator e γ b (coordDeriv m f) x = coordDeriv m (firstOrderOperator e γ b f) x - firstOrderOp (commutatorFirstOrderCoeff e γ m) (commutatorZerothOrderCoeff b m) f x := by
  have hd := (hasFDerivAt_firstOrderOperator hU he γ hb hf hx).fderiv
  have hff : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right infty_add_one_le).differentiable infty_ne_zero x).hasFDerivAt
  have hdm : fderiv ℝ (coordDeriv m f) x = (fderiv ℝ (fderiv ℝ f) x).flip (coordVector m) := by
    have := hff.clm_apply (hasFDerivAt_const (coordVector m) x)
    rw [show coordDeriv m f = fun y => fderiv ℝ f y (coordVector m) from rfl, this.fderiv]; simp
  have hsym := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)
  show ∑ i, γ i (fderiv ℝ (coordDeriv m f) x (e.basisVector i x)) + b x (coordDeriv m f x) =
    fderiv ℝ (firstOrderOperator e γ b f) x (coordVector m) - (commutatorFirstOrderCoeff e γ m x (fderiv ℝ f x) + commutatorZerothOrderCoeff b m x (f x))
  rw [hdm, hd]
  simp only [commutatorFirstOrderCoeff, commutatorZerothOrderCoeff, coordDeriv, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply, map_add,
    Finset.sum_add_distrib]
  have hs : ∀ i, fderiv ℝ (fderiv ℝ f) x (e.basisVector i x) (coordVector m) =
      fderiv ℝ (fderiv ℝ f) x (coordVector m) (e.basisVector i x) := fun i => hsym _ _
  simp only [hs]
  abel

end FirstOrderOperatorEstimate
end MonopoleEquations
