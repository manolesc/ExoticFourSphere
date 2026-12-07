import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace LinearizationAdjoint
open PlanarFieldEquations

theorem orthogonalSum_ext {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {x y : OrthogonalSum W W'} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  apply WithLp.ofLp_injective; exact Prod.ext h1 h2

section
variable {A W W' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
@[simp] theorem orthogonalSumProd_apply_fst (f : A →L[ℝ] W) (g : A →L[ℝ] W') (a : A) : (orthogonalSumProd f g a).fst = f a := rfl
@[simp] theorem orthogonalSumProd_apply_snd (f : A →L[ℝ] W) (g : A →L[ℝ] W') (a : A) : (orthogonalSumProd f g a).snd = g a := rfl
@[simp] theorem orthogonalSumFst_apply (x : OrthogonalSum W W') : orthogonalSumFst W W' x = x.fst := rfl
@[simp] theorem orthogonalSumSnd_apply (x : OrthogonalSum W W') : orthogonalSumSnd W W' x = x.snd := rfl
end

def connectionProj (i : Fin 4) : FieldSpace →L[ℝ] GaugeAlgebra := piLpProj GaugeAlgebra i ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace
def spinorProj : FieldSpace →L[ℝ] MatterSpace := orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace
@[simp] theorem connectionProj_apply (i : Fin 4) (w : FieldSpace) : connectionProj i w = w.fst i := rfl
@[simp] theorem spinorProj_apply (w : FieldSpace) : spinorProj w = w.snd := rfl

def principalPartReal : FieldSpace →L[ℝ] EquationSpace := orthogonalSumProd (piLpCLM ![connectionProj 1, connectionProj 2, connectionProj 3]) spinorProj
def principalPartImag : FieldSpace →L[ℝ] EquationSpace := orthogonalSumProd (piLpCLM ![connectionProj 3, -connectionProj 0, -connectionProj 1]) (-(imaginaryUnitAction 1 ∘L spinorProj))

def zerothOrderPart (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (z : ℂ) (a : FieldSpace) : FieldSpace →L[ℝ] EquationSpace :=
  let E := Real.exp (m.logConformalFactor z)
  let Ei := Real.exp (-m.logConformalFactor z)
  let E2i := Real.exp (-(2 * m.logConformalFactor z))
  let dtE := derivAlongReal (fun x => Real.exp (m.logConformalFactor x)) z
  let dhE := derivAlongImag (fun x => Real.exp (m.logConformalFactor x)) z
  let bA := InfinitesimalGaugeAlgebra.bracket (E • a.fst 0)
  let bH := InfinitesimalGaugeAlgebra.bracket (E • a.fst 2)
  let b1 := InfinitesimalGaugeAlgebra.bracket (a.fst 1)
  let b3 := InfinitesimalGaugeAlgebra.bracket (a.fst 3)
  orthogonalSumProd (piLpCLM ![
    Ei • (bA ∘L connectionProj 1 + derivAlongReal (logFirstFiberWarp m) z • connectionProj 1 + bH ∘L connectionProj 3 + derivAlongImag (logSecondFiberWarp m) z • connectionProj 3 - b1 ∘L (E • connectionProj 0) -
      b3 ∘L (E • connectionProj 2)) + (-(2 : ℝ)) • (InfinitesimalGaugeAlgebra.couplingScale t ∘L bifundamentalDoubletFirstRep.polarizedMomentMap 0 a.snd ∘L spinorProj),
    E2i • (dtE • connectionProj 2 + bA ∘L (E • connectionProj 2) - (dhE • connectionProj 0 + bH ∘L (E • connectionProj 0))) + (b3 ∘L connectionProj 1 - b1 ∘L connectionProj 3) +
      (-(2 : ℝ)) • (InfinitesimalGaugeAlgebra.couplingScale t ∘L bifundamentalDoubletFirstRep.polarizedMomentMap 1 a.snd ∘L spinorProj),
    Ei • (bA ∘L connectionProj 3 + derivAlongReal (logSecondFiberWarp m) z • connectionProj 3 - bH ∘L connectionProj 1 - derivAlongImag (logFirstFiberWarp m) z • connectionProj 1 - b3 ∘L (E • connectionProj 0) +
      b1 ∘L (E • connectionProj 2)) + (-(2 : ℝ)) • (InfinitesimalGaugeAlgebra.couplingScale t ∘L bifundamentalDoubletFirstRep.polarizedMomentMap 2 a.snd ∘L spinorProj)])
  (Ei • (infinitesimalRepresentation (E • a.fst 0) ∘L spinorProj - imaginaryUnitAction 1 ∘L infinitesimalRepresentation (E • a.fst 2) ∘L spinorProj +
      (1 / 2 : ℝ) • (derivAlongReal (logConformalWarpProduct m) z • spinorProj - derivAlongImag (logConformalWarpProduct m) z • (imaginaryUnitAction 1 ∘L spinorProj)) -
      E • (imaginaryUnitAction 0 ∘L infinitesimalRepresentation (a.fst 1) ∘L spinorProj + imaginaryUnitAction 2 ∘L infinitesimalRepresentation (a.fst 3) ∘L spinorProj)) +
    ∑ i, bifundamentalDoubletFirstRep.symbol i ∘L infinitesimalRepresentation.flip a.snd ∘L connectionProj i)

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
theorem derivAlongReal_clm_comp {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B) {f : ℂ → A} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) : derivAlongReal (fun x => L (f x)) z = L (derivAlongReal f z) := by
  have h := (L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  simp only [Function.comp_def] at h; unfold derivAlongReal; rw [h]; rfl
theorem derivAlongImag_clm_comp {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B) {f : ℂ → A} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) : derivAlongImag (fun x => L (f x)) z = L (derivAlongImag f z) := by
  have h := (L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  simp only [Function.comp_def] at h; unfold derivAlongImag; rw [h]; rfl
theorem derivAlongReal_smul {s : ℂ → ℝ} {f : ℂ → A} {z : ℂ} (hs : DifferentiableAt ℝ s z) (hf : DifferentiableAt ℝ f z) :
    derivAlongReal (fun x => s x • f x) z = derivAlongReal s z • f z + s z • derivAlongReal f z := by
  show fderiv ℝ (s • f) z 1 = _
  rw [(hs.hasFDerivAt.smul hf.hasFDerivAt).fderiv]; simp [add_comm, derivAlongReal]
theorem derivAlongImag_smul {s : ℂ → ℝ} {f : ℂ → A} {z : ℂ} (hs : DifferentiableAt ℝ s z) (hf : DifferentiableAt ℝ f z) :
    derivAlongImag (fun x => s x • f x) z = derivAlongImag s z • f z + s z • derivAlongImag f z := by
  show fderiv ℝ (s • f) z Complex.I = _
  rw [(hs.hasFDerivAt.smul hf.hasFDerivAt).fderiv]; simp [add_comm, derivAlongImag]
end

theorem derivAlongReal_firstFiberPotential {v : ℂ → FieldSpace} {z : ℂ} (hv : DifferentiableAt ℝ v z) : derivAlongReal (firstFiberPotential v) z = (derivAlongReal v z).fst 1 :=
  derivAlongReal_clm_comp (connectionProj 1) hv
theorem derivAlongImag_firstFiberPotential {v : ℂ → FieldSpace} {z : ℂ} (hv : DifferentiableAt ℝ v z) : derivAlongImag (firstFiberPotential v) z = (derivAlongImag v z).fst 1 :=
  derivAlongImag_clm_comp (connectionProj 1) hv
theorem derivAlongReal_secondFiberPotential {v : ℂ → FieldSpace} {z : ℂ} (hv : DifferentiableAt ℝ v z) : derivAlongReal (secondFiberPotential v) z = (derivAlongReal v z).fst 3 :=
  derivAlongReal_clm_comp (connectionProj 3) hv
theorem derivAlongImag_secondFiberPotential {v : ℂ → FieldSpace} {z : ℂ} (hv : DifferentiableAt ℝ v z) : derivAlongImag (secondFiberPotential v) z = (derivAlongImag v z).fst 3 :=
  derivAlongImag_clm_comp (connectionProj 3) hv
theorem derivAlongReal_spinorField {v : ℂ → FieldSpace} {z : ℂ} (hv : DifferentiableAt ℝ v z) : derivAlongReal (spinorField v) z = (derivAlongReal v z).snd :=
  derivAlongReal_clm_comp spinorProj hv
theorem derivAlongImag_spinorField {v : ℂ → FieldSpace} {z : ℂ} (hv : DifferentiableAt ℝ v z) : derivAlongImag (spinorField v) z = (derivAlongImag v z).snd :=
  derivAlongImag_clm_comp spinorProj hv
theorem derivAlongImag_potentialRe {m : WarpedMetric} {v : ℂ → FieldSpace} {z : ℂ} (hs : DifferentiableAt ℝ m.logConformalFactor z) (hv : DifferentiableAt ℝ v z) :
    derivAlongImag (potentialRe m v) z = derivAlongImag (fun x => Real.exp (m.logConformalFactor x)) z • (v z).fst 0 + Real.exp (m.logConformalFactor z) • (derivAlongImag v z).fst 0 := by
  have := derivAlongImag_smul (s := fun x => Real.exp (m.logConformalFactor x)) (f := fun x => connectionProj 0 (v x)) (z := z) hs.exp
    ((connectionProj 0).differentiableAt.comp z hv)
  rw [derivAlongImag_clm_comp (connectionProj 0) hv] at this; exact this
theorem derivAlongReal_potentialIm {m : WarpedMetric} {v : ℂ → FieldSpace} {z : ℂ} (hs : DifferentiableAt ℝ m.logConformalFactor z) (hv : DifferentiableAt ℝ v z) :
    derivAlongReal (potentialIm m v) z = derivAlongReal (fun x => Real.exp (m.logConformalFactor x)) z • (v z).fst 2 + Real.exp (m.logConformalFactor z) • (derivAlongReal v z).fst 2 := by
  have := derivAlongReal_smul (s := fun x => Real.exp (m.logConformalFactor x)) (f := fun x => connectionProj 2 (v x)) (z := z) hs.exp
    ((connectionProj 2).differentiableAt.comp z hv)
  rw [derivAlongReal_clm_comp (connectionProj 2) hv] at this; exact this

theorem eq_exp_neg_smul_of_exp_smul_eq {W : Type} [AddCommGroup W] [Module ℝ W] (s : ℝ) {x y : W} (h : Real.exp s • x = y) :
    x = Real.exp (-s) • y := by
  rw [← h, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

theorem linearizedEquations_eq_zerothOrderPart_add_principalPart [Fact LinearizationCoordFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (t : GaugeFactor 2 2 → ℝ) {c v : ℂ → FieldSpace} {z : ℂ}
    (hz : z ∈ U) (hc : DifferentiableAt ℝ c z) (hv : DifferentiableAt ℝ v z) :
    linearizedEquations t m c v z = zerothOrderPart t m z (c z) (v z) + Real.exp (-m.logConformalFactor z) • (principalPartReal (derivAlongReal v z) + principalPartImag (derivAlongImag v z)) := by
  obtain ⟨-, h2, -, h4, h5, h6, h7, -⟩ := (Fact.out : LinearizationCoordFormulas) m U hm t c v z hz hc hv
  have hs : DifferentiableAt ℝ m.logConformalFactor z :=
    (hm.contDiffOn_logConformalFactor.differentiableOn (by simp)).differentiableAt (hm.isOpen.mem_nhds hz)
  have hf : (linearizedEquations t m c v z).fst = (deformationFirstOrderPart m c v z).fst.snd + (deformationMassPart t (spinorField c z) (v z)).fst.snd := by
    have := congrArg (fun x : DeformationTarget => x.fst.snd) h2; simpa using this
  have hsn : (linearizedEquations t m c v z).snd = (deformationFirstOrderPart m c v z).snd + (deformationMassPart t (spinorField c z) (v z)).snd := by
    have := congrArg (fun x : DeformationTarget => x.snd) h2; simpa using this
  have hE2 : Real.exp (-(2 * m.logConformalFactor z)) * Real.exp (m.logConformalFactor z) = Real.exp (-m.logConformalFactor z) := by
    rw [← Real.exp_add]; ring_nf
  have hE1 : Real.exp (-(2 * m.logConformalFactor z)) * (Real.exp (m.logConformalFactor z) * Real.exp (m.logConformalFactor z)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  have hE3 : Real.exp (-(2 * m.logConformalFactor z)) * Real.exp (2 * m.logConformalFactor z) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  apply orthogonalSum_ext
  · rw [hf]
    have r0 : (deformationFirstOrderPart m c v z).fst.snd 0 + (deformationMassPart t (spinorField c z) (v z)).fst.snd 0 =
        (zerothOrderPart t m z (c z) (v z) + Real.exp (-m.logConformalFactor z) • (principalPartReal (derivAlongReal v z) + principalPartImag (derivAlongImag v z))).fst 0 := by
      rw [eq_exp_neg_smul_of_exp_smul_eq _ h5]
      simp only [adjointCovDerivRe, adjointCovDerivIm, derivAlongReal_firstFiberPotential hv, derivAlongImag_secondFiberPotential hv, firstFiberPotential, secondFiberPotential, potentialRe, potentialIm, spinorField, deformationMassPart, QuaternionicRepresentation.scaledMomentMap]
      simp [zerothOrderPart, principalPartReal, principalPartImag]
      module
    have r1 : (deformationFirstOrderPart m c v z).fst.snd 1 + (deformationMassPart t (spinorField c z) (v z)).fst.snd 1 =
        (zerothOrderPart t m z (c z) (v z) + Real.exp (-m.logConformalFactor z) • (principalPartReal (derivAlongReal v z) + principalPartImag (derivAlongImag v z))).fst 1 := by
      rw [eq_exp_neg_smul_of_exp_smul_eq _ h4]
      simp only [adjointCovDerivRe, adjointCovDerivIm, derivAlongReal_potentialIm hs hv, derivAlongImag_potentialRe hs hv, firstFiberPotential, secondFiberPotential, potentialRe, potentialIm, spinorField, deformationMassPart, QuaternionicRepresentation.scaledMomentMap]
      simp [zerothOrderPart, principalPartReal, principalPartImag, smul_add, smul_sub, smul_smul, hE2, hE1, hE3]
      module
    have r2 : (deformationFirstOrderPart m c v z).fst.snd 2 + (deformationMassPart t (spinorField c z) (v z)).fst.snd 2 =
        (zerothOrderPart t m z (c z) (v z) + Real.exp (-m.logConformalFactor z) • (principalPartReal (derivAlongReal v z) + principalPartImag (derivAlongImag v z))).fst 2 := by
      rw [eq_exp_neg_smul_of_exp_smul_eq _ h6]
      simp only [adjointCovDerivRe, adjointCovDerivIm, derivAlongReal_secondFiberPotential hv, derivAlongImag_firstFiberPotential hv, firstFiberPotential, secondFiberPotential, potentialRe, potentialIm, spinorField, deformationMassPart, QuaternionicRepresentation.scaledMomentMap]
      simp [zerothOrderPart, principalPartReal, principalPartImag]
      module
    refine PiLp.ext fun i => ?_
    fin_cases i
    exacts [r0, r1, r2]
  · rw [hsn, eq_exp_neg_smul_of_exp_smul_eq _ h7]
    simp only [scaledChiralOperator, matterCovDerivRe, matterCovDerivIm, derivAlongReal_spinorField hv, derivAlongImag_spinorField hv, firstFiberPotential, secondFiberPotential, potentialRe, potentialIm, spinorField, deformationMassPart, map_add]
    simp [zerothOrderPart, principalPartReal, principalPartImag]
    module

end LinearizationAdjoint
end MonopoleEquations
