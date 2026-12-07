import MonopoleEquations.WeightedAnalysis.NegationSymmetryAdjointPairs
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace NegationSymmetryEllipticity
open WeightedPuncturedPlane

section
variable {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']
theorem isScaledDerivBounded_congr [Fact ScaledDerivBoundedCalculus] {p : ℝ} {f g : ℂ → A} (hf : IsScaledDerivBounded p f) (h : ∀ z ∈ originComplement, f z = g z) :
    IsScaledDerivBounded p g :=
  ((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).2.2.1 p f g hf h
theorem isScaledDerivBounded_clm_comp [Fact ScaledDerivBoundedCalculus] (L : A →L[ℝ] A') {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) :
    IsScaledDerivBounded p (fun z => L (f z)) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A' ℝ).2.2.2.2.1 L p f hf
theorem isScaledDerivBounded_of_family [Fact ScaledDerivBoundedCalculus] {p : ℝ} {β : ℝ → ℂ → A} (h : IsScaledDerivBoundedFamily p β) (t : ℝ) : IsScaledDerivBounded p (β t) :=
  (((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).2.2.2.2.2.2.2.2.2.2.2.1 p β h).1 t
end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']
def adjointCLM : (W →L[ℝ] W') →L[ℝ] (W' →L[ℝ] W) :=
  LinearMap.mkContinuous
    { toFun := fun T => ContinuousLinearMap.adjoint (𝕜 := ℝ) T
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp } 1 (fun T => by simp)
theorem isScaledDerivBounded_adjoint [Fact ScaledDerivBoundedCalculus] {p : ℝ} {B : ℂ → W →L[ℝ] W'} (hB : IsScaledDerivBounded p B) :
    IsScaledDerivBounded p (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (B z)) :=
  isScaledDerivBounded_clm_comp adjointCLM hB
end

def adjointScalarCoefficient (z : ℂ) (i : Fin 2) : ℝ := fderiv ℝ lengthScale z (coordDirection i) - lengthScale z * fderiv ℝ slowWeight z (coordDirection i) / slowWeight z

theorem adjointZerothOrderTerm_eq {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (γs : Fin 2 → W' →L[ℝ] W) (Bs : ℂ → W' →L[ℝ] W) (z : ℂ) :
    adjointZerothOrderTerm γs Bs z = Bs z + ∑ i, adjointScalarCoefficient z i • γs i := rfl

theorem differentiableAt_of_contDiffOn_puncturedPlane {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f originComplement) {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)

theorem fderiv_neg_of_even {f : ℂ → ℝ} (he : ∀ z, f (-z) = f z) {z : ℂ} (hd : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ f (-z) v = -fderiv ℝ f z v := by
  have h1 : HasFDerivAt f (fderiv ℝ f z) (-(-z)) := by rw [neg_neg]; exact hd.hasFDerivAt
  have h2 := h1.comp (-z) (hasFDerivAt_id (-z)).neg
  have h3 : (f ∘ Neg.neg) = f := funext fun x => he x
  rw [h3] at h2
  rw [h2.fderiv]
  simp

theorem neg_mem_puncturedPlane {z : ℂ} (hz : z ∈ originComplement) : -z ∈ originComplement := by simpa [originComplement] using hz

theorem adjointScalarCoefficient_neg [Fact ScaleFunctionsProperties] {z : ℂ} (hz : z ∈ originComplement) (i : Fin 2) : adjointScalarCoefficient (-z) i = -adjointScalarCoefficient z i := by
  have hW := (Fact.out : ScaleFunctionsProperties)
  have hell : ∀ z, lengthScale (-z) = lengthScale z := fun z => (hW.2.2.1 z).2.2.2.2.1
  have hrho : ∀ z, slowWeight (-z) = slowWeight z := fun z => (hW.2.2.1 z).2.2.2.2.2.1
  have dl : DifferentiableAt ℝ lengthScale z := differentiableAt_of_contDiffOn_puncturedPlane hW.2.2.2.2.2.1.contDiffOn hz
  have dr : DifferentiableAt ℝ slowWeight z := differentiableAt_of_contDiffOn_puncturedPlane hW.2.2.2.2.2.2.1.contDiffOn hz
  simp only [adjointScalarCoefficient, fderiv_neg_of_even hell dl, fderiv_neg_of_even hrho dr, hell, hrho]
  ring

theorem adjointZerothOrderTerm_comp_eq_comp_neg [Fact ScaleFunctionsProperties] {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'}
    (γs : Fin 2 → W' →L[ℝ] W) (Bs : ℂ → W' →L[ℝ] W) (hγ : ∀ i, γs i ∘L σ' = -σ ∘L γs i)
    (hB : ∀ z ∈ originComplement, Bs z ∘L σ' = σ ∘L Bs (-z)) {z : ℂ} (hz : z ∈ originComplement) :
    adjointZerothOrderTerm γs Bs z ∘L σ' = σ ∘L adjointZerothOrderTerm γs Bs (-z) := by
  ext v
  have hγv : ∀ i, γs i (σ' v) = -σ (γs i v) := fun i => by simpa using congrArg (· v) (hγ i)
  have hBv : Bs z (σ' v) = σ (Bs (-z) v) := by simpa using congrArg (· v) (hB z hz)
  simp [adjointZerothOrderTerm_eq, Fin.sum_univ_two, hγv, hBv, adjointScalarCoefficient_neg hz]
  abel

theorem adjoint_comp_eq_comp_adjoint_neg {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    {σ : A →L[ℝ] A} {σ' : B →L[ℝ] B} (hσ : IsAdjointPair σ σ) (hσ' : IsAdjointPair σ' σ') (F : ℂ → A →L[ℝ] B)
    (h : ∀ z ∈ originComplement, F z ∘L σ = σ' ∘L F (-z)) {z : ℂ} (hz : z ∈ originComplement) :
    ContinuousLinearMap.adjoint (𝕜 := ℝ) (F z) ∘L σ' = σ ∘L ContinuousLinearMap.adjoint (𝕜 := ℝ) (F (-z)) := by
  ext v
  refine ext_inner_right ℝ fun w => ?_
  have h2 := congrArg (fun L : A →L[ℝ] B => L w) (h (-z) (neg_mem_puncturedPlane hz))
  simp only [ContinuousLinearMap.comp_apply, neg_neg] at h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hσ, ContinuousLinearMap.adjoint_inner_left, h2, hσ']

theorem isScaledDerivBounded_adjointZerothOrderTerm [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] {W W' : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (γs : Fin 2 → W' →L[ℝ] W)
    (Bs : ℂ → W' →L[ℝ] W) (hBs : IsScaledDerivBounded 0 Bs) : IsScaledDerivBounded 0 (adjointZerothOrderTerm γs Bs) := by
  have hW := (Fact.out : ScaleFunctionsProperties)
  have hc : ∀ i, IsScaledDerivBounded 0 (fun z => adjointScalarCoefficient z i) := fun i => by
    have t1 := isScaledDerivBounded_clm_comp (ContinuousLinearMap.apply ℝ ℝ (coordDirection i)) hW.2.2.2.2.2.2.2.1
    have t2 := (Fact.out : WeightClassProperties).2.2.2.2.2.1 slowWeight hW.2.2.2.2.2.2.1 i
    exact isScaledDerivBounded_congr (t1.add (t2.smul (-1))) fun z _ => by
      simp only [adjointScalarCoefficient, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]; ring
  have ht : ∀ i, IsScaledDerivBounded 0 (fun z => adjointScalarCoefficient z i • γs i) := fun i =>
    isScaledDerivBounded_congr (isScaledDerivBounded_clm_comp (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (γs i)) (hc i))
      fun z _ => by simp
  exact isScaledDerivBounded_congr ((hBs.add (ht 0)).add (ht 1)) fun z _ => by
    simp [adjointZerothOrderTerm_eq, Fin.sum_univ_two, add_assoc]

end NegationSymmetryEllipticity
end MonopoleEquations
