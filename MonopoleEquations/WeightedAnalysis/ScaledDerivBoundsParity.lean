import MonopoleEquations.WeightedAnalysis.NegationSymmetryAdjoint
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace DeformationBlockOperators
open WeightedPuncturedPlane

section
variable {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A'']

theorem lengthScale_neg (z : ℂ) : lengthScale (-z) = lengthScale z := by simp [lengthScale, diskCutoff, norm_neg]
theorem slowWeight_neg (z : ℂ) : slowWeight (-z) = slowWeight z := by simp [slowWeight, diskCutoff, norm_neg]
theorem isWeight_slowWeight [Fact ScaleFunctionsProperties] : IsWeight slowWeight := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.1
theorem isScaledDerivBounded_fderiv_lengthScale [Fact ScaleFunctionsProperties] : IsScaledDerivBounded 0 (fun z => fderiv ℝ lengthScale z) := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.1

theorem isScaledDerivBounded_congr [Fact ScaledDerivBoundedCalculus] {p : ℝ} {f g : ℂ → A} (hf : IsScaledDerivBounded p f) (h : ∀ z ∈ originComplement, f z = g z) :
    IsScaledDerivBounded p g := ((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).2.2.1 p f g hf h
theorem isScaledDerivBounded_mono [Fact ScaledDerivBoundedCalculus] {p q : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) (h : p ≤ q) : IsScaledDerivBounded q f :=
  ((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).2.1 p q f h hf
theorem isScaledDerivBounded_map_clm [Fact ScaledDerivBoundedCalculus] (L : A →L[ℝ] A') {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) :
    IsScaledDerivBounded p fun z => L (f z) := ((Fact.out : ScaledDerivBoundedCalculus) A A' ℝ).2.2.2.2.1 L p f hf
theorem isScaledDerivBounded_const [Fact ScaledDerivBoundedCalculus] (c : A) : IsScaledDerivBounded 0 fun _ : ℂ => c := ((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).1 c
theorem isScaledDerivBounded_apply_of_family [Fact ScaledDerivBoundedCalculus] {p : ℝ} {β : ℝ → ℂ → A} (h : IsScaledDerivBoundedFamily p β) (t : ℝ) : IsScaledDerivBounded p (β t) :=
  (((Fact.out : ScaledDerivBoundedCalculus) A A ℝ).2.2.2.2.2.2.2.2.2.2.2.1 p β h).1 t

theorem differentiableAt_of_contDiffOn_puncturedPlane {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)

theorem ae_ne_zero : ∀ᵐ z : ℂ, z ≠ 0 := by
  have : ({0}ᶜ : Set ℂ) ∈ ae (volume : Measure ℂ) := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [this] with z hz
  exact hz
end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem isScaledDerivBounded_adjointZerothOrderTerm [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] (γs : Fin 2 → W' →L[ℝ] W)
    (Bs : ℂ → W' →L[ℝ] W) (hBs : IsScaledDerivBounded 0 Bs) : IsScaledDerivBounded 0 (adjointZerothOrderTerm γs Bs) := by
  have hc : ∀ i, IsScaledDerivBounded 0 (fun z => fderiv ℝ lengthScale z (coordDirection i) - lengthScale z * fderiv ℝ slowWeight z (coordDirection i) / slowWeight z) :=
    fun i => by
      have t1 := isScaledDerivBounded_map_clm (ContinuousLinearMap.apply ℝ ℝ (coordDirection i)) isScaledDerivBounded_fderiv_lengthScale
      have t2 := (Fact.out : WeightClassProperties).2.2.2.2.2.1 slowWeight isWeight_slowWeight i
      exact isScaledDerivBounded_congr (t1.add (t2.smul (-1))) fun z _ => by
        simp only [Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]; ring
  have ht : ∀ i, IsScaledDerivBounded 0 (fun z => (fderiv ℝ lengthScale z (coordDirection i) - lengthScale z * fderiv ℝ slowWeight z (coordDirection i) / slowWeight z) • γs i) :=
    fun i => isScaledDerivBounded_congr (isScaledDerivBounded_map_clm (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (γs i)) (hc i))
      fun z _ => by simp
  exact isScaledDerivBounded_congr ((hBs.add (ht 0)).add (ht 1)) fun z _ => by
    simp [adjointZerothOrderTerm, Fin.sum_univ_two, add_assoc]

theorem fderiv_neg_apply_of_even {f : ℂ → ℝ} (hf : ∀ z, f (-z) = f z) (z v : ℂ) :
    fderiv ℝ f (-z) v = -fderiv ℝ f z v := by
  have h1 : f ∘ (ContinuousLinearEquiv.neg ℝ : ℂ ≃L[ℝ] ℂ) = f := funext fun x => hf x
  have h2 := (ContinuousLinearEquiv.neg ℝ : ℂ ≃L[ℝ] ℂ).comp_right_fderiv (f := f) (x := z)
  rw [h1] at h2
  rw [h2]; simp

theorem fderiv_lengthScale_sub_div_slowWeight_neg (z : ℂ) (i : Fin 2) :
    fderiv ℝ lengthScale (-z) (coordDirection i) - lengthScale (-z) * fderiv ℝ slowWeight (-z) (coordDirection i) / slowWeight (-z) =
      -(fderiv ℝ lengthScale z (coordDirection i) - lengthScale z * fderiv ℝ slowWeight z (coordDirection i) / slowWeight z) := by
  rw [fderiv_neg_apply_of_even lengthScale_neg, fderiv_neg_apply_of_even slowWeight_neg, lengthScale_neg, slowWeight_neg]; ring

theorem adjointZerothOrderTerm_comp_eq_comp_neg {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} (γs : Fin 2 → W' →L[ℝ] W) (Bs : ℂ → W' →L[ℝ] W)
    (hγ : ∀ i, γs i ∘L σ' = -σ ∘L γs i) (hB : ∀ z ∈ originComplement, Bs z ∘L σ' = σ ∘L Bs (-z)) :
    ∀ z ∈ originComplement, adjointZerothOrderTerm γs Bs z ∘L σ' = σ ∘L adjointZerothOrderTerm γs Bs (-z) := fun z hz => by
  ext v
  have h1 := congrArg (fun L : W' →L[ℝ] W => L v) (hB z hz)
  have h2 := fun i => congrArg (fun L : W' →L[ℝ] W => L v) (hγ i)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply] at h1 h2
  simp only [adjointZerothOrderTerm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, Fin.sum_univ_two, h1, h2, fderiv_lengthScale_sub_div_slowWeight_neg, map_add, map_smul, map_neg, smul_neg,
    neg_smul, neg_neg]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, map_neg, map_smul]
end

section
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem innerProductScale_ext_inner_left (σ : InnerProductScale S) {a b : S} (h : ∀ w, σ.innerForm 0 w a = σ.innerForm 0 w b) : a = b := by
  have h2 := h (a - b)
  rw [← sub_eq_zero, ← map_sub] at h2
  exact sub_eq_zero.1 (σ.eq_zero_of_inner_self_eq_zero _ h2)

theorem innerProductScale_ext_inner_right (σ : InnerProductScale S) {a b : S} (h : ∀ w, σ.innerForm 0 a w = σ.innerForm 0 b w) : a = b :=
  innerProductScale_ext_inner_left σ fun w => by rw [σ.inner_symm, h, σ.inner_symm]
end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem firstOrderOperator_congr_of_eventuallyEq (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W') {f g : ℂ → W} {z : ℂ}
    (h : f =ᶠ[𝓝 z] g) : firstOrderOperator γ B f z = firstOrderOperator γ B g z := by
  simp only [firstOrderOperator, h.fderiv_eq, h.eq_of_nhds]

theorem eqOn_of_representsMultiplication {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} {K : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ'} {B : ℂ → W →L[ℝ] W'}
    (hK : WeightedPuncturedPlane.RepresentsMultiplication K B) {U : Set ℂ} (hUO : U ⊆ originComplement) {u v : rapidEquivariantSubmodule σ} (h : Set.EqOn u.1 v.1 U) :
    Set.EqOn (K u).1 (K v).1 U := fun z hz => by
  rw [hK u z (hUO hz), hK v z (hUO hz), h hz]

theorem eqOn_of_representsFirstOrderOperator {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} {P : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ'} {γ : Fin 2 → W →L[ℝ] W'}
    {B : ℂ → W →L[ℝ] W'} (hP : WeightedPuncturedPlane.RepresentsFirstOrderOperator P γ B) {U : Set ℂ} (hU : IsOpen U) (hUO : U ⊆ originComplement) {u v : rapidEquivariantSubmodule σ}
    (h : Set.EqOn u.1 v.1 U) : Set.EqOn (P u).1 (P v).1 U := fun z hz => by
  rw [hP u z (hUO hz), hP v z (hUO hz), firstOrderOperator_congr_of_eventuallyEq γ B (Filter.eventually_of_mem (hU.mem_nhds hz) h)]
end

end DeformationBlockOperators
end MonopoleEquations
