import MonopoleEquations.LinearizationLimits.TendstoSmoothLocally
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

namespace ShiftedInverseConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)

def deformationZerothOrderTerm (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : DeformationDomainFiber r s V →L[ℝ] DeformationTargetFiber r s V := ∑ i, P.deformationSymbol i ∘L P.domainFiberConnection e A x i

def adjointDeformationZerothOrderTerm (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : DeformationTargetFiber r s V →L[ℝ] DeformationDomainFiber r s V := -∑ i, P.adjointDeformationSymbol i ∘L P.targetFiberConnection e A x i

def coupledSymbol (i : Fin 4) : OrthogonalSum (DeformationDomainFiber r s V) (DeformationTargetFiber r s V) →L[ℝ] OrthogonalSum (DeformationTargetFiber r s V) (DeformationDomainFiber r s V) :=
  orthogonalSumProd (P.deformationSymbol i ∘L orthogonalSumFst _ _) ((-P.adjointDeformationSymbol i) ∘L orthogonalSumSnd _ _)

def coupledZerothOrderTerm (m : ℝ) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    OrthogonalSum (DeformationDomainFiber r s V) (DeformationTargetFiber r s V) →L[ℝ] OrthogonalSum (DeformationTargetFiber r s V) (DeformationDomainFiber r s V) :=
  orthogonalSumProd (deformationZerothOrderTerm P e A x ∘L orthogonalSumFst _ _ - orthogonalSumSnd _ _) (adjointDeformationZerothOrderTerm P e A x ∘L orthogonalSumSnd _ _ + m • orthogonalSumFst _ _)

theorem orthogonalSumMk_fst {W W' : Type} (u : W) (v : W') : (orthogonalSumMk u v).fst = u := rfl
theorem orthogonalSumMk_snd {W W' : Type} (u : W) (v : W') : (orthogonalSumMk u v).snd = v := rfl

theorem orthogonalSum_ext {W W' : Type} {x y : OrthogonalSum W W'} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  apply WithLp.ofLp_injective; exact Prod.ext h1 h2

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']
theorem orthogonalSumProd_apply {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A →L[ℝ] W) (g : A →L[ℝ] W')
    (a : A) : orthogonalSumProd f g a = orthogonalSumMk (f a) (g a) := rfl
theorem fst_sum {ι : Type} (t : Finset ι) (f : ι → OrthogonalSum W W') :
    (∑ i ∈ t, f i).fst = ∑ i ∈ t, (f i).fst := map_sum (orthogonalSumFst W W') f t
theorem snd_sum {ι : Type} (t : Finset ι) (f : ι → OrthogonalSum W W') :
    (∑ i ∈ t, f i).snd = ∑ i ∈ t, (f i).snd := map_sum (orthogonalSumSnd W W') f t
theorem fst_add (x y : OrthogonalSum W W') : (x + y).fst = x.fst + y.fst := rfl
theorem snd_add (x y : OrthogonalSum W W') : (x + y).snd = x.snd + y.snd := rfl

theorem orthogonalSumMk_eq_orthogonalSumProd_add (u : W) (v : W') :
    orthogonalSumMk u v = orthogonalSumProd (ContinuousLinearMap.id ℝ W) (0 : W →L[ℝ] W') u + orthogonalSumProd (0 : W' →L[ℝ] W) (ContinuousLinearMap.id ℝ W') v :=
  orthogonalSum_ext (by simp [fst_add, orthogonalSumProd_apply, orthogonalSumMk_fst]) (by simp [snd_add, orthogonalSumProd_apply, orthogonalSumMk_snd])

theorem directionalDeriv_orthogonalSumMk (e : Frame) (i : Fin 4) {p : RealFourSpace → W} {q : RealFourSpace → W'} {x : RealFourSpace} (hp : DifferentiableAt ℝ p x)
    (hq : DifferentiableAt ℝ q x) :
    e.directionalDeriv i (fun y => orthogonalSumMk (p y) (q y)) x = orthogonalSumMk (e.directionalDeriv i p x) (e.directionalDeriv i q x) := by
  have h : (fun y => orthogonalSumMk (p y) (q y)) = fun y =>
      orthogonalSumProd (ContinuousLinearMap.id ℝ W) (0 : W →L[ℝ] W') (p y) + orthogonalSumProd (0 : W' →L[ℝ] W) (ContinuousLinearMap.id ℝ W') (q y) :=
    funext fun y => orthogonalSumMk_eq_orthogonalSumProd_add _ _
  simp only [Frame.directionalDeriv, h]
  have H := ((orthogonalSumProd (ContinuousLinearMap.id ℝ W) (0 : W →L[ℝ] W')).hasFDerivAt.comp x hp.hasFDerivAt).add
    ((orthogonalSumProd (0 : W' →L[ℝ] W) (ContinuousLinearMap.id ℝ W')).hasFDerivAt.comp x hq.hasFDerivAt)
  have H' : HasFDerivAt (fun y => orthogonalSumProd (ContinuousLinearMap.id ℝ W) (0 : W →L[ℝ] W') (p y) +
    orthogonalSumProd (0 : W' →L[ℝ] W) (ContinuousLinearMap.id ℝ W') (q y)) _ x := H
  rw [H'.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply]
  exact (orthogonalSumMk_eq_orthogonalSumProd_add _ _).symm

end

theorem anticommutator_symm_of_finrank_eq {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    (hdim : Module.finrank ℝ W = Module.finrank ℝ W') (γ : Fin 4 → W →L[ℝ] W') (γs : Fin 4 → W' →L[ℝ] W)
    (cl : ∀ i j v, γs i (γ j v) + γs j (γ i v) = if i = j then (2 : ℝ) • v else 0) :
    ∀ i j w, γ i (γs j w) + γ j (γs i w) = if i = j then (2 : ℝ) • w else 0 := by
  have hid : ∀ i v, γs i (γ i v) = v := fun i v => by
    have := cl i i v; simp only [if_true] at this
    have h2 : (2 : ℝ) • γs i (γ i v) = (2 : ℝ) • v := by rw [two_smul]; exact this
    exact smul_right_injective W (two_ne_zero) h2
  have hsurj : ∀ i, Function.Surjective (γ i) := fun i =>
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := (γ i : W →ₗ[ℝ] W'))).1
      (fun v w h => by have := congrArg (γs i) h; simpa [hid] using this)
  have hid' : ∀ i w, γ i (γs i w) = w := fun i w => by
    obtain ⟨v, rfl⟩ := hsurj i w; rw [hid]
  intro i j w
  split_ifs with h
  · subst h; rw [hid', two_smul]
  · obtain ⟨a, rfl⟩ := hsurj i w
    have hc := cl j i a; rw [if_neg (Ne.symm h)] at hc
    have : γs j (γ i a) = -γs i (γ j a) := eq_neg_of_add_eq_zero_left hc
    rw [this, hid, map_neg, hid', neg_add_cancel]

end ShiftedInverseConvergence
end MonopoleEquations
