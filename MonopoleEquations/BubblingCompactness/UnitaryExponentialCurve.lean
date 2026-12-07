import MonopoleEquations.BubblingCompactness.PerturbedSolutionStatements
import MonopoleEquations.BubblingCompactness.WeightBilinearProductRule
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbationScaleBounds

variable {r s : ℕ}

theorem star_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : star (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = -InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · show star (imaginaryQuaternion fun k => ξ (Sum.inl (a, k))) = -(imaginaryQuaternion fun k => ξ (Sum.inl (a, k)))
    ext <;> simp [imaginaryQuaternion]
  · show star (⟨0, ξ (Sum.inr b)⟩ : ℂ) = -(⟨0, ξ (Sum.inr b)⟩ : ℂ)
    apply Complex.ext <;> simp

def expCurve (ξ : InfinitesimalGaugeAlgebra r s) (u : ℝ) : GaugeAmbientAlgebra r s := NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)

theorem expCurve_mem_unitary (ξ : InfinitesimalGaugeAlgebra r s) (u : ℝ) : expCurve ξ u ∈ unitary (GaugeAmbientAlgebra r s) := by
  let _ : NormedAlgebra ℚ (GaugeAmbientAlgebra r s) := NormedAlgebra.restrictScalars ℚ ℝ (GaugeAmbientAlgebra r s)
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, ← map_smul, star_toGaugeAlgebra]

theorem expCurve_zero (ξ : InfinitesimalGaugeAlgebra r s) : expCurve ξ 0 = 1 := by simp [expCurve]

theorem hasDerivAt_expCurve_zero (ξ : InfinitesimalGaugeAlgebra r s) : HasDerivAt (expCurve ξ) (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) 0
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h

theorem hasDerivAt_groupAction_expCurve {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
    (hP : P.IsQuaternionicUnitary) (ξ : InfinitesimalGaugeAlgebra r s) (v : V) :
    HasDerivAt (fun u => P.groupAction (expCurve ξ u) v) (P.infinitesimalAction ξ v) 0 := by
  have hd : Differentiable ℝ P.groupAction := hP.contDiff_groupAction.differentiable (by simp)
  have h0 : HasDerivAt (fun u => P.groupAction (expCurve ξ u)) (fderiv ℝ P.groupAction (expCurve ξ 0) (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) 0 :=
    (hd (expCurve ξ 0)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_expCurve_zero ξ)
  have h1 := h0.clm_apply (hasDerivAt_const (0 : ℝ) v)
  rw [expCurve_zero] at h1
  simpa [QuaternionicRepresentation.infinitesimalAction] using h1

theorem fderiv_infinitesimalAction_of_equivariant {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (N : RealFourSpace × V → W) (R : GaugeAmbientAlgebra r s → W → W)
    (x : RealFourSpace) (v : V) (hN : DifferentiableAt ℝ N (x, v))
    (heq : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), N (x, P.groupAction g v) = R g (N (x, v))) (ξ : InfinitesimalGaugeAlgebra r s) (w' : W)
    (hR : HasDerivAt (fun u => R (expCurve ξ u) (N (x, v))) w' 0) :
    fderiv ℝ N (x, v) (0, P.infinitesimalAction ξ v) = w' := by
  have h2 : HasDerivAt (fun u => (x, P.groupAction (expCurve ξ u) v)) ((0 : RealFourSpace), P.infinitesimalAction ξ v) 0 :=
    (hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_groupAction_expCurve P hP ξ v)
  have h3 : HasDerivAt (fun u => N (x, P.groupAction (expCurve ξ u) v)) (fderiv ℝ N (x, v) (0, P.infinitesimalAction ξ v)) 0 :=
    hN.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp [expCurve_zero, hP.groupAction_one])
  have hf : (fun u => N (x, P.groupAction (expCurve ξ u) v)) = fun u => R (expCurve ξ u) (N (x, v)) :=
    funext fun u => heq _ (expCurve_mem_unitary ξ u)
  rw [hf] at h3
  exact h3.unique hR

theorem star_expCurve (ξ : InfinitesimalGaugeAlgebra r s) (u : ℝ) : star (expCurve ξ u) = expCurve ξ (-u) := by
  let _ : NormedAlgebra ℚ (GaugeAmbientAlgebra r s) := NormedAlgebra.restrictScalars ℚ ℝ (GaugeAmbientAlgebra r s)
  rw [expCurve, expCurve, NormedSpace.star_exp, ← map_smul, star_toGaugeAlgebra, map_smul, neg_smul]

theorem bracket_eq_ofGaugeAlgebra_commutator (ξ w : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.bracket ξ w = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * InfinitesimalGaugeAlgebra.toGaugeAlgebra w - InfinitesimalGaugeAlgebra.toGaugeAlgebra w * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) := rfl

theorem hasDerivAt_adjointAction_expCurve (ξ w : InfinitesimalGaugeAlgebra r s) :
    HasDerivAt (fun u => InfinitesimalGaugeAlgebra.adjointAction (expCurve ξ u) w) (InfinitesimalGaugeAlgebra.bracket ξ w) 0 := by
  have hg := hasDerivAt_expCurve_zero ξ
  have hg' : HasDerivAt (fun u => expCurve ξ (-u)) (-InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) 0 := by
    have h0 : HasDerivAt (expCurve ξ) (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) (-(0 : ℝ)) := by rw [neg_zero]; exact hasDerivAt_expCurve_zero ξ
    have := h0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using this
  have hm := (hg.mul (hasDerivAt_const (0 : ℝ) (InfinitesimalGaugeAlgebra.toGaugeAlgebra w))).mul hg'
  have hA := InfinitesimalGaugeAlgebra.ofGaugeAlgebra.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hm
  have hfun : (fun u => InfinitesimalGaugeAlgebra.adjointAction (expCurve ξ u) w) = (InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘ fun u => expCurve ξ u * InfinitesimalGaugeAlgebra.toGaugeAlgebra w * expCurve ξ (-u)) := by
    funext u
    simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight, star_expCurve]
  rw [hfun]
  refine hA.congr_deriv ?_
  rw [bracket_eq_ofGaugeAlgebra_commutator]
  simp [expCurve_zero, sub_eq_add_neg]

end PerturbationScaleBounds
end MonopoleEquations
