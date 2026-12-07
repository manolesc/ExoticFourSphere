import MonopoleEquations.BubblingCompactness.GaugeAlgebraBracket
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.InfinitesimalActionBracket
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem hasFDerivAt_groupAction (h : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) :
    HasFDerivAt P.groupAction (fderiv ℝ P.groupAction g) g :=
  ((h.contDiff_groupAction.differentiable (by simp)) g).hasFDerivAt

theorem fderiv_groupAction_apply_left_mul (h : P.IsQuaternionicUnitary) (g x : GaugeAmbientAlgebra r s) :
    fderiv ℝ P.groupAction g (g * x) = P.groupAction g * fderiv ℝ P.groupAction 1 x := by
  have hL : HasFDerivAt (fun k : GaugeAmbientAlgebra r s => g * k) (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s) g) 1 :=
    (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s) g).hasFDerivAt
  have h1 : HasFDerivAt (fun k => P.groupAction (g * k))
      ((fderiv ℝ P.groupAction g).comp (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s) g)) 1 := by
    have h2 : HasFDerivAt P.groupAction (fderiv ℝ P.groupAction g) (g * 1) := by
      rw [mul_one]; exact hasFDerivAt_groupAction h g
    exact h2.comp 1 hL
  have h2 : HasFDerivAt (fun k => P.groupAction g * P.groupAction k)
      ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V) (P.groupAction g)).comp (fderiv ℝ P.groupAction 1)) 1 :=
    (ContinuousLinearMap.mul ℝ (V →L[ℝ] V) (P.groupAction g)).hasFDerivAt.comp 1 (hasFDerivAt_groupAction h 1)
  have h3 : (fun k => P.groupAction (g * k)) = fun k => P.groupAction g * P.groupAction k :=
    funext fun k => h.groupAction_mul g k
  rw [h3] at h1
  have := DFunLike.congr_fun (h1.unique h2) x
  simpa using this

theorem fderiv_groupAction_apply_mul_right (h : P.IsQuaternionicUnitary) (g x : GaugeAmbientAlgebra r s) :
    fderiv ℝ P.groupAction g (x * g) = fderiv ℝ P.groupAction 1 x * P.groupAction g := by
  have hL : HasFDerivAt (fun k : GaugeAmbientAlgebra r s => k * g)
      ((ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)).flip g) 1 :=
    ((ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)).flip g).hasFDerivAt
  have h1 : HasFDerivAt (fun k => P.groupAction (k * g))
      ((fderiv ℝ P.groupAction g).comp ((ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)).flip g)) 1 := by
    have h2 : HasFDerivAt P.groupAction (fderiv ℝ P.groupAction g) (1 * g) := by
      rw [one_mul]; exact hasFDerivAt_groupAction h g
    exact h2.comp 1 hL
  have h2 : HasFDerivAt (fun k => P.groupAction k * P.groupAction g)
      (((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip (P.groupAction g)).comp (fderiv ℝ P.groupAction 1)) 1 :=
    ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip (P.groupAction g)).hasFDerivAt.comp 1
      (hasFDerivAt_groupAction h 1)
  have h3 : (fun k => P.groupAction (k * g)) = fun k => P.groupAction k * P.groupAction g :=
    funext fun k => h.groupAction_mul k g
  rw [h3] at h1
  have := DFunLike.congr_fun (h1.unique h2) x
  simpa using this

theorem fderiv_groupAction_one_commutator (h : P.IsQuaternionicUnitary) (x y : GaugeAmbientAlgebra r s) :
    fderiv ℝ P.groupAction 1 (x * y - y * x) =
      fderiv ℝ P.groupAction 1 x * fderiv ℝ P.groupAction 1 y - fderiv ℝ P.groupAction 1 y * fderiv ℝ P.groupAction 1 x := by
  have hdiff : Differentiable ℝ (fderiv ℝ P.groupAction) :=
    ((contDiff_infty_iff_fderiv.1 h.contDiff_groupAction).2).differentiable (by simp)
  have hA : HasFDerivAt (fderiv ℝ P.groupAction) (fderiv ℝ (fderiv ℝ P.groupAction) 1) 1 := (hdiff 1).hasFDerivAt
  have hact := hasFDerivAt_groupAction h 1
  generalize hB : fderiv ℝ (fderiv ℝ P.groupAction) 1 = B at hA
  have hl : HasFDerivAt (fun g : GaugeAmbientAlgebra r s => g * y)
      ((ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)).flip y) 1 :=
    ((ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)).flip y).hasFDerivAt
  have hr : HasFDerivAt (fun g : GaugeAmbientAlgebra r s => y * g) (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s) y) 1 :=
    (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s) y).hasFDerivAt
  have e1 := hA.clm_apply hl
  have e2 := hA.clm_apply hr
  have f1 : HasFDerivAt (fun g => P.groupAction g * fderiv ℝ P.groupAction 1 y)
      (((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip (fderiv ℝ P.groupAction 1 y)).comp
        (fderiv ℝ P.groupAction 1)) 1 :=
    ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip (fderiv ℝ P.groupAction 1 y)).hasFDerivAt.comp 1 hact
  have f2 : HasFDerivAt (fun g => fderiv ℝ P.groupAction 1 y * P.groupAction g)
      ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V) (fderiv ℝ P.groupAction 1 y)).comp (fderiv ℝ P.groupAction 1)) 1 :=
    (ContinuousLinearMap.mul ℝ (V →L[ℝ] V) (fderiv ℝ P.groupAction 1 y)).hasFDerivAt.comp 1 hact
  rw [show (fun g => fderiv ℝ P.groupAction g (g * y)) = fun g => P.groupAction g * fderiv ℝ P.groupAction 1 y from
    funext fun g => fderiv_groupAction_apply_left_mul h g y] at e1
  rw [show (fun g => fderiv ℝ P.groupAction g (y * g)) = fun g => fderiv ℝ P.groupAction 1 y * P.groupAction g from
    funext fun g => fderiv_groupAction_apply_mul_right h g y] at e2
  have d1 := DFunLike.congr_fun (e1.unique f1) x
  have d2 := DFunLike.congr_fun (e2.unique f2) x
  simp at d1 d2
  rw [map_sub, ← d1, ← d2]
  abel

variable (P) in
theorem infinitesimalAction_eq_fderiv (ξ : InfinitesimalGaugeAlgebra r s) : P.infinitesimalAction ξ = fderiv ℝ P.groupAction 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) := rfl

theorem infinitesimalAction_bracket (h : P.IsQuaternionicUnitary) (ξ η : InfinitesimalGaugeAlgebra r s) :
    P.infinitesimalAction (InfinitesimalGaugeAlgebra.bracket ξ η) = P.infinitesimalAction ξ * P.infinitesimalAction η - P.infinitesimalAction η * P.infinitesimalAction ξ := by
  simp only [infinitesimalAction_eq_fderiv, toGaugeAlgebra_bracket, fderiv_groupAction_one_commutator h]

theorem infinitesimalAction_commute_quaternionMul (h : P.IsQuaternionicUnitary) (ξ : InfinitesimalGaugeAlgebra r s) (a : ℍ) : P.infinitesimalAction ξ * P.quaternionMul a = P.quaternionMul a * P.infinitesimalAction ξ := by
  have hact := hasFDerivAt_groupAction h 1
  have f1 : HasFDerivAt (fun g => P.groupAction g * P.quaternionMul a)
      (((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip (P.quaternionMul a)).comp (fderiv ℝ P.groupAction 1)) 1 :=
    ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip (P.quaternionMul a)).hasFDerivAt.comp 1 hact
  have f2 : HasFDerivAt (fun g => P.quaternionMul a * P.groupAction g)
      ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V) (P.quaternionMul a)).comp (fderiv ℝ P.groupAction 1)) 1 :=
    (ContinuousLinearMap.mul ℝ (V →L[ℝ] V) (P.quaternionMul a)).hasFDerivAt.comp 1 hact
  rw [show (fun g => P.groupAction g * P.quaternionMul a) = fun g => P.quaternionMul a * P.groupAction g from
    funext fun g => h.groupAction_commute_quaternionMul g a] at f1
  have := DFunLike.congr_fun (f1.unique f2) (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)
  simpa [infinitesimalAction_eq_fderiv] using this

theorem inner_infinitesimalAction_left_eq_neg (h : P.IsQuaternionicUnitary) (ξ : InfinitesimalGaugeAlgebra r s) (v w : V) : ⟪P.infinitesimalAction ξ v, w⟫ = -⟪v, P.infinitesimalAction ξ w⟫ := by
  have hact := hasFDerivAt_groupAction h 1
  let l₁ : (V →L[ℝ] V) →L[ℝ] ℝ := (innerSL ℝ w) ∘L (ContinuousLinearMap.apply ℝ V v)
  let l₂ : (V →L[ℝ] V) →L[ℝ] ℝ := (innerSL ℝ v) ∘L (ContinuousLinearMap.apply ℝ V w)
  have hl₁ : ∀ T, l₁ T = ⟪T v, w⟫ := fun T => real_inner_comm _ _
  have hl₂ : ∀ T, l₂ T = ⟪v, T w⟫ := fun T => rfl
  have hs : HasFDerivAt (star : GaugeAmbientAlgebra r s → GaugeAmbientAlgebra r s) (QuaternionStarNorm.starContinuousLinearMap (r := r) (s := s)) 1 :=
    (QuaternionStarNorm.starContinuousLinearMap (r := r) (s := s)).hasFDerivAt
  have f1 : HasFDerivAt (fun g => l₁ (P.groupAction g)) (l₁.comp (fderiv ℝ P.groupAction 1)) 1 :=
    l₁.hasFDerivAt.comp 1 hact
  have hact' : HasFDerivAt P.groupAction (fderiv ℝ P.groupAction 1) (star (1 : GaugeAmbientAlgebra r s)) := by
    rw [star_one]; exact hact
  have f2 : HasFDerivAt (fun g => l₂ (P.groupAction (star g)))
      (l₂.comp ((fderiv ℝ P.groupAction 1).comp (QuaternionStarNorm.starContinuousLinearMap (r := r) (s := s)))) 1 :=
    l₂.hasFDerivAt.comp 1 (hact'.comp 1 hs)
  rw [show (fun g => l₁ (P.groupAction g)) = fun g => l₂ (P.groupAction (star g)) from funext fun g => by
    rw [hl₁, hl₂]; exact h.inner_groupAction_left g v w] at f1
  have := DFunLike.congr_fun (f1.unique f2) (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)
  simp only [ContinuousLinearMap.comp_apply, QuaternionStarNorm.starContinuousLinearMap_apply, star_toGaugeAlgebra, map_neg, hl₁,
    hl₂] at this
  simpa [infinitesimalAction_eq_fderiv] using this

theorem sum_smul_basisVector_apply (c : GaugeAlgebraBasisIndex r s → ℝ) (α : GaugeAlgebraBasisIndex r s) :
    (∑ β, c β • InfinitesimalGaugeAlgebra.basisVector β) α = c α := by
  simp [InfinitesimalGaugeAlgebra.basisVector, Pi.single_apply, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq',
    -Fintype.sum_sum_type]

theorem inner_basisVector (ξ : InfinitesimalGaugeAlgebra r s) (α : GaugeAlgebraBasisIndex r s) : ⟪ξ, InfinitesimalGaugeAlgebra.basisVector α⟫ = ξ α := by
  simp [InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.inner_single_right]

theorem eq_sum_smul_basisVector (ξ : InfinitesimalGaugeAlgebra r s) : ξ = ∑ α, ξ α • InfinitesimalGaugeAlgebra.basisVector α := by
  ext α; rw [sum_smul_basisVector_apply]

variable (P) in
theorem polarizedMomentMap_apply (a : Fin 3) (v w : V) (α : GaugeAlgebraBasisIndex r s) :
    P.polarizedMomentMap a v w α = ⟪P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v), w⟫ := by
  have : P.polarizedMomentMap a v w = ∑ β, ⟪P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector β) v), w⟫ • InfinitesimalGaugeAlgebra.basisVector β := by
    simp [QuaternionicRepresentation.polarizedMomentMap, -Fintype.sum_sum_type]; rfl
  rw [this, sum_smul_basisVector_apply]

variable (P) in
theorem inner_polarizedMomentMap (a : Fin 3) (v w : V) (ξ : InfinitesimalGaugeAlgebra r s) :
    ⟪P.polarizedMomentMap a v w, ξ⟫ = ⟪P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction ξ v), w⟫ := by
  conv_rhs => rw [eq_sum_smul_basisVector ξ]
  conv_lhs => rw [eq_sum_smul_basisVector ξ]
  simp only [inner_sum, inner_smul_right, map_sum, map_smul, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, sum_inner, inner_smul_left,
    inner_basisVector, polarizedMomentMap_apply]
  simp [mul_comm]

theorem bracket_polarizedMomentMap_eq_add (h : P.IsQuaternionicUnitary) (ξ : InfinitesimalGaugeAlgebra r s) (a : Fin 3) (v w : V) :
    InfinitesimalGaugeAlgebra.bracket ξ (P.polarizedMomentMap a v w) = P.polarizedMomentMap a (P.infinitesimalAction ξ v) w + P.polarizedMomentMap a v (P.infinitesimalAction ξ w) := by
  refine ext_inner_right ℝ fun ζ => ?_
  have h1 : ∀ u, P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction ξ u) = P.infinitesimalAction ξ (P.quaternionMul (imaginaryUnits a) u) := fun u =>
    (DFunLike.congr_fun (infinitesimalAction_commute_quaternionMul h ξ (imaginaryUnits a)) u).symm
  have h2 := DFunLike.congr_fun (infinitesimalAction_bracket h ζ ξ) v
  change P.infinitesimalAction (InfinitesimalGaugeAlgebra.bracket ζ ξ) v = P.infinitesimalAction ζ (P.infinitesimalAction ξ v) - P.infinitesimalAction ξ (P.infinitesimalAction ζ v) at h2
  have a1 : ⟪InfinitesimalGaugeAlgebra.bracket ξ (P.polarizedMomentMap a v w), ζ⟫ = ⟪P.polarizedMomentMap a v w, InfinitesimalGaugeAlgebra.bracket ζ ξ⟫ := by
    rw [inner_bracket_eq_neg_inner_bracket, bracket_skew ξ ζ, inner_neg_right, neg_neg]
  rw [a1, inner_add_left, inner_polarizedMomentMap, inner_polarizedMomentMap, inner_polarizedMomentMap, h2, map_sub, inner_sub_left, h1,
    inner_infinitesimalAction_left_eq_neg h ξ _ w]
  ring

end MonopoleEquations.InfinitesimalActionBracket

namespace MonopoleEquations
theorem representationBracketIdentities_holds : RepresentationBracketIdentities := fun r s V _ _ P h =>
  { infinitesimalAction_bracket := InfinitesimalActionBracket.infinitesimalAction_bracket h
    inner_infinitesimalAction_eq_neg := InfinitesimalActionBracket.inner_infinitesimalAction_left_eq_neg h
    infinitesimalAction_commute_quaternionMul := InfinitesimalActionBracket.infinitesimalAction_commute_quaternionMul h
    bracket_scaledMomentMap := fun τ ξ v w a => by
      have h1 : P.scaledMomentMap τ v w a = InfinitesimalGaugeAlgebra.couplingScale τ (P.polarizedMomentMap a v w) := rfl
      have h2 : P.scaledMomentMap τ (P.infinitesimalAction ξ v) w a = InfinitesimalGaugeAlgebra.couplingScale τ (P.polarizedMomentMap a (P.infinitesimalAction ξ v) w) := rfl
      have h3 : P.scaledMomentMap τ v (P.infinitesimalAction ξ w) a = InfinitesimalGaugeAlgebra.couplingScale τ (P.polarizedMomentMap a v (P.infinitesimalAction ξ w)) := rfl
      rw [h1, h2, h3, ← InfinitesimalActionBracket.couplingScale_bracket, InfinitesimalActionBracket.bracket_polarizedMomentMap_eq_add h, map_add]
    inner_bracket_eq_neg_inner_bracket := InfinitesimalActionBracket.inner_bracket_eq_neg_inner_bracket
    bracket_anticomm := InfinitesimalActionBracket.bracket_skew
    bracket_bracket := InfinitesimalActionBracket.bracket_bracket }

instance instFactRepresentationBracketIdentities : Fact RepresentationBracketIdentities := ⟨representationBracketIdentities_holds⟩
end MonopoleEquations
