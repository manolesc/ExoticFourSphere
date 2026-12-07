import MonopoleEquations.BubblingCompactness.DeformationConnectionSplitting
import MonopoleEquations.BubblingCompactness.EnergyAtomLimitExistence
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalConfigurationLimit

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem fderiv_clm_apply_of_leftInverse (L : W →L[ℝ] W') (L' : W' →L[ℝ] W) (hL : ∀ v, L' (L v) = v) (f : RealFourSpace → W)
    (x : RealFourSpace) : fderiv ℝ (fun y => L (f y)) x = L.comp (fderiv ℝ f x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  · have h2 : ¬ DifferentiableAt ℝ (fun y => L (f y)) x := by
      intro h
      apply hf
      have := L'.differentiableAt.comp x h
      simpa [Function.comp_def, hL] using this
    rw [fderiv_zero_of_not_differentiableAt h2, fderiv_zero_of_not_differentiableAt hf]
    simp

theorem iteratedCovariantDerivAlong_clm_apply (L : W →L[ℝ] W') (L' : W' →L[ℝ] W) (hL : ∀ v, L' (L v) = v) (e : Frame)
    (Γ : Connection W) (Γ' : Connection W') (hΓ : ∀ x i v, Γ' x i (L v) = L (Γ x i v)) (f : RealFourSpace → W) :
    ∀ I : List (Fin 4), iteratedCovariantDerivAlong e Γ' I (fun y => L (f y)) = fun y => L (iteratedCovariantDerivAlong e Γ I f y)
  | [] => rfl
  | i :: I => by
    funext x
    simp only [iteratedCovariantDerivAlong]
    rw [iteratedCovariantDerivAlong_clm_apply L L' hL e Γ Γ' hΓ f I]
    simp only [covariantDerivAlong, Frame.directionalDeriv, fderiv_clm_apply_of_leftInverse L L' hL, hΓ, ContinuousLinearMap.comp_apply, map_add]

theorem iteratedCovariantDerivNormSq_clm_apply_of_norm_eq (L : W →L[ℝ] W') (L' : W' →L[ℝ] W) (hL : ∀ v, L' (L v) = v)
    (hn : ∀ v, ‖L v‖ = ‖v‖) (e : Frame) (Γ : Connection W) (Γ' : Connection W')
    (hΓ : ∀ x i v, Γ' x i (L v) = L (Γ x i v)) (f : RealFourSpace → W) (k : ℕ) (x : RealFourSpace) :
    iteratedCovariantDerivNormSq e Γ' k (fun y => L (f y)) x = iteratedCovariantDerivNormSq e Γ k f x := by
  simp only [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong_clm_apply L L' hL e Γ Γ' hΓ f, hn]

theorem sq_norm_iteratedCovariantDerivAlong_le (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (I : List (Fin 4)) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong e Γ I u x‖ ^ 2 ≤ iteratedCovariantDerivNormSq e Γ I.length u x := by
  unfold iteratedCovariantDerivNormSq
  have h := Finset.single_le_sum (f := fun J : Fin I.length → Fin 4 => ‖iteratedCovariantDerivAlong e Γ (List.ofFn J) u x‖ ^ 2)
    (fun J _ => by positivity) (Finset.mem_univ I.get)
  simpa [List.ofFn_get] using h

end

end LocalConfigurationLimit
end MonopoleEquations

namespace MonopoleEquations
namespace LocalConfigurationLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section
theorem adjointAction_eq (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.adjointAction g ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) := rfl
theorem toGaugeAlgebra_fst_apply (ξ : InfinitesimalGaugeAlgebra r s) (a : Fin r) : (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 a = imaginaryQuaternion fun k => ξ (.inl (a, k)) := rfl
theorem toGaugeAlgebra_snd_apply (ξ : InfinitesimalGaugeAlgebra r s) (b : Fin s) : (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 b = ⟨0, ξ (.inr b)⟩ := rfl
theorem ofGaugeAlgebra_apply_inl (g : GaugeAmbientAlgebra r s) (a : Fin r) (k : Fin 3) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra g (.inl (a, k)) = imCoords (g.1 a) k := rfl
theorem ofGaugeAlgebra_apply_inr (g : GaugeAmbientAlgebra r s) (b : Fin s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra g (.inr b) = (g.2 b).im := rfl
theorem ofGaugeAlgebra_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ξ := by
  ext (⟨a, k⟩ | b)
  · fin_cases k <;> simp [ofGaugeAlgebra_apply_inl, toGaugeAlgebra_fst_apply, imCoords, imaginaryQuaternion]
  · simp [ofGaugeAlgebra_apply_inr, toGaugeAlgebra_snd_apply]
theorem toGaugeAlgebra_injective : Function.Injective (InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s → GaugeAmbientAlgebra r s) := fun x y h => by
  rw [← ofGaugeAlgebra_toGaugeAlgebra x, h, ofGaugeAlgebra_toGaugeAlgebra]
theorem star_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : star (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = -InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [toGaugeAlgebra_fst_apply, imaginaryQuaternion]
  · apply Complex.ext <;> simp [toGaugeAlgebra_snd_apply]
theorem toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star (g : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra g) = (1 / 2 : ℝ) • (g - star g) := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [toGaugeAlgebra_fst_apply, ofGaugeAlgebra_apply_inl, imCoords, imaginaryQuaternion] <;> ring
  · apply Complex.ext <;> simp [toGaugeAlgebra_snd_apply, ofGaugeAlgebra_apply_inr] <;> ring
theorem toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg {g : GaugeAmbientAlgebra r s} (hg : star g = -g) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra g) = g := by
  rw [toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star, hg, sub_neg_eq_add, ← two_smul ℝ g, smul_smul]; norm_num
theorem toGaugeAlgebra_adjointAction (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.adjointAction g ξ) = g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g := by
  rw [adjointAction_eq, toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg]
  simp [star_mul, star_toGaugeAlgebra, mul_assoc]
theorem adjointAction_one : InfinitesimalGaugeAlgebra.adjointAction (1 : GaugeAmbientAlgebra r s) = 1 := by
  refine ContinuousLinearMap.ext fun ξ => toGaugeAlgebra_injective ?_
  simp [toGaugeAlgebra_adjointAction]
theorem adjointAction_mul_apply (g h : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.adjointAction (g * h) ξ = InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction h ξ) := by
  refine toGaugeAlgebra_injective ?_
  rw [toGaugeAlgebra_adjointAction, toGaugeAlgebra_adjointAction, toGaugeAlgebra_adjointAction, star_mul]; noncomm_ring
theorem conjImMatrix_one (k l : Fin 3) : conjImMatrix 1 k l = if k = l then 1 else 0 := by
  fin_cases k <;> fin_cases l <;> simp [conjImMatrix, imCoords, imaginaryUnits]
end

section
variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']
theorem selfDualTensorMap_apply (p : ℍ) (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap p κ w a = ∑ b, conjImMatrix p a b • κ (w b) := by
  simp [selfDualTensorMap, piLpCLM_apply, piLpProj_apply]
theorem selfDualTensorMap_one_apply (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) : selfDualTensorMap 1 κ w a = κ (w a) := by
  simp [selfDualTensorMap_apply, conjImMatrix_one, ite_smul]
theorem selfDualTensorMap_one_comp (p : ℍ) (κ : W' →L[ℝ] W'') (κ' : W →L[ℝ] W') (w : SelfDualTensor W) :
    selfDualTensorMap 1 κ (selfDualTensorMap p κ' w) = selfDualTensorMap p (κ ∘L κ') w := by
  refine PiLp.ext fun a => ?_
  simp only [selfDualTensorMap_one_apply, selfDualTensorMap_apply p, map_sum, map_smul, ContinuousLinearMap.comp_apply]
theorem selfDualTensorMap_comp_one (p : ℍ) (κ : W' →L[ℝ] W'') (κ' : W →L[ℝ] W') (w : SelfDualTensor W) :
    selfDualTensorMap p κ (selfDualTensorMap 1 κ' w) = selfDualTensorMap p (κ ∘L κ') w := by
  refine PiLp.ext fun a => ?_
  simp only [selfDualTensorMap_one_apply, selfDualTensorMap_apply p, ContinuousLinearMap.comp_apply]
end

def deformationDomainTransition (P : QuaternionicRepresentation r s V) (k : SpinGaugeMonoid r s) : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V :=
  orthogonalSumProd (P.positiveAction k ∘L orthogonalSumFst _ _) (orthogonalSumProd (InfinitesimalGaugeAlgebra.adjointAction k.2.2 ∘L orthogonalSumFst _ _) (selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) ∘L orthogonalSumSnd _ _) ∘L
    orthogonalSumSnd _ _)

theorem positiveFieldCocycle_eq {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
    (B : LiftedPrincipalBundle P 𝒜) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) : B.positiveFieldCocycle a b x = deformationDomainTransition P (B.liftedTransition a b x) := rfl

theorem deformationDomainTransition_apply (P : QuaternionicRepresentation r s V) (k : SpinGaugeMonoid r s) (u : DeformationDomainFiber r s V) : deformationDomainTransition P k u =
    orthogonalSumMk (P.positiveAction k u.fst) (orthogonalSumMk (InfinitesimalGaugeAlgebra.adjointAction k.2.2 u.snd.fst) (selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) u.snd.snd)) := rfl

theorem orthogonalSum_ext {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {z z' : OrthogonalSum W W'} (h1 : z.fst = z'.fst) (h2 : z.snd = z'.snd) : z = z' := by
  rcases z with ⟨z⟩; rcases z' with ⟨z'⟩; congr 1; exact Prod.ext h1 h2

variable {P : QuaternionicRepresentation r s V}

theorem positiveGaugeAction_deformationDomainTransition (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (p q : ℍ) (h : GaugeAmbientAlgebra r s) (u : DeformationDomainFiber r s V) :
    P.positiveGaugeAction g (deformationDomainTransition P (p, q, h) u) = deformationDomainTransition P (p, q, g * h) u := by
  rw [deformationDomainTransition_apply, deformationDomainTransition_apply]; unfold QuaternionicRepresentation.positiveGaugeAction
  refine orthogonalSum_ext ?_ (orthogonalSum_ext ?_ ?_)
  · show P.groupAction g ((P.quaternionMul p * P.groupAction h) u.fst) = (P.quaternionMul p * P.groupAction (g * h)) u.fst
    rw [hP.groupAction_mul]
    calc P.groupAction g ((P.quaternionMul p * P.groupAction h) u.fst) = (P.groupAction g * P.quaternionMul p) (P.groupAction h u.fst) := rfl
      _ = (P.quaternionMul p * P.groupAction g) (P.groupAction h u.fst) := by rw [hP.groupAction_commute_quaternionMul]
      _ = _ := rfl
  · show InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction h u.snd.fst) = InfinitesimalGaugeAlgebra.adjointAction (g * h) u.snd.fst
    exact (adjointAction_mul_apply g h _).symm
  · show selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) (selfDualTensorMap p (InfinitesimalGaugeAlgebra.adjointAction h) u.snd.snd) = selfDualTensorMap p (InfinitesimalGaugeAlgebra.adjointAction (g * h)) u.snd.snd
    rw [selfDualTensorMap_one_comp]; congr 2
    exact ContinuousLinearMap.ext fun ξ => (adjointAction_mul_apply g h ξ).symm

theorem deformationDomainTransition_eq_comp_positiveGaugeAction (hP : P.IsQuaternionicUnitary) (p q : ℍ) (h : GaugeAmbientAlgebra r s) (u : DeformationDomainFiber r s V) :
    deformationDomainTransition P (p, q, h) u = deformationDomainTransition P (p, q, 1) (P.positiveGaugeAction h u) := by
  rw [deformationDomainTransition_apply, deformationDomainTransition_apply]; unfold QuaternionicRepresentation.positiveGaugeAction
  refine orthogonalSum_ext ?_ (orthogonalSum_ext ?_ ?_)
  · show (P.quaternionMul p * P.groupAction h) u.fst = (P.quaternionMul p * P.groupAction 1) (P.groupAction h u.fst)
    rw [hP.groupAction_one]; rfl
  · show InfinitesimalGaugeAlgebra.adjointAction h u.snd.fst = InfinitesimalGaugeAlgebra.adjointAction 1 (InfinitesimalGaugeAlgebra.adjointAction h u.snd.fst)
    rw [adjointAction_one]; rfl
  · show selfDualTensorMap p (InfinitesimalGaugeAlgebra.adjointAction h) u.snd.snd = selfDualTensorMap p (InfinitesimalGaugeAlgebra.adjointAction 1) (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction h) u.snd.snd)
    rw [selfDualTensorMap_comp_one, adjointAction_one]; rfl

theorem positiveGaugeAction_mul (hP : P.IsQuaternionicUnitary) (g h : GaugeAmbientAlgebra r s) (u : DeformationDomainFiber r s V) :
    P.positiveGaugeAction (g * h) u = P.positiveGaugeAction g (P.positiveGaugeAction h u) := by
  have e : ∀ k u, P.positiveGaugeAction k u = deformationDomainTransition P (1, 1, k) u := fun k u => by
    simp only [QuaternionicRepresentation.positiveGaugeAction, deformationDomainTransition_apply, QuaternionicRepresentation.positiveAction, hP.quaternionMul_one, one_mul]
  rw [e (g * h), e h, positiveGaugeAction_deformationDomainTransition hP]

end LocalConfigurationLimit
end MonopoleEquations
