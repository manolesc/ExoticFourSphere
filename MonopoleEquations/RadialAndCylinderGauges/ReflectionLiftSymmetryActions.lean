import MonopoleEquations.RadialAndCylinderGauges.NegConjWeightedNorms
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace WeightedConfigurationReflection
open PlanarFieldEquations

abbrev reflectionLiftGaugePart : GaugeAmbientAlgebra 2 2 := reflectionLift.2.2

theorem fieldSymmetryAction_fst (k : SpinGaugeMonoid 2 2) (v : FieldSpace) :
    (fieldSymmetryAction k v).fst = pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) v.fst := rfl
theorem fieldSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (v : FieldSpace) : (fieldSymmetryAction k v).snd = bifundamentalDoubletFirstRep.positiveAction k v.snd := rfl
theorem equationSymmetryAction_fst (k : SpinGaugeMonoid 2 2) (y : EquationSpace) : (equationSymmetryAction k y).fst = selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) y.fst := rfl
theorem equationSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (y : EquationSpace) : (equationSymmetryAction k y).snd = bifundamentalDoubletFirstRep.negativeAction k y.snd := rfl
theorem positiveAction_apply (k : SpinGaugeMonoid 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction k v = bifundamentalDoubletFirstRep.quaternionMul k.1 (bifundamentalDoubletFirstRep.groupAction k.2.2 v) := rfl
theorem negativeAction_apply (k : SpinGaugeMonoid 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.negativeAction k v = bifundamentalDoubletFirstRep.quaternionMul k.2.1 (bifundamentalDoubletFirstRep.groupAction k.2.2 v) := rfl
theorem equationSpace_ext {v w : EquationSpace} (h1 : v.fst = w.fst) (h2 : v.snd = w.snd) : v = w :=
  (WithLp.ext_iff 2).2 (Prod.ext h1 h2)

theorem reflectionLift_mem_unitary [Fact FrameChangeActionProperties] : reflectionLift ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties); exact h
theorem fieldSymmetryAction_reflectionLift_reflectionLift [Fact FrameChangeActionProperties] (v : FieldSpace) : fieldSymmetryAction reflectionLift (fieldSymmetryAction reflectionLift v) = v := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties); exact h v
theorem fieldSymmetryAction_reflectionLift_negationLift_comm [Fact FrameChangeActionProperties] (v : FieldSpace) : fieldSymmetryAction reflectionLift (fieldSymmetryAction negationLift v) = fieldSymmetryAction negationLift (fieldSymmetryAction reflectionLift v) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties); exact h v
theorem adjointAction_reflectionLiftGaugePart_torusVector [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) : InfinitesimalGaugeAlgebra.adjointAction reflectionLiftGaugePart (torusVector y) = torusVector ![-y 0, -y 1, y 2, y 3] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties); exact h y
theorem fieldSymmetryAction_reflectionLift_fst_apply [Fact FrameChangeActionProperties] (v : FieldSpace) (i : Fin 4) :
    (fieldSymmetryAction reflectionLift v).fst i = (![-1, -1, 1, 1] i : ℝ) • InfinitesimalGaugeAlgebra.adjointAction reflectionLiftGaugePart (v.fst i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact h v i
theorem symmetryAction_mul_isometry_equivariant_of_mem_unitary [Fact FrameChangeActionProperties] (k k' : SpinGaugeMonoid 2 2) (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2)) :
    (∀ v, fieldSymmetryAction (k * k') v = fieldSymmetryAction k (fieldSymmetryAction k' v)) ∧ (∀ y, equationSymmetryAction (k * k') y = equationSymmetryAction k (equationSymmetryAction k' y)) ∧
    (∀ e : BoundedPolynomialMap, e.conjugate (k * k') = (e.conjugate k').conjugate k) ∧ (∀ v, ‖fieldSymmetryAction k v‖ = ‖v‖) ∧ (∀ y, ‖equationSymmetryAction k y‖ = ‖y‖) ∧
    (∀ (e : BoundedPolynomialMap) v, (e.conjugate k).eval (bifundamentalDoubletFirstRep.positiveAction k v) = equationSymmetryAction k (e.eval v)) ∧
    (∀ e : BoundedPolynomialMap, e.IsEquivariant → (e.conjugate k).IsEquivariant ∧ e.conjugate k = e.conjugate (k.1, k.2.1, 1)) ∧
    (∀ t₀ t' y, equationWeightedNormSq (doubletCouplings t₀ t') (equationSymmetryAction k y) = equationWeightedNormSq (doubletCouplings t₀ t') y) ∧ ∀ t₀ t' v, doubletFirstDefect t₀ t' (bifundamentalDoubletFirstRep.positiveAction k v) = doubletFirstDefect t₀ t' v :=
  (Fact.out : FrameChangeActionProperties).1 k k' hk hk'
theorem fieldSymmetryAction_one [Fact FrameChangeActionProperties] (v : FieldSpace) : fieldSymmetryAction 1 v = v := (Fact.out : FrameChangeActionProperties).2.1 v

theorem norm_fieldSymmetryAction_reflectionLift [Fact FrameChangeActionProperties] (v : FieldSpace) : ‖fieldSymmetryAction reflectionLift v‖ = ‖v‖ :=
  (symmetryAction_mul_isometry_equivariant_of_mem_unitary reflectionLift reflectionLift reflectionLift_mem_unitary reflectionLift_mem_unitary).2.2.2.1 v
theorem norm_equationSymmetryAction_reflectionLift [Fact FrameChangeActionProperties] (y : EquationSpace) : ‖equationSymmetryAction reflectionLift y‖ = ‖y‖ :=
  (symmetryAction_mul_isometry_equivariant_of_mem_unitary reflectionLift reflectionLift reflectionLift_mem_unitary reflectionLift_mem_unitary).2.2.2.2.1 y

theorem positiveAction_reflectionLift_reflectionLift [Fact FrameChangeActionProperties] (w : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction reflectionLift (bifundamentalDoubletFirstRep.positiveAction reflectionLift w) = w := by
  have h := congrArg (fun v : FieldSpace => v.snd) (fieldSymmetryAction_reflectionLift_reflectionLift (WithLp.toLp 2 (0, w)))
  simp only [fieldSymmetryAction_snd] at h
  simpa using h

theorem norm_positiveAction_reflectionLift [Fact FrameChangeActionProperties] (w : MatterSpace) : ‖bifundamentalDoubletFirstRep.positiveAction reflectionLift w‖ = ‖w‖ := by
  have h := norm_fieldSymmetryAction_reflectionLift (WithLp.toLp 2 (0, w))
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2, fieldSymmetryAction_fst, fieldSymmetryAction_snd] at h
  simpa using h

theorem adjointAction_reflectionLiftGaugePart_reflectionLiftGaugePart [Fact FrameChangeActionProperties] (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.adjointAction reflectionLiftGaugePart (InfinitesimalGaugeAlgebra.adjointAction reflectionLiftGaugePart ξ) = ξ := by
  have h := congrArg (fun w : FieldSpace => w.fst 0) (fieldSymmetryAction_reflectionLift_reflectionLift (WithLp.toLp 2 (WithLp.toLp 2 ![ξ, 0, 0, 0], 0)))
  simp only [fieldSymmetryAction_reflectionLift_fst_apply] at h
  simpa using h

theorem reflectionLiftGaugePart_mem_unitary [Fact FrameChangeActionProperties] : reflectionLiftGaugePart ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  have h := reflectionLift_mem_unitary
  rw [Unitary.mem_iff] at h ⊢
  exact ⟨congrArg (fun p : SpinGaugeMonoid 2 2 => p.2.2) h.1, congrArg (fun p : SpinGaugeMonoid 2 2 => p.2.2) h.2⟩

theorem norm_adjointAction_reflectionLiftGaugePart [Fact FrameChangeActionProperties] (ξ : GaugeAlgebra) : ‖InfinitesimalGaugeAlgebra.adjointAction reflectionLiftGaugePart ξ‖ = ‖ξ‖ := InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary reflectionLiftGaugePart_mem_unitary ξ

theorem positiveAction_reflectionLift_mul_self [Fact FrameChangeActionProperties] (w : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction (reflectionLift * reflectionLift) w = w := by
  have h := congrArg (fun v : FieldSpace => v.snd)
    ((symmetryAction_mul_isometry_equivariant_of_mem_unitary reflectionLift reflectionLift reflectionLift_mem_unitary reflectionLift_mem_unitary).1 (WithLp.toLp 2 (0, w)))
  simp only [fieldSymmetryAction_snd, positiveAction_reflectionLift_reflectionLift] at h
  simpa using h

theorem equationSymmetryAction_reflectionLift_mul_self [Fact FrameChangeActionProperties] (y : EquationSpace) : equationSymmetryAction (reflectionLift * reflectionLift) y = y := by
  have hq : (reflectionLift * reflectionLift).1 = -1 := by
    show (-imaginaryUnits 0) * (-imaginaryUnits 0) = (-1 : ℍ)
    rw [neg_mul_neg, imaginaryUnits_mul_self]
  have hq2 : (reflectionLift * reflectionLift).2.1 = (reflectionLift * reflectionLift).1 := by simp [reflectionLift]
  have hAd : InfinitesimalGaugeAlgebra.adjointAction (reflectionLift * reflectionLift).2.2 = 1 := by
    rw [show (reflectionLift * reflectionLift).2.2 = reflectionLiftGaugePart * reflectionLiftGaugePart from rfl, InfinitesimalGaugeAlgebra.adjointAction_mul]
    ext1 ξ; exact adjointAction_reflectionLiftGaugePart_reflectionLiftGaugePart ξ
  have hadm : ∀ a b : Fin 3, conjImMatrix (-1) a b = if a = b then 1 else 0 := by
    intro a b; rw [← conjImMatrix_one]; simp [conjImMatrix]
  refine equationSpace_ext ?_ ?_
  · rw [equationSymmetryAction_fst, hAd, hq]
    ext a
    simp only [selfDualTensorMap, piLpCLM_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, piLpProj_apply]
    simp [hadm]
  · rw [equationSymmetryAction_snd, negativeAction_apply, hq2, ← positiveAction_apply, positiveAction_reflectionLift_mul_self]

theorem equationSymmetryAction_reflectionLift_reflectionLift [Fact FrameChangeActionProperties] (y : EquationSpace) : equationSymmetryAction reflectionLift (equationSymmetryAction reflectionLift y) = y := by
  rw [← (symmetryAction_mul_isometry_equivariant_of_mem_unitary reflectionLift reflectionLift reflectionLift_mem_unitary reflectionLift_mem_unitary).2.1 y, equationSymmetryAction_reflectionLift_mul_self]

theorem conjugate_conjugate_reflectionLift [Fact FrameChangeActionProperties] (e : BoundedPolynomialMap) : (e.conjugate reflectionLift).conjugate reflectionLift = e := by
  rw [← (symmetryAction_mul_isometry_equivariant_of_mem_unitary reflectionLift reflectionLift reflectionLift_mem_unitary reflectionLift_mem_unitary).2.2.1 e]
  have hk : reflectionLift * reflectionLift ∈ unitary (SpinGaugeMonoid 2 2) := mul_mem reflectionLift_mem_unitary reflectionLift_mem_unitary
  have hS : ∀ w, bifundamentalDoubletFirstRep.positiveAction (star (reflectionLift * reflectionLift)) w = w := fun w => by
    have h := congrArg (fun v : FieldSpace => v.snd)
      ((symmetryAction_mul_isometry_equivariant_of_mem_unitary (reflectionLift * reflectionLift) (star (reflectionLift * reflectionLift)) hk (Unitary.star_mem hk)).1 (WithLp.toLp 2 (0, w)))
    rw [Unitary.mul_star_self_of_mem hk, fieldSymmetryAction_one] at h
    simp only [fieldSymmetryAction_snd, positiveAction_reflectionLift_mul_self] at h
    simpa using h.symm
  funext d; ext m
  show equationSymmetryAction (reflectionLift * reflectionLift) (e d fun i => bifundamentalDoubletFirstRep.positiveAction (star (reflectionLift * reflectionLift)) (m i)) = e d m
  simp only [hS, equationSymmetryAction_reflectionLift_mul_self]

theorem eval_conjugate_reflectionLift [Fact FrameChangeActionProperties] (e : BoundedPolynomialMap) (w : MatterSpace) :
    (e.conjugate reflectionLift).eval w = equationSymmetryAction reflectionLift (e.eval (bifundamentalDoubletFirstRep.positiveAction reflectionLift w)) := by
  have := (symmetryAction_mul_isometry_equivariant_of_mem_unitary reflectionLift reflectionLift reflectionLift_mem_unitary reflectionLift_mem_unitary).2.2.2.2.2.1 e (bifundamentalDoubletFirstRep.positiveAction reflectionLift w)
  rwa [positiveAction_reflectionLift_reflectionLift] at this

theorem reflectPolynomialMap_reflectPolynomialMap [Fact FrameChangeActionProperties] (e : ℂ → BoundedPolynomialMap) : reflectPolynomialMap (reflectPolynomialMap e) = e := by
  funext z; simp [reflectPolynomialMap, negConj_negConj, conjugate_conjugate_reflectionLift]

theorem reflectConfiguration_reflectConfiguration [Fact FrameChangeActionProperties] (c : ℂ → FieldSpace) : reflectConfiguration (reflectConfiguration c) = c := by
  funext z; simp [reflectConfiguration, fieldPullback, negConj_negConj, fieldSymmetryAction_reflectionLift_reflectionLift]

theorem negLastTwoCoords_negLastTwoCoords (y : Fin 4 → ℝ) : negLastTwoCoords (negLastTwoCoords y) = y := by
  funext i; fin_cases i <;> simp [negLastTwoCoords]

end WeightedConfigurationReflection
end MonopoleEquations
