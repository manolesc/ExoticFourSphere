import MonopoleEquations.ProductDecompositionDegree.FibreAlgebraCocycleConjugation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FactorRestrictionExtension
variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {Q : QuaternionicRepresentation r s W} {σ : Fin s₁ → Fin s}
  {ι : V₁ →L[ℝ] V} {ρ : V →L[ℝ] V₁} {ι' : W →L[ℝ] V} {ρ' : V →L[ℝ] W}

section
variable (sub : IsSubrepresentation P₁ P σ ι ρ) (sub' : IsSubrepresentation Q P id ι' ρ') (hsum : ∀ v, ι (ρ v) + ι' (ρ' v) = v)
  (horth : ∀ w, ρ (ι' w) = 0)

include sub in
theorem positiveAction_inclusion (k : SpinGaugeMonoid r s) (v : V₁) : P.positiveAction k (ι v) = ι (P₁.positiveAction (SpinGaugeMonoid.restrict σ k) v) := by
  simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, sub.groupAction_incl, sub.quaternionMul_incl]; rfl
include sub in
theorem negativeAction_inclusion (k : SpinGaugeMonoid r s) (v : V₁) : P.negativeAction k (ι v) = ι (P₁.negativeAction (SpinGaugeMonoid.restrict σ k) v) := by
  simp only [QuaternionicRepresentation.negativeAction, ContinuousLinearMap.mul_apply, sub.groupAction_incl, sub.quaternionMul_incl]; rfl
include sub' in
theorem positiveAction_complementInclusion (k : SpinGaugeMonoid r s) (v : W) : P.positiveAction k (ι' v) = ι' (Q.positiveAction k v) := by
  simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, sub'.groupAction_incl, sub'.quaternionMul_incl]; rfl
include sub' in
theorem negativeAction_complementInclusion (k : SpinGaugeMonoid r s) (v : W) : P.negativeAction k (ι' v) = ι' (Q.negativeAction k v) := by
  simp only [QuaternionicRepresentation.negativeAction, ContinuousLinearMap.mul_apply, sub'.groupAction_incl, sub'.quaternionMul_incl]; rfl

include sub sub' hsum horth
theorem projection_positiveAction (k : SpinGaugeMonoid r s) (v : V) : ρ (P.positiveAction k v) = P₁.positiveAction (SpinGaugeMonoid.restrict σ k) (ρ v) := by
  simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, projection_quaternionMul sub sub' hsum horth,
    projection_groupAction sub sub' hsum horth]; rfl
theorem projection_negativeAction (k : SpinGaugeMonoid r s) (v : V) : ρ (P.negativeAction k v) = P₁.negativeAction (SpinGaugeMonoid.restrict σ k) (ρ v) := by
  simp only [QuaternionicRepresentation.negativeAction, ContinuousLinearMap.mul_apply, projection_quaternionMul sub sub' hsum horth,
    projection_groupAction sub sub' hsum horth]; rfl
theorem complementProjection_positiveAction (k : SpinGaugeMonoid r s) (v : V) : ρ' (P.positiveAction k v) = Q.positiveAction k (ρ' v) := by
  simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, complementProjection_quaternionMul sub sub' hsum horth,
    complementProjection_groupAction sub sub' hsum horth]
theorem complementProjection_negativeAction (k : SpinGaugeMonoid r s) (v : V) : ρ' (P.negativeAction k v) = Q.negativeAction k (ρ' v) := by
  simp only [QuaternionicRepresentation.negativeAction, ContinuousLinearMap.mul_apply, complementProjection_quaternionMul sub sub' hsum horth,
    complementProjection_groupAction sub sub' hsum horth]

end

theorem positiveAction_eq_one_of_isSubrepresentation (sub' : IsSubrepresentation Q P id ι' ρ') {z : SpinGaugeMonoid r s} (hz : P.positiveAction z = 1) : Q.positiveAction z = 1 := by
  ext w
  have := congrArg ρ' (positiveAction_complementInclusion sub' z w)
  rw [hz, sub'.proj_incl, ContinuousLinearMap.one_apply, sub'.proj_incl] at this
  rw [ContinuousLinearMap.one_apply]; exact this.symm
theorem negativeAction_eq_one_of_isSubrepresentation (sub' : IsSubrepresentation Q P id ι' ρ') {z : SpinGaugeMonoid r s} (hz : P.negativeAction z = 1) : Q.negativeAction z = 1 := by
  ext w
  have := congrArg ρ' (negativeAction_complementInclusion sub' z w)
  rw [hz, sub'.proj_incl, ContinuousLinearMap.one_apply, sub'.proj_incl] at this
  rw [ContinuousLinearMap.one_apply]; exact this.symm

theorem quaternionMul_groupAction_mul_groupAction_conj (hQ : Q.IsQuaternionicUnitary) (c : ℍ) (g y : GaugeAmbientAlgebra r s) (hg : star g * g = 1) :
    Q.quaternionMul c * Q.groupAction g * Q.groupAction y = Q.groupAction (g * y * star g) * (Q.quaternionMul c * Q.groupAction g) := by
  calc Q.quaternionMul c * Q.groupAction g * Q.groupAction y = Q.quaternionMul c * Q.groupAction (g * y * star g * g) := by
        rw [mul_assoc (g * y), hg, mul_one, hQ.groupAction_mul, mul_assoc]
    _ = Q.groupAction (g * y * star g) * (Q.quaternionMul c * Q.groupAction g) := by
        rw [hQ.groupAction_mul (g * y * star g) g, ← mul_assoc, ← mul_assoc, hQ.groupAction_commute_quaternionMul]

theorem positiveAction_mul (hQ : Q.IsQuaternionicUnitary) (u v : SpinGaugeMonoid r s) : Q.positiveAction (u * v) = Q.positiveAction u * Q.positiveAction v := by
  simp only [QuaternionicRepresentation.positiveAction, Prod.fst_mul, Prod.snd_mul, hQ.quaternionMul_mul, hQ.groupAction_mul, mul_assoc]
  congr 1; rw [← mul_assoc, ← mul_assoc, hQ.groupAction_commute_quaternionMul]
theorem negativeAction_mul (hQ : Q.IsQuaternionicUnitary) (u v : SpinGaugeMonoid r s) : Q.negativeAction (u * v) = Q.negativeAction u * Q.negativeAction v := by
  simp only [QuaternionicRepresentation.negativeAction, Prod.fst_mul, Prod.snd_mul, hQ.quaternionMul_mul, hQ.groupAction_mul, mul_assoc]
  congr 1; rw [← mul_assoc, ← mul_assoc, hQ.groupAction_commute_quaternionMul]

theorem snd_snd_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [Unitary.mem_iff] at hk ⊢
  exact ⟨congrArg (fun t : SpinGaugeMonoid r s => t.2.2) hk.1, congrArg (fun t : SpinGaugeMonoid r s => t.2.2) hk.2⟩

theorem star_snd_apply_mul_self_eq_one {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (b : Fin s) : star (g.2 b) * g.2 b = 1 :=
  congrFun (congrArg Prod.snd (Unitary.star_mul_self_of_mem hg)) b

theorem norm_snd_apply_eq_one {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (b : Fin s) : ‖g.2 b‖ = 1 :=
  (QuaternionStarNorm.complex_star_mul_self_eq_one_iff_norm _).1 (star_snd_apply_mul_self_eq_one hg b)

theorem exists_ker_liftedTransition_mul_liftedTransition_swap {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} (B : LiftedPrincipalBundle P 𝒜)
    (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) :
    ∃ z₁ z₀, P.IsIneffectiveCentral z₁ ∧ P.IsIneffectiveCentral z₀ ∧ B.liftedTransition a b x * B.liftedTransition b a (𝒜.transition a b x) = z₁ * z₀ := by
  have hxt : x ∈ (𝒜.chart a).target := hx.1
  have hxa : x ∈ 𝒜.overlap a a := ⟨hxt, (𝒜.chart a).map_target hxt⟩
  obtain ⟨z₀, hz₀, hev₀⟩ := B.exists_isIneffectiveCentral_mul_eq a a a x ⟨hxa, hxa⟩
  obtain ⟨z₁, hz₁, hev₁⟩ := B.exists_isIneffectiveCentral_mul_eq a b a x ⟨hx, hxa⟩
  have e0 := hev₀.self_of_nhds
  have e1 := hev₁.self_of_nhds
  have hψ : 𝒜.transition a a x = x := (𝒜.chart a).right_inv hxt
  rw [hψ] at e0
  have hu := B.liftedTransition_mem_unitary a a x hxa
  have hkk : B.liftedTransition a a x = z₀ := by
    calc B.liftedTransition a a x = B.liftedTransition a a x * B.liftedTransition a a x * star (B.liftedTransition a a x) := by
          rw [mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one]
      _ = z₀ := by rw [e0, mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one]
  exact ⟨z₁, z₀, hz₁, hz₀, by rw [e1, hkk]⟩

end FactorRestrictionExtension
end MonopoleEquations
