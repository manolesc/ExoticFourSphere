import MonopoleEquations.LinearizationLimits.WordSpanProjectorThickening
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace MomentMapProjectionIdentities
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem inner_apply_self_eq_norm_sq {π : V →L[ℝ] V} (h1 : π * π = π) (h2 : ∀ v w, ⟪π v, w⟫ = ⟪v, π w⟫) (v : V) :
    ⟪π v, v⟫ = ‖π v‖ ^ 2 := by
  have : π (π v) = π v := by
    have := congrArg (fun f : V →L[ℝ] V => f v) h1; simpa using this
  rw [← real_inner_self_eq_norm_sq]
  calc ⟪π v, v⟫ = ⟪π (π v), v⟫ := by rw [this]
    _ = ⟪π v, π v⟫ := h2 _ _

theorem norm_sq_eq_sum_norm_sq_of_sum_eq_one {n : ℕ} {π : Fin n → V →L[ℝ] V} (h1 : ∀ β, π β * π β = π β)
    (h2 : ∀ β v w, ⟪π β v, w⟫ = ⟪v, π β w⟫) (hs : ∑ β, π β = 1) (v : V) :
    ‖v‖ ^ 2 = ∑ β, ‖π β v‖ ^ 2 := by
  have hv : v = ∑ β, π β v := by
    have := congrArg (fun f : V →L[ℝ] V => f v) hs
    simpa [ContinuousLinearMap.coe_sum', Finset.sum_apply] using this.symm
  calc ‖v‖ ^ 2 = ⟪∑ β, π β v, v⟫ := by rw [← hv, real_inner_self_eq_norm_sq]
    _ = ∑ β, ⟪π β v, v⟫ := by rw [sum_inner]
    _ = ∑ β, ‖π β v‖ ^ 2 := by
      refine Finset.sum_congr rfl fun β _ => inner_apply_self_eq_norm_sq (h1 β) (h2 β) v

theorem proj_mul_proj_eq_zero_of_ne {n : ℕ} {π : Fin n → V →L[ℝ] V} (h1 : ∀ β, π β * π β = π β)
    (h2 : ∀ β v w, ⟪π β v, w⟫ = ⟪v, π β w⟫) (hs : ∑ β, π β = 1) (β β' : Fin n) (hne : β ≠ β') :
    π β * π β' = 0 := by
  ext1 w
  set v := π β' w
  have hv : π β' v = v := by
    have := congrArg (fun f : V →L[ℝ] V => f w) (h1 β'); simpa using this
  have hN := norm_sq_eq_sum_norm_sq_of_sum_eq_one h1 h2 hs v
  have hsplit : ∑ γ, ‖π γ v‖ ^ 2 ≥ ‖π β' v‖ ^ 2 + ‖π β v‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ β')]
    have : ‖π β v‖ ^ 2 ≤ ∑ γ ∈ Finset.univ.erase β', ‖π γ v‖ ^ 2 :=
      Finset.single_le_sum (f := fun γ => ‖π γ v‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
    linarith
  rw [hv] at hsplit
  have h0 : ‖π β v‖ ^ 2 = 0 := by
    have := sq_nonneg ‖π β v‖; linarith
  have : π β v = 0 := by simpa using h0
  simpa [v] using this

theorem mul_infinitesimalAction_comm_of_groupAction {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {π : V →L[ℝ] V} (h : ∀ g, π * P.groupAction g = P.groupAction g * π)
    (ξ : InfinitesimalGaugeAlgebra r s) : π * P.infinitesimalAction ξ = P.infinitesimalAction ξ * π := by
  have hd : DifferentiableAt ℝ P.groupAction 1 := (hP.contDiff_groupAction.differentiable (by simp)).differentiableAt
  have e1 : (fun g => π * P.groupAction g) = (fun g => P.groupAction g * π) := funext h
  have d1 : HasFDerivAt (fun g => π * P.groupAction g)
      ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V) π).comp (fderiv ℝ P.groupAction 1)) 1 :=
    (ContinuousLinearMap.mul ℝ (V →L[ℝ] V) π).hasFDerivAt.comp 1 hd.hasFDerivAt
  have d2 : HasFDerivAt (fun g => P.groupAction g * π)
      (((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip π).comp (fderiv ℝ P.groupAction 1)) 1 :=
    ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip π).hasFDerivAt.comp 1 hd.hasFDerivAt
  rw [e1] at d1
  have := congrArg (fun L => L (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (d1.unique d2)
  simpa [QuaternionicRepresentation.infinitesimalAction] using this

theorem polarizedMomentMap_apply (P : QuaternionicRepresentation r s V) (a : Fin 3) (v w : V) :
    P.polarizedMomentMap a v w = ∑ α, ⟪P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v), w⟫ • InfinitesimalGaugeAlgebra.basisVector α := by
  simp [QuaternionicRepresentation.polarizedMomentMap]
  rfl

theorem polarizedMomentMap_apply_left_eq_right (P : QuaternionicRepresentation r s V) {T : V →L[ℝ] V} (hT : ∀ v w, ⟪T v, w⟫ = ⟪v, T w⟫)
    (hq : ∀ a, T * P.quaternionMul a = P.quaternionMul a * T) (hr : ∀ ξ, T * P.infinitesimalAction ξ = P.infinitesimalAction ξ * T) (a : Fin 3) (v w : V) :
    P.polarizedMomentMap a (T v) w = P.polarizedMomentMap a v (T w) := by
  rw [polarizedMomentMap_apply, polarizedMomentMap_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  have h1 : P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) (T v) = T (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v) := by
    have := congrArg (fun f : V →L[ℝ] V => f v) (hr (InfinitesimalGaugeAlgebra.basisVector α)); simpa using this.symm
  have h2 : P.quaternionMul (imaginaryUnits a) (T (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v)) = T (P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v)) := by
    have := congrArg (fun f : V →L[ℝ] V => f (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v)) (hq (imaginaryUnits a)); simpa using this.symm
  rw [h1, h2, hT]

theorem scaledMomentMap_apply_left_eq_right (P : QuaternionicRepresentation r s V) {T : V →L[ℝ] V} (hT : ∀ v w, ⟪T v, w⟫ = ⟪v, T w⟫)
    (hq : ∀ a, T * P.quaternionMul a = P.quaternionMul a * T) (hr : ∀ ξ, T * P.infinitesimalAction ξ = P.infinitesimalAction ξ * T) (τ : GaugeFactor r s → ℝ) (v w : V) :
    P.scaledMomentMap τ (T v) w = P.scaledMomentMap τ v (T w) := by
  simp only [QuaternionicRepresentation.scaledMomentMap, polarizedMomentMap_apply_left_eq_right P hT hq hr]

theorem scaledMomentMap_sum_smul_left (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) {ι : Type} (S : Finset ι) (k : ι → ℝ)
    (u : ι → V) (w : V) : P.scaledMomentMap τ (∑ β ∈ S, k β • u β) w = ∑ β ∈ S, k β • P.scaledMomentMap τ (u β) w := by
  ext a α
  simp [QuaternionicRepresentation.scaledMomentMap, map_sum, map_smul, Finset.sum_apply]

theorem scale_one (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.couplingScale (1 : GaugeFactor r s → ℝ) ξ = ξ := by
  ext α; simp [InfinitesimalGaugeAlgebra.couplingScale]

theorem eq_sum_smul_basisVector (ξ : InfinitesimalGaugeAlgebra r s) : ξ = ∑ α, ξ α • InfinitesimalGaugeAlgebra.basisVector α := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (GaugeAlgebraBasisIndex r s) ℝ).sum_repr ξ]
  simp [InfinitesimalGaugeAlgebra.basisVector]

theorem inner_selfDualAction_eq_inner_scaledMomentMap (P : QuaternionicRepresentation r s V) (η : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) (v w : V) :
    ⟪P.imQuaternionTensorAction (fun b => η b) v, w⟫ = ⟪η, P.scaledMomentMap 1 v w⟫ := by
  rw [PiLp.inner_apply]
  simp only [QuaternionicRepresentation.imQuaternionTensorAction, ContinuousLinearMap.coe_sum', Finset.sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e1 : (P.scaledMomentMap 1 v w) b = P.polarizedMomentMap b v w := by simp [QuaternionicRepresentation.scaledMomentMap, scale_one]
  have hr : P.infinitesimalAction (η b) = ∑ α, η b α • P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) := by
    conv_lhs => rw [eq_sum_smul_basisVector (η b)]
    simp only [map_sum, map_smul]
  have hl : ⟪(P.quaternionMul (imaginaryUnits b) * P.infinitesimalAction (η b)) v, w⟫ =
      ∑ α, η b α * ⟪P.quaternionMul (imaginaryUnits b) (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v), w⟫ := by
    rw [ContinuousLinearMap.mul_apply, hr]
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      map_sum, map_smul, sum_inner, real_inner_smul_left]
  rw [hl, e1, polarizedMomentMap_apply, inner_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [real_inner_smul_right]
  simp [InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.inner_single_right, mul_comm]

theorem exists_norm_scaledMomentMap_le (P : QuaternionicRepresentation r s V) : ∃ K, ∀ u : V, ‖P.scaledMomentMap 1 u u‖ ≤ K * ‖u‖ ^ 2 := by
  set K := ∑ a : Fin 3, ‖P.polarizedMomentMap a‖
  refine ⟨2 * K, fun u => ?_⟩
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hc : ∀ a, ‖(P.scaledMomentMap 1 u u) a‖ ≤ K * ‖u‖ ^ 2 := fun a => by
    have e1 : (P.scaledMomentMap 1 u u) a = P.polarizedMomentMap a u u := by simp [QuaternionicRepresentation.scaledMomentMap, scale_one]
    rw [e1]
    have h1 := (P.polarizedMomentMap a).le_opNorm₂ u u
    have h2 : ‖P.polarizedMomentMap a‖ ≤ K := Finset.single_le_sum (f := fun a => ‖P.polarizedMomentMap a‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    calc _ ≤ ‖P.polarizedMomentMap a‖ * ‖u‖ * ‖u‖ := h1
      _ ≤ K * ‖u‖ * ‖u‖ := by gcongr
      _ = _ := by ring
  have hsq : ‖P.scaledMomentMap 1 u u‖ ^ 2 ≤ 3 * (K * ‖u‖ ^ 2) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ a, ‖(P.scaledMomentMap 1 u u) a‖ ^ 2 ≤ ∑ _a : Fin 3, (K * ‖u‖ ^ 2) ^ 2 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hc a) 2
      _ = _ := by simp
  have hy : 0 ≤ K * ‖u‖ ^ 2 := by positivity
  nlinarith [norm_nonneg (P.scaledMomentMap 1 u u)]

theorem sum_smul_apply {n : ℕ} (k : Fin n → ℝ) (π : Fin n → V →L[ℝ] V) (v : V) :
    (∑ β, k β • π β) v = ∑ β, k β • π β v := by
  simp [ContinuousLinearMap.coe_sum', Finset.sum_apply]

end MomentMapProjectionIdentities

open MomentMapProjectionIdentities in
theorem blockWeightedExtensionIdentities_holds : BlockWeightedExtensionIdentities := by
  intro r s V _ _ _ P τ hP E hE
  have hb := hE.blocks
  have h1 : ∀ β, E.blockProjection β * E.blockProjection β = E.blockProjection β := fun β => (hb.isEquivariantProjection β).1
  have h1v : ∀ β v, E.blockProjection β (E.blockProjection β v) = E.blockProjection β v := fun β v => by
    have := congrArg (fun f : V →L[ℝ] V => f v) (h1 β); simpa using this
  have h2 : ∀ β v w, ⟪E.blockProjection β v, w⟫ = ⟪v, E.blockProjection β w⟫ := fun β => (hb.isEquivariantProjection β).2.1
  have hq : ∀ β a, E.blockProjection β * P.quaternionMul a = P.quaternionMul a * E.blockProjection β := fun β => (hb.isEquivariantProjection β).2.2.1
  have hg : ∀ β g, E.blockProjection β * P.groupAction g = P.groupAction g * E.blockProjection β := fun β => (hb.isEquivariantProjection β).2.2.2
  have hr : ∀ β ξ, E.blockProjection β * P.infinitesimalAction ξ = P.infinitesimalAction ξ * E.blockProjection β := fun β => mul_infinitesimalAction_comm_of_groupAction hP (hg β)
  have ho := proj_mul_proj_eq_zero_of_ne h1 h2 hb.sum_eq_one
  have hov : ∀ β β', β ≠ β' → ∀ v, E.blockProjection β (E.blockProjection β' v) = 0 := fun β β' h v => by
    have := congrArg (fun f : V →L[ℝ] V => f v) (ho β β' h); simpa using this
  have hN := norm_sq_eq_sum_norm_sq_of_sum_eq_one h1 h2 hb.sum_eq_one
  have hTs : ∀ k : Fin E.numBlocks → ℝ, ∀ v w, ⟪(∑ β, k β • E.blockProjection β) v, w⟫ = ⟪v, (∑ β, k β • E.blockProjection β) w⟫ := by
    intro k v w
    simp only [sum_smul_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h2]
  have hTq : ∀ k : Fin E.numBlocks → ℝ, ∀ a, (∑ β, k β • E.blockProjection β) * P.quaternionMul a = P.quaternionMul a * (∑ β, k β • E.blockProjection β) := by
    intro k a
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hq]
  have hTr : ∀ k : Fin E.numBlocks → ℝ, ∀ ξ, (∑ β, k β • E.blockProjection β) * P.infinitesimalAction ξ = P.infinitesimalAction ξ * (∑ β, k β • E.blockProjection β) := by
    intro k ξ
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hr]
  have hT2 : ∀ (k : Fin E.numBlocks → ℝ) τ v w, P.scaledMomentMap τ ((∑ β, k β • E.blockProjection β) v) w =
      ∑ β, k β • P.scaledMomentMap τ (E.blockProjection β v) (E.blockProjection β w) := by
    intro k τ v w
    rw [sum_smul_apply, scaledMomentMap_sum_smul_left]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← h1v β v, scaledMomentMap_apply_left_eq_right P (h2 β) (hq β) (hr β), h1v]
  have hwt : ∀ n v γ, E.blockProjection γ (E.weightOperator n v) = E.blockWeight n γ • E.blockProjection γ v := by
    intro n v γ
    simp only [BlockWeightedExtension.weightOperator, sum_smul_apply, map_sum, map_smul]
    rw [Finset.sum_eq_single γ (fun β _ hβ => by rw [hov γ β (Ne.symm hβ), smul_zero])
      (fun h => absurd (Finset.mem_univ γ) h), h1v]
  have hwi : ∀ n v, ⟪E.weightOperator n v, v⟫ = ∑ β, E.blockWeight n β * ‖E.blockProjection β v‖ ^ 2 := by
    intro n v
    simp only [BlockWeightedExtension.weightOperator, sum_smul_apply, sum_inner, real_inner_smul_left, inner_apply_self_eq_norm_sq (h1 _) (h2 _)]
  refine ⟨ho, hN, hr, fun k τ v w => ⟨scaledMomentMap_apply_left_eq_right P (hTs k) (hTq k) (hTr k) τ v w, hT2 k τ v w⟩,
    fun n v => ⟨hwi n v, ?_⟩, ?_, fun η v w => inner_selfDualAction_eq_inner_scaledMomentMap P η v w, ?_⟩
  · rw [hN (E.weightOperator n v), hwi, Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    rw [hwt, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have ha : E.blockWeight n β ≤ ∑ β, E.blockWeight n β :=
      Finset.single_le_sum (f := fun β => E.blockWeight n β) (fun β _ => hE.weight_nonneg n β) (Finset.mem_univ β)
    have h3 := hE.weight_nonneg n β
    have h4 := sq_nonneg ‖E.blockProjection β v‖
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (mul_nonneg h3 h4)]
  · obtain ⟨K, hK⟩ := exists_norm_scaledMomentMap_le P
    refine ⟨K, fun n v => ?_⟩
    rw [hwi, show E.weightOperator n v = (∑ β, E.blockWeight n β • E.blockProjection β) v from rfl, hT2, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hE.weight_nonneg n β)]
    have := hK (E.blockProjection β v)
    have := hE.weight_nonneg n β
    nlinarith
  · intro e A x i β
    exact ⟨by simp only [QuaternionicRepresentation.positiveSpinorConnection, mul_add, add_mul, hq, hr], by simp only [QuaternionicRepresentation.negativeSpinorConnection, mul_add, add_mul, hq, hr]⟩

instance instFactExteriorAlgebraProperties : Fact BlockWeightedExtensionIdentities := ⟨blockWeightedExtensionIdentities_holds⟩

end MonopoleEquations
