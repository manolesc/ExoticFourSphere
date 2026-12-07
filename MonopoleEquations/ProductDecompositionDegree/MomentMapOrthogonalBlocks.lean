import MonopoleEquations.ProductDecompositionDegree.InterpolationPathProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.BlockMomentMapCoercivity
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem continuousLinearMap_apply_eq_of_eq {L L' : V →L[ℝ] V} (h : L = L') (v : V) : L v = L' v := by rw [h]

theorem sum_smul_apply {n : ℕ} (c : Fin n → ℝ) (π : Fin n → V →L[ℝ] V) (v : V) :
    (∑ β, c β • π β) v = ∑ β, c β • π β v := by
  simp

theorem sum_one_smul_apply_eq_self_of_sum_eq_one {n : ℕ} {π : Fin n → V →L[ℝ] V} (hs : ∑ β, π β = 1) (v : V) :
    ∑ β, (1 : ℝ) • π β v = v := by
  have := continuousLinearMap_apply_eq_of_eq hs v
  simpa using this

theorem norm_sq_eq_sum_norm_sq_proj {n : ℕ} {π : Fin n → V →L[ℝ] V} (hsym : ∀ β v w, ⟪π β v, w⟫ = ⟪v, π β w⟫)
    (hid : ∀ β, π β * π β = π β) (hs : ∑ β, π β = 1) (v : V) : ‖v‖ ^ 2 = ∑ β, ‖π β v‖ ^ 2 := by
  have h1 : ∀ β, ‖π β v‖ ^ 2 = ⟪π β v, v⟫ := fun β => by
    rw [← real_inner_self_eq_norm_sq, hsym β v (π β v)]
    rw [show π β (π β v) = π β v from continuousLinearMap_apply_eq_of_eq (hid β) v]
    exact real_inner_comm _ _
  simp_rw [h1]
  rw [← sum_inner]
  have := sum_one_smul_apply_eq_self_of_sum_eq_one hs v
  simp only [one_smul] at this
  rw [this, real_inner_self_eq_norm_sq]

theorem proj_mul_proj_eq_zero_of_ne {n : ℕ} {π : Fin n → V →L[ℝ] V} (hsym : ∀ β v w, ⟪π β v, w⟫ = ⟪v, π β w⟫)
    (hid : ∀ β, π β * π β = π β) (hs : ∑ β, π β = 1) {β β' : Fin n} (h : β ≠ β') :
    π β * π β' = 0 := by
  ext1 w
  show π β (π β' w) = 0
  have hu : π β' (π β' w) = π β' w := continuousLinearMap_apply_eq_of_eq (hid β') w
  have key := norm_sq_eq_sum_norm_sq_proj hsym hid hs (π β' w)
  have hle : ∑ γ ∈ ({β, β'} : Finset (Fin n)), ‖π γ (π β' w)‖ ^ 2 ≤ ∑ γ, ‖π γ (π β' w)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_pair h, hu, ← key] at hle
  have h0 : ‖π β (π β' w)‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h0)

theorem inner_proj_proj_eq_zero_of_ne {n : ℕ} {π : Fin n → V →L[ℝ] V} (hsym : ∀ β v w, ⟪π β v, w⟫ = ⟪v, π β w⟫)
    (hid : ∀ β, π β * π β = π β) (hs : ∑ β, π β = 1) {β β' : Fin n} (h : β ≠ β') (v w : V) :
    ⟪π β v, π β' w⟫ = 0 := by
  rw [hsym, show π β (π β' w) = 0 from continuousLinearMap_apply_eq_of_eq (proj_mul_proj_eq_zero_of_ne hsym hid hs h) w, inner_zero_right]

theorem irreducibleDecomposition_apply_apply_eq_ite {n : ℕ} {π : Fin n → V →L[ℝ] V} (hb : P.IrreducibleDecomposition n π) (β β' : Fin n) (v : V) :
    π β (π β' v) = if β = β' then π β' v else 0 := by
  split_ifs with h
  · subst h; exact continuousLinearMap_apply_eq_of_eq (hb.isEquivariantProjection β).1 v
  · exact continuousLinearMap_apply_eq_of_eq (proj_mul_proj_eq_zero_of_ne (fun β => (hb.isEquivariantProjection β).2.1) (fun β => (hb.isEquivariantProjection β).1) hb.sum_eq_one h) v

theorem commute_infinitesimalAction_of_commute_groupAction (hP : P.IsQuaternionicUnitary) (L : V →L[ℝ] V) (hL : ∀ g, L * P.groupAction g = P.groupAction g * L) (ξ : InfinitesimalGaugeAlgebra r s) :
    L * P.infinitesimalAction ξ = P.infinitesimalAction ξ * L := by
  have h1 := ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)) L).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s)
    (QuaternionicActionDerivative.hasFDerivAt_groupAction hP 1)
  have h2 := ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip L).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s)
    (QuaternionicActionDerivative.hasFDerivAt_groupAction hP 1)
  have h1' := h1.congr_of_eventuallyEq (f₁ := fun g => P.groupAction g * L)
    (Filter.Eventually.of_forall fun g => by simp [hL])
  have e := congrArg (fun T => T (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (h1'.unique h2)
  simpa [QuaternionicRepresentation.infinitesimalAction] using e

theorem bilinear_sum_smul_eq_sum_mul_smul {n : ℕ} {W : Type} [AddCommGroup W] [Module ℝ W] (π : Fin n → V →L[ℝ] V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (hB : ∀ β β' v w, β ≠ β' → B (π β v) (π β' w) = 0)
    (c d : Fin n → ℝ) (v w : V) :
    B (∑ β, c β • π β v) (∑ β, d β • π β w) = ∑ β, (c β * d β) • B (π β v) (π β w) := by
  have e1 : ∀ β, B (c β • π β v) (∑ β', d β' • π β' w) = (c β * d β) • B (π β v) (π β w) := by
    intro β
    rw [map_sum, Finset.sum_eq_single β (fun β' _ hne => by simp [hB β β' v w hne.symm]) (by simp)]
    simp [smul_smul, mul_comm]
  rw [map_sum B (fun β => c β • π β v) Finset.univ, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun β _ => e1 β

theorem bilinear_sum_smul_self_eq_sum_smul_of_sum_eq_one {n : ℕ} {W : Type} [AddCommGroup W] [Module ℝ W] {π : Fin n → V →L[ℝ] V}
    (hs : ∑ β, π β = 1) (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (hB : ∀ β β' v w, β ≠ β' → B (π β v) (π β' w) = 0)
    (c : Fin n → ℝ) (v : V) : B (∑ β, c β • π β v) v = ∑ β, c β • B (π β v) (π β v) := by
  have := bilinear_sum_smul_eq_sum_mul_smul π B hB c (fun _ => 1) v v
  simp only [mul_one] at this
  rwa [sum_one_smul_apply_eq_self_of_sum_eq_one hs v] at this

theorem bilinear_sum_sqrt_smul_eq_sum_smul {n : ℕ} {W : Type} [AddCommGroup W] [Module ℝ W] {π : Fin n → V →L[ℝ] V}
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (hB : ∀ β β' v w, β ≠ β' → B (π β v) (π β' w) = 0)
    (c : Fin n → ℝ) (hc : ∀ β, 0 ≤ c β) (v : V) :
    B (∑ β, √(c β) • π β v) (∑ β, √(c β) • π β v) = ∑ β, c β • B (π β v) (π β v) := by
  rw [bilinear_sum_smul_eq_sum_mul_smul π B hB]
  exact Finset.sum_congr rfl fun β _ => by rw [Real.mul_self_sqrt (hc β)]

theorem apply_comm_of_mul_comm {L T : V →L[ℝ] V} (h : L * T = T * L) (w : V) : T (L w) = L (T w) :=
  (continuousLinearMap_apply_eq_of_eq h w).symm

def momentMapBilinear (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s) :=
  LinearMap.mk₂ ℝ (P.scaledMomentMap τ)
    (fun x y z => PiLp.ext fun a => by simp [QuaternionicRepresentation.scaledMomentMap])
    (fun c x y => PiLp.ext fun a => by simp [QuaternionicRepresentation.scaledMomentMap])
    (fun x y z => PiLp.ext fun a => by simp [QuaternionicRepresentation.scaledMomentMap])
    (fun c x y => PiLp.ext fun a => by simp [QuaternionicRepresentation.scaledMomentMap])

theorem scaledMomentTerm_eq_scaledMomentMap (τ : GaugeFactor r s → ℝ) (v w : V) : momentMapBilinear P τ v w = P.scaledMomentMap τ v w := rfl

theorem polarizedMomentMap_apply_eq_zero_of_ne (hP : P.IsQuaternionicUnitary) {n : ℕ} {π : Fin n → V →L[ℝ] V} (hb : P.IrreducibleDecomposition n π) {β β' : Fin n}
    (h : β ≠ β') (a : Fin 3) (v w : V) : P.polarizedMomentMap a (π β v) (π β' w) = 0 := by
  refine PiLp.ext fun α => ?_
  rw [QuaternionicRepresentation.polarizedMomentMap_apply, apply_comm_of_mul_comm (commute_infinitesimalAction_of_commute_groupAction hP (π β) (hb.isEquivariantProjection β).2.2.2 _),
    apply_comm_of_mul_comm ((hb.isEquivariantProjection β).2.2.1 _), inner_proj_proj_eq_zero_of_ne (fun β => (hb.isEquivariantProjection β).2.1) (fun β => (hb.isEquivariantProjection β).1)
    hb.sum_eq_one h]
  simp

theorem momentMapBilinear_apply_eq_zero_of_ne (hP : P.IsQuaternionicUnitary) {n : ℕ} {π : Fin n → V →L[ℝ] V} (hb : P.IrreducibleDecomposition n π) (τ : GaugeFactor r s → ℝ)
    (β β' : Fin n) (v w : V) (h : β ≠ β') : momentMapBilinear P τ (π β v) (π β' w) = 0 :=
  PiLp.ext fun a => by simp [scaledMomentTerm_eq_scaledMomentMap, QuaternionicRepresentation.scaledMomentMap, polarizedMomentMap_apply_eq_zero_of_ne hP hb h]

theorem inner_apply_eq_zero_of_ne {n : ℕ} {π : Fin n → V →L[ℝ] V} (hb : P.IrreducibleDecomposition n π) (β β' : Fin n) (v w : V)
    (h : β ≠ β') : innerₗ V (π β v) (π β' w) = 0 := by
  show ⟪π β v, π β' w⟫ = 0
  exact inner_proj_proj_eq_zero_of_ne (fun β => (hb.isEquivariantProjection β).2.1) (fun β => (hb.isEquivariantProjection β).1) hb.sum_eq_one h v w

theorem scaledMomentMap_weighted_eq_sqrt_smul (hP : P.IsQuaternionicUnitary) {n : ℕ} {π : Fin n → V →L[ℝ] V} (hb : P.IrreducibleDecomposition n π) (c : Fin n → ℝ)
    (hc : ∀ β, 0 ≤ c β) (v : V) :
    P.scaledMomentMap 1 ((∑ β, c β • π β) v) v = P.scaledMomentMap 1 (∑ β, √(c β) • π β v) (∑ β, √(c β) • π β v) ∧
    ⟪(∑ β, c β • π β) v, v⟫ = ‖∑ β, √(c β) • π β v‖ ^ 2 := by
  constructor
  · rw [sum_smul_apply, ← scaledMomentTerm_eq_scaledMomentMap, ← scaledMomentTerm_eq_scaledMomentMap,
      bilinear_sum_smul_self_eq_sum_smul_of_sum_eq_one hb.sum_eq_one (momentMapBilinear P 1) (fun β β' v w h => momentMapBilinear_apply_eq_zero_of_ne hP hb 1 β β' v w h),
      bilinear_sum_sqrt_smul_eq_sum_smul (momentMapBilinear P 1) (fun β β' v w h => momentMapBilinear_apply_eq_zero_of_ne hP hb 1 β β' v w h) c hc]
  · have h1 := bilinear_sum_smul_self_eq_sum_smul_of_sum_eq_one hb.sum_eq_one (innerₗ V) (fun β β' v w h => inner_apply_eq_zero_of_ne hb β β' v w h) c v
    have h2 := bilinear_sum_sqrt_smul_eq_sum_smul (innerₗ V) (fun β β' v w h => inner_apply_eq_zero_of_ne hb β β' v w h) c hc v
    rw [sum_smul_apply, ← real_inner_self_eq_norm_sq]
    exact h1.trans h2.symm

theorem couplingScale_one (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.couplingScale 1 ξ = ξ := by
  ext α; simp [InfinitesimalGaugeAlgebra.couplingScale_apply]

theorem sq_norm_scaledMomentMap_one (u : V) : ‖P.scaledMomentMap 1 u u‖ ^ 2 = P.weightedMomentMapNormSq 1 u := by
  rw [QuaternionicRepresentation.weightedMomentMapNormSq_eq_sum_inner, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [QuaternionicRepresentation.scaledMomentMap, couplingScale_one, QuaternionicRepresentation.momentMap]

end MonopoleEquations.BlockMomentMapCoercivity
