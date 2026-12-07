import MonopoleEquations.ConnectionsAndCurvature.OrthogonalBlockBilinear
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations.OrthogonalBlockBilinear
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isSmoothSection_comp_of_commute {B : LiftedPrincipalBundle P 𝒜} (L : V →L[ℝ] V) (hq : ∀ a, L * P.quaternionMul a = P.quaternionMul a * L)
    (ha : ∀ g, L * P.groupAction g = P.groupAction g * L) {u : 𝒜.LocalFamily V} (hu : B.positiveActionCocycle.IsSmoothSection u) :
    B.positiveActionCocycle.IsSmoothSection (fun a x => L (u a x)) := by
  refine ⟨fun a => L.contDiff.comp_contDiffOn (hu.1 a), fun a b x hx => ?_⟩
  show L (u a x) = P.positiveAction (B.liftedTransition a b x) (L (u b (𝒜.transition a b x)))
  rw [hu.2 a b x hx]
  exact apply_eq_of_eq (commute_positiveAction L hq ha _) _

theorem chiralOperator_comp_of_commute (L : V →L[ℝ] V) (hq : ∀ a, L * P.quaternionMul a = P.quaternionMul a * L)
    (hρ : ∀ ξ, L * P.infinitesimalAction ξ = P.infinitesimalAction ξ * L) {e : Frame} {A : GaugePotential r s} {u : RealFourSpace → V} {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) : P.chiralOperator e A (fun y => L (u y)) x = L (P.chiralOperator e A u x) := by
  have c1 : ∀ a w, P.quaternionMul a (L w) = L (P.quaternionMul a w) := fun a w => apply_apply_comm_of_mul_comm (hq a) w
  have c2 : ∀ ξ w, P.infinitesimalAction ξ (L w) = L (P.infinitesimalAction ξ w) := fun ξ w => apply_apply_comm_of_mul_comm (hρ ξ) w
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, QuaternionicRepresentation.symbol, map_sum, map_add,
    ContinuousLinearMap.coe_add', Pi.add_apply, Frame.directionalDeriv_continuousLinearMap L hu, c1, c2]

theorem sum_smul_mul_comm {n : ℕ} (π : Fin n → V →L[ℝ] V) (c : Fin n → ℝ) (T : V →L[ℝ] V)
    (hT : ∀ β, π β * T = T * π β) : (∑ β, c β • π β) * T = T * (∑ β, c β • π β) := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hT]

end MonopoleEquations.OrthogonalBlockBilinear

namespace MonopoleEquations
open OrthogonalBlockBilinear

theorem weightedSolutionRescalesToUnweighted_holds : WeightedSolutionRescalesToUnweighted := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M E hP hb ha
  have hs := hb.sum_eq_one
  have hsym : ∀ β v w, ⟪E.blockProjection β v, w⟫ = ⟪v, E.blockProjection β w⟫ := fun β => (hb.isEquivariantProjection β).2.1
  have hid : ∀ β, E.blockProjection β * E.blockProjection β = E.blockProjection β := fun β => (hb.isEquivariantProjection β).1
  have rtq : ∀ n a, E.sqrtWeightOperator n * P.quaternionMul a = P.quaternionMul a * E.sqrtWeightOperator n := fun n a =>
    sum_smul_mul_comm E.blockProjection _ _ fun β => (hb.isEquivariantProjection β).2.2.1 a
  have rta : ∀ n g, E.sqrtWeightOperator n * P.groupAction g = P.groupAction g * E.sqrtWeightOperator n := fun n g =>
    sum_smul_mul_comm E.blockProjection _ _ fun β => (hb.isEquivariantProjection β).2.2.2 g
  have rtρ : ∀ n ξ, E.sqrtWeightOperator n * P.infinitesimalAction ξ = P.infinitesimalAction ξ * E.sqrtWeightOperator n := fun n => commute_infinitesimalAction_of_commute_groupAction hP _ (rta n)
  have hwt : ∀ n v, E.weightOperator n v = ∑ β, E.blockWeight n β • E.blockProjection β v := fun n v => sum_smul_apply _ _ v
  have hrt : ∀ n v, E.sqrtWeightOperator n v = ∑ β, √(E.blockWeight n β) • E.blockProjection β v := fun n v => sum_smul_apply _ _ v
  have key1 : ∀ n τ v, P.scaledMomentMap τ (E.weightOperator n v) v = ∑ β, E.blockWeight n β • P.scaledMomentMap τ (E.blockProjection β v) (E.blockProjection β v) :=
    fun n τ v => by
      rw [hwt, ← polarizedMomentMapBilin_apply, bilin_sum_smul_left hs (polarizedMomentMapBilin P τ) (polarizedMomentMapBilin_blocks_eq_zero_of_ne hP hb τ)]; rfl
  have key2 : ∀ n τ v, P.scaledMomentMap τ (E.sqrtWeightOperator n v) (E.sqrtWeightOperator n v) =
      ∑ β, E.blockWeight n β • P.scaledMomentMap τ (E.blockProjection β v) (E.blockProjection β v) := fun n τ v => by
    rw [hrt, ← polarizedMomentMapBilin_apply, bilin_sum_sqrt_smul_sum_sqrt_smul (polarizedMomentMapBilin P τ) (polarizedMomentMapBilin_blocks_eq_zero_of_ne hP hb τ) _ (ha n)]; rfl
  have key : ∀ n τ v, P.scaledMomentMap τ (E.weightOperator n v) v = P.scaledMomentMap τ (E.sqrtWeightOperator n v) (E.sqrtWeightOperator n v) := fun n τ v => by
    rw [key1, key2]
  have plain_wt : ∀ n v, (BlockWeightedExtension.unweighted E.blockProjection).weightOperator n v = v := fun n v => by
    show (∑ β, (1 : ℝ) • E.blockProjection β) v = v
    rw [sum_smul_apply]; exact sum_one_smul_apply_eq_self hs v
  refine ⟨fun β β' h => mul_eq_zero_of_ne hsym hid hs h, fun n τ v => ⟨key n τ v, ?_, key1 n τ v⟩,
    fun β u hu => ⟨isSmoothSection_comp_of_commute _ (hb.isEquivariantProjection β).2.2.1 (hb.isEquivariantProjection β).2.2.2 hu, fun A a x hx =>
      chiralOperator_comp_of_commute _ (hb.isEquivariantProjection β).2.2.1 (commute_infinitesimalAction_of_commute_groupAction hP _ (hb.isEquivariantProjection β).2.2.2) ((M.frame_isSmoothOn a).differentiableAt (hu.1 a) hx)⟩,
    ?_, ?_, ?_⟩
  · have e1 : ⟪E.weightOperator n v, v⟫ = ∑ β, E.blockWeight n β • innerₗ V (E.blockProjection β v) (E.blockProjection β v) := by
      rw [hwt]; exact bilin_sum_smul_left hs (innerₗ V) (fun β β' v w h => inner_blocks_eq_zero_of_ne hb β β' v w h) _ v
    have e2 : ‖E.sqrtWeightOperator n v‖ ^ 2 = ∑ β, E.blockWeight n β • innerₗ V (E.blockProjection β v) (E.blockProjection β v) := by
      rw [← real_inner_self_eq_norm_sq, hrt]
      exact bilin_sum_sqrt_smul_sum_sqrt_smul (innerₗ V) (fun β β' v w h => inner_blocks_eq_zero_of_ne hb β β' v w h) _ (ha n) v
    rw [e1, e2]
  · intro τ η c hc
    have hsec := isSmoothSection_comp_of_commute (B := B) _ (rtq (E.blockSqNorms M c)) (rta (E.blockSqNorms M c)) hc.isSmoothConfiguration.isSmoothSection
    refine ⟨⟨hc.isSmoothConfiguration.isConnection, hsec⟩, fun a => ⟨hc.isSmoothConfiguration.isConnection.smooth a, hsec.1 a, fun x hx => ?_, fun x hx => ?_⟩⟩
    · have := hc.curvature_eq a hx
      show selfDualFieldStrength (M.frame a) (c.potential a) x - P.scaledMomentMap τ (E.sqrtWeightOperator _ (c.matterField a x)) (E.sqrtWeightOperator _ (c.matterField a x)) = η a x
      rw [← key]; exact this
    · show P.chiralOperator (M.frame a) (c.potential a) (fun y => E.sqrtWeightOperator (E.blockSqNorms M c) (c.matterField a y)) x = 0
      rw [chiralOperator_comp_of_commute _ (rtq _) (rtρ _) ((M.frame_isSmoothOn a).differentiableAt (hc.isSmoothConfiguration.isSmoothSection.1 a) hx), hc.chiralOperator_eq_zero a x hx,
        map_zero]
  · intro τ η c hcfg hD hκ hsol
    refine ⟨hcfg, ?_, hD, hκ⟩
    intro a x hx
    have := (hsol.isSolutionOn a).curvatureResidual_eq x hx
    show selfDualFieldStrength (M.frame a) (c.potential a) x - P.scaledMomentMap τ (E.weightOperator _ (c.matterField a x)) (c.matterField a x) = η a x
    rw [key]; exact this
  · intro τ η c
    constructor
    · intro hc
      refine ⟨hc.isSmoothConfiguration, fun a => ⟨hc.isSmoothConfiguration.isConnection.smooth a, hc.isSmoothConfiguration.isSmoothSection.1 a, fun x hx => ?_,
        fun x hx => hc.chiralOperator_eq_zero a x hx⟩⟩
      have := hc.curvature_eq a hx
      change selfDualFieldStrength (M.frame a) (c.potential a) x - P.scaledMomentMap τ ((BlockWeightedExtension.unweighted E.blockProjection).weightOperator _ (c.matterField a x)) (c.matterField a x) = η a x
        at this
      rw [plain_wt] at this; exact this
    · intro hc
      refine ⟨hc.isSmoothConfiguration, ?_, fun a x hx => (hc.isSolutionOn a).chiralOperator_eq_zero x hx, funext fun j => Fin.elim0 j⟩
      intro a x hx
      have := (hc.isSolutionOn a).curvatureResidual_eq x hx
      show selfDualFieldStrength (M.frame a) (c.potential a) x - P.scaledMomentMap τ ((BlockWeightedExtension.unweighted E.blockProjection).weightOperator _ (c.matterField a x)) (c.matterField a x) = η a x
      rw [plain_wt]; exact this

instance instFactWeightedSolutionRescalesToUnweighted : Fact WeightedSolutionRescalesToUnweighted := ⟨weightedSolutionRescalesToUnweighted_holds⟩

end MonopoleEquations
