import MonopoleEquations.ThinTubeGluing.ModelSolutionData
import MonopoleEquations.ThinTubeGluing.JetNormCompositionEstimate
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TruncatedGaugeCorrection

structure SeedSliceProperties (y : Fin 4 → ℝ) (δ₁ K : ℝ) (Ze : RealFourSpace × MatterSpace → GaugeAlgebra) : Prop where
  contDiffOn_rotatingSeed : ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0}
  typeIsotropy_mem_unitary : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2)
  isUnitaryGauge_iff : ∀ δ x v, IsUnitaryGaugeOfType y δ x v ↔ v - rotatingSeedOfType y x ∈ seedSlice y x ∧ ‖v - rotatingSeedOfType y x‖ < δ
  rotatingSeed_eq_deck_transform : ∀ (L : DeckLattice) x, planeComplexCoord x ≠ 0 → rotatingSeedOfType y x = bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle (typeIsotropy y)) (rotatingSeedOfType y (L.screwMotion x)) ∧
    rotatingSeedOfType y x = rotatingSeedOfType y (L.translation x)
  mem_ineffectiveKernel_of_isUnitaryGauge : ∀ x v g, g ∈ unitary (GaugeAmbientAlgebra 2 2) → IsUnitaryGaugeOfType y δ₁ x v → IsUnitaryGaugeOfType y δ₁ x (bifundamentalDoubletFirstRep.groupAction g v) → g ∈ ineffectiveKernel
  contDiffOn_sliceCorrection : ContDiffOn ℝ ∞ Ze ({x | planeComplexCoord x ≠ 0} ×ˢ ball 0 δ₁)
  sliceCorrection_mem_seedSlice_unique : ∀ x w, planeComplexCoord x ≠ 0 → ‖w‖ < δ₁ →
    bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Ze (x, w))) (rotatingSeedOfType y x + w) - rotatingSeedOfType y x ∈ seedSlice y x ∧
      ‖bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Ze (x, w))) (rotatingSeedOfType y x + w) - rotatingSeedOfType y x‖ ≤ K * ‖w‖ ∧ ‖Ze (x, w)‖ ≤ K * ‖w‖ ∧
      ∀ η : GaugeAlgebra, ‖η‖ ≤ K * δ₁ → bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd η) (rotatingSeedOfType y x + w) - rotatingSeedOfType y x ∈ seedSlice y x → η = Ze (x, w)

theorem exists_uniformSliceRadius_bound [Fact RotatingSeedSliceProperties] : ∃ δ₁ > 0, ∃ K > 0, ∀ y ∈ positiveClassTypes, ∃ Ze, SeedSliceProperties y δ₁ K Ze := by
  obtain ⟨δ₁, hδ₁, K, hK, h⟩ := (Fact.out : RotatingSeedSliceProperties)
  refine ⟨δ₁, hδ₁, K, hK, fun y hy => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, _, Xi, Ze, _, h8, h9⟩ := h y hy
  exact ⟨Ze, h1, h2, h3, h4, h5, h8, fun x w hx hw => by
    obtain ⟨_, a, b, c, d⟩ := h9 x w hx hw
    exact ⟨a, b, c, d⟩⟩

def farZoneThreshold (δ₁ K : ℝ) : ℝ := min (δ₁ / 2) (1 / 4) / (K + 1)

theorem farZoneThreshold_pos {δ₁ K : ℝ} (h : 0 < δ₁) (hK : 0 < K) : 0 < farZoneThreshold δ₁ K := by
  unfold farZoneThreshold; exact div_pos (lt_min (by linarith) (by norm_num)) (by linarith)

theorem mul_farZoneThreshold_le {δ₁ K : ℝ} (h : 0 < δ₁) (hK : 0 < K) : K * farZoneThreshold δ₁ K ≤ min (δ₁ / 2) (1 / 4) := by
  unfold farZoneThreshold
  have hm : 0 ≤ min (δ₁ / 2) (1 / 4) := le_min (by linarith) (by norm_num)
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

theorem farZoneThreshold_le {δ₁ K : ℝ} (h : 0 < δ₁) (hK : 0 < K) : farZoneThreshold δ₁ K ≤ min (δ₁ / 2) (1 / 4) := by
  unfold farZoneThreshold
  have hm : 0 ≤ min (δ₁ / 2) (1 / 4) := le_min (by linarith) (by norm_num)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem deckLattice_area_pos_mesh_pos_deckTransform [Fact CoverCoordinateDeckProperties] (L : DeckLattice) : 0 < L.area ∧ 0 < L.mesh ∧ (∀ x, L.deckTransform 0 0 x = x) ∧
    (∀ a b a' b' x, L.deckTransform a b (L.deckTransform a' b' x) = L.deckTransform (a + a') (b + b') x) ∧
    (∀ a b x, threeHalvesRadius (L.deckTransform a b x) = threeHalvesRadius x ∧ branchedCoverMetric.volumeDensity (planeComplexCoord (L.deckTransform a b x)) = branchedCoverMetric.volumeDensity (planeComplexCoord x)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  obtain ⟨a, b, c, d, e, -⟩ := h L
  exact ⟨a, b, c, d, e⟩

theorem nonneg_of_slice [Fact CoverCoordinateDeckProperties] {y R κ L ρ e c v ξ} (h : IsBalancedSliceCorrection y R κ L ρ e c v ξ) : 0 ≤ κ := by
  refine le_trans ?_ h.normalizedIntegral_sq_le
  unfold DeckLattice.normalizedIntegral
  obtain ⟨-, hv, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  refine mul_nonneg (inv_nonneg.2 (deckLattice_area_pos_mesh_pos_deckTransform L).1.le) ?_
  exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hv x).2.le

theorem integralJetNormSq_neg {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (K : Set RealFourSpace) (k : ℕ) (f : RealFourSpace → W) :
    integralJetNormSq K k (-f) = integralJetNormSq K k f := by
  unfold integralJetNormSq jetNormSq
  congr 1; ext x
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_neg_apply, norm_neg]

end TruncatedGaugeCorrection
end MonopoleEquations
