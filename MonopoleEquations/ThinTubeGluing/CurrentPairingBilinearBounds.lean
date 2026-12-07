import MonopoleEquations.ThinTubeGluing.NormalizedModelSolutions
import MonopoleEquations.ThinTubeGluing.GaugeEquivariantOperators
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace CurrentPairingInequality
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem exists_norm_le_mul_norm_of_bilinear {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (f : X → Y → Z) (hc : Continuous fun p : X × Y => f p.1 p.2)
    (h1 : ∀ (s : ℝ) x y, f (s • x) y = s • f x y) (h2 : ∀ (s : ℝ) x y, f x (s • y) = s • f x y) :
    ∃ C, 0 ≤ C ∧ ∀ x y, ‖f x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : X) 1).prod
    (isCompact_closedBall (0 : Y) 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x y => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · have : f 0 y = 0 := by simpa using h1 0 0 y
    simp [this]
  rcases eq_or_ne y 0 with rfl | hy
  · have : f x 0 = 0 := by simpa using h2 0 x 0
    simp [this]
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hm : (‖x‖⁻¹ • x, ‖y‖⁻¹ • y) ∈ closedBall (0 : X) 1 ×ˢ closedBall (0 : Y) 1 := by
    constructor <;> simp [norm_smul, inv_mul_cancel₀ hx'.ne', inv_mul_cancel₀ hy'.ne']
  have hb := hC _ hm
  have e : f (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) = (‖x‖⁻¹ * ‖y‖⁻¹) • f x y := by rw [h1, h2, smul_smul]
  simp only at hb
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hb
  calc ‖f x y‖ = (‖x‖ * ‖y‖) * (‖x‖⁻¹ * ‖y‖⁻¹ * ‖f x y‖) := by field_simp
    _ ≤ (‖x‖ * ‖y‖) * max C 0 := by gcongr; exact hb.trans (le_max_left _ _)
    _ = max C 0 * ‖x‖ * ‖y‖ := by ring

theorem piLp_ext {W : Type} [NormedAddCommGroup W] {ι : Type} [Fintype ι] {u w : PiLp 2 (fun _ : ι => W)}
    (h : ∀ i, u i = w i) : u = w := (WithLp.ext_iff 2).2 (funext h)

theorem exists_norm_scaledMomentMap_le : ∃ C, 0 ≤ C ∧ ∀ v w : MatterSpace, ‖bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v w‖ ≤ C * ‖v‖ * ‖w‖ :=
  exists_norm_le_mul_norm_of_bilinear (fun v w => bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v w) (by unfold QuaternionicRepresentation.scaledMomentMap; fun_prop)
    (fun s v w => piLp_ext fun a => by simp [QuaternionicRepresentation.scaledMomentMap]) (fun s v w => piLp_ext fun a => by simp [QuaternionicRepresentation.scaledMomentMap])

theorem exists_norm_selfDualPart_bracket_le : ∃ C, 0 ≤ C ∧ ∀ a b : CotangentTensor RankTwoGaugeAlgebra,
    ‖selfDualComponents RankTwoGaugeAlgebra (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (a i) (b j))‖ ≤ C * ‖a‖ * ‖b‖ :=
  exists_norm_le_mul_norm_of_bilinear (fun a b : CotangentTensor RankTwoGaugeAlgebra => selfDualComponents RankTwoGaugeAlgebra (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (a i) (b j)))
    (by fun_prop)
    (fun s a b => by rw [← map_smul]; congr 1; exact piLp_ext fun i => piLp_ext fun j => by simp)
    (fun s a b => by rw [← map_smul]; congr 1; exact piLp_ext fun i => piLp_ext fun j => by simp)

theorem exists_norm_sum_symbol_infinitesimalAction_le : ∃ C, 0 ≤ C ∧ ∀ (a : CotangentTensor RankTwoGaugeAlgebra) (φ : MatterSpace),
    ‖∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) φ)‖ ≤ C * ‖a‖ * ‖φ‖ :=
  exists_norm_le_mul_norm_of_bilinear (fun (a : CotangentTensor RankTwoGaugeAlgebra) (φ : MatterSpace) => ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) φ)) (by fun_prop)
    (fun s a b => by simp [Finset.smul_sum]) (fun s a b => by simp [Finset.smul_sum])

theorem exists_norm_sum_codiffSelfDualSymbol_bracket_le : ∃ C, 0 ≤ C ∧ ∀ a b : CotangentTensor RankTwoGaugeAlgebra,
    ‖∑ i, codiffSelfDualSymbol RankTwoGaugeAlgebra i (WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (a i) (b j))‖ ≤ C * ‖a‖ * ‖b‖ :=
  exists_norm_le_mul_norm_of_bilinear (fun a b : CotangentTensor RankTwoGaugeAlgebra => ∑ i, codiffSelfDualSymbol RankTwoGaugeAlgebra i (WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (a i) (b j))) (by fun_prop)
    (fun s a b => by
      simp only [Finset.smul_sum, ← map_smul]; congr 1; ext i; congr 1; exact piLp_ext fun j => by simp)
    (fun s a b => by
      simp only [Finset.smul_sum, ← map_smul]; congr 1; ext i; congr 1; exact piLp_ext fun j => by simp)

end CurrentPairingInequality
end MonopoleEquations
