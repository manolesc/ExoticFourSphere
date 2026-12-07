import MonopoleEquations.ThinTubeGluing.IteratedDerivativePartBounds
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeModelComparison

theorem continuousOn_jetNormSq {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : RealFourSpace → W} {U : Set RealFourSpace}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (k : ℕ) : ContinuousOn (jetNormSq k g) U := by
  unfold jetNormSq
  refine continuousOn_finsetSum _ fun j _ => ?_
  have h1 := hg.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top) hU.uniqueDiffOn
  exact ((h1.congr fun x hx => (iteratedFDerivWithin_of_isOpen j hU hx).symm).norm).pow 2

theorem jetNormSq_nonneg {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (g : RealFourSpace → W) (k : ℕ) (x : RealFourSpace) :
    0 ≤ jetNormSq k g x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem jetNormSq_mono {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (g : RealFourSpace → W) {k k' : ℕ} (hk : k ≤ k')
    (x : RealFourSpace) : jetNormSq k g x ≤ jetNormSq k' g x := by
  unfold jetNormSq
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk)) fun _ _ _ => sq_nonneg _

theorem integralJetNormSq_nonneg {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (K : Set RealFourSpace) (k : ℕ) (g : RealFourSpace → W) :
    0 ≤ integralJetNormSq K k g := integral_nonneg fun x => jetNormSq_nonneg g k x

theorem integralJetNormSq_le_of_le {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : RealFourSpace → W} {K U : Set RealFourSpace}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hg : ContDiffOn ℝ ∞ g U) {k k' : ℕ} (hk : k ≤ k') :
    integralJetNormSq K k g ≤ integralJetNormSq K k' g := by
  have hi : IntegrableOn (jetNormSq k' g) K := ((continuousOn_jetNormSq hU hg k').mono hKU).integrableOn_compact hK
  exact integral_mono_of_nonneg (Eventually.of_forall fun x => jetNormSq_nonneg g k x) hi
    (Eventually.of_forall fun x => jetNormSq_mono g hk x)

theorem jetNormSq_zero_apply {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (g : RealFourSpace → W) (x : RealFourSpace) :
    jetNormSq 0 g x = ‖g x‖ ^ 2 := by
  simp [jetNormSq, norm_iteratedFDeriv_zero]

theorem exists_sq_norm_le_mixedIntegralJetNormSq [Fact FlatPointwiseJetBound] [Fact EquivariantJetBoxComparison] [Fact DeformationOperatorDeckEquivariance] [Fact CoverCoordinateDeckProperties] [Fact LocalJetEstimates] (R : ℝ) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (L : DeckLattice) (ρ : ℝ) (e : Frame) (N : RealFourSpace → MatterSpace → EquationSpace) (h : GaugeAmbientAlgebra 2 2) (f : RealFourSpace → FieldSpace),
      IsTubeBackground L ρ e N → h ∈ unitary (GaugeAmbientAlgebra 2 2) → R + 4 < ρ → L.mesh ≤ 1 / 10 → ContDiffOn ℝ ∞ f (tube ρ) →
      IsDeckEquivariantField L ρ h f → ∀ x, threeHalvesRadius x ≤ R + 5 / 2 → ‖f x‖ ^ 2 ≤ Cs * DeckPeriodicTubeSolutions.mixedIntegralJetNormSq (box 1 (R + 3)) 8 f := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -, -, -, h15, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have hN : CompactNesting (box (1 / 2) (R + 5 / 2)) (box 1 (R + 3)) (tube (R + 4)) :=
    (h12 (1 / 2) (R + 5 / 2)).2.2 1 (R + 3) (R + 4) (by norm_num) (by linarith) (by linarith)
  obtain ⟨C1, hC1⟩ := (Fact.out : FlatPointwiseJetBound) (CotangentTensor GaugeAlgebra) _ _ _ 0 hN
  obtain ⟨C2, hC2⟩ := (Fact.out : FlatPointwiseJetBound) MatterSpace _ _ _ 0 hN
  refine ⟨max C1 0 + max C2 0, by positivity, ?_⟩
  intro L ρ e N h f hBg hh hRρ hmesh hf hEq x hx
  have hUsub : tube (R + 4) ⊆ tube ρ := fun z hz => (show threeHalvesRadius z < ρ from lt_trans hz hRρ)
  have hfU := hf.mono hUsub
  have hfA : ContDiffOn ℝ ∞ (potentialPart f) (tube (R + 4)) := (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hfU
  have hfΦ : ContDiffOn ℝ ∞ (spinorPart f) (tube (R + 4)) := (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hfU
  have hD : IsDeckInvariant L ρ (fun x => ‖f x‖ ^ 2) :=
    ((((Fact.out : DeformationOperatorDeckEquivariance) L ρ e N hBg).2 h hh f hf hEq).2.2.2.2.2.2.1 f hf hEq).1
  obtain ⟨y, hyc, hys, hyv⟩ := ((Fact.out : EquivariantJetBoxComparison) ℝ L ρ (ContinuousLinearMap.id ℝ ℝ) (fun _ => 0)
    (fun _ => rfl) contDiffOn_const (fun _ _ => ⟨rfl, rfl⟩) 0).2.2.2 _ hD x
    (show threeHalvesRadius x < ρ by linarith)
  obtain ⟨hy1, hy3⟩ := (h15 L).2.2.2.2.2.2.2.2.2 y hyc
  have hyK : y ∈ box (1 / 2) (R + 5 / 2) :=
    ⟨by linarith, by linarith, by rw [hys]; exact hx⟩
  have e1 := hC1 (potentialPart f) hfA y hyK
  have e2 := hC2 (spinorPart f) hfΦ y hyK
  rw [jetNormSq_zero_apply] at e1 e2
  have hK' := isCompact_box 1 (R + 3)
  have hKU : box 1 (R + 3) ⊆ tube (R + 4) := box_subset_tube_of_lt (by linarith)
  have m1 : integralJetNormSq (box 1 (R + 3)) (0 + 4) (potentialPart f) ≤ integralJetNormSq (box 1 (R + 3)) 8 (potentialPart f) :=
    integralJetNormSq_le_of_le hK' (isOpen_tube _) hKU hfA (by norm_num)
  have m2 : integralJetNormSq (box 1 (R + 3)) (0 + 4) (spinorPart f) ≤ integralJetNormSq (box 1 (R + 3)) (8 + 1) (spinorPart f) :=
    integralJetNormSq_le_of_le hK' (isOpen_tube _) hKU hfΦ (by norm_num)
  have n1 := integralJetNormSq_nonneg (box 1 (R + 3)) (0 + 4) (potentialPart f)
  have n2 := integralJetNormSq_nonneg (box 1 (R + 3)) (0 + 4) (spinorPart f)
  have n3 := integralJetNormSq_nonneg (box 1 (R + 3)) 8 (potentialPart f)
  have n4 := integralJetNormSq_nonneg (box 1 (R + 3)) (8 + 1) (spinorPart f)
  have hsq : ‖f y‖ ^ 2 = ‖potentialPart f y‖ ^ 2 + ‖spinorPart f y‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 (f y)
  have k1 : C1 * integralJetNormSq (box 1 (R + 3)) (0 + 4) (potentialPart f) ≤ max C1 0 * integralJetNormSq (box 1 (R + 3)) 8 (potentialPart f) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) n1).trans (mul_le_mul_of_nonneg_left m1 (le_max_right _ _))
  have k2 : C2 * integralJetNormSq (box 1 (R + 3)) (0 + 4) (spinorPart f) ≤ max C2 0 * integralJetNormSq (box 1 (R + 3)) (8 + 1) (spinorPart f) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) n2).trans (mul_le_mul_of_nonneg_left m2 (le_max_right _ _))
  have hmix : DeckPeriodicTubeSolutions.mixedIntegralJetNormSq (box 1 (R + 3)) 8 f = integralJetNormSq (box 1 (R + 3)) 8 (potentialPart f) + integralJetNormSq (box 1 (R + 3)) (8 + 1) (spinorPart f) := rfl
  rw [← hyv, hsq, hmix]
  nlinarith [le_max_right C1 0, le_max_right C2 0]

end TubeModelComparison
end MonopoleEquations
