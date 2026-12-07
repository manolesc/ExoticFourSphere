import MonopoleEquations.ThinTubeGluing.EquivariantGaugeTrivialFar
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace EquivariantGaugeLimit

theorem fieldGaugeTransform_sub_perturbation_properties [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact CoverCoordinateDeckProperties] {y : Fin 4 → ℝ} {δ R θ : ℝ} {z : ℂ → FieldSpace}
    {N₀ : RealFourSpace → MatterSpace → EquationSpace} {L : DeckLattice} {ρ : ℝ} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace} {c v : RealFourSpace → FieldSpace}
    (hR : 0 ≤ R) (hyY : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2)) (hRef : IsExactZeroNearModel y δ R θ z N₀ L ρ e N c)
    (hPP : IsUnitaryPerturbedZero y δ R L ρ e N c v) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) (hg : IsEquivariantGaugeTrivialFar L ρ (typeIsotropy y) (R + 2) g) :
    ContDiffOn ℝ ∞ (fieldGaugeTransform e g (c + v) - c) (tube ρ) ∧ IsDeckEquivariantField L ρ (typeIsotropy y) (fieldGaugeTransform e g (c + v) - c) ∧
    (∀ x ∈ tube ρ, R + 2 ≤ threeHalvesRadius x → ∀ j, iteratedFDeriv ℝ j (fieldGaugeTransform e g (c + v) - c) x = iteratedFDeriv ℝ j v x) ∧
    IsUnitaryPerturbedZero y δ R L ρ e N c (fieldGaugeTransform e g (c + v) - c) ∧
    (∀ g', IsSmoothUnitaryOn g' (tube ρ) → EqOn (fieldGaugeTransform e g' (fieldGaugeTransform e g (c + v))) (fieldGaugeTransform e (fun x => g' x * g x) (c + v)) (tube ρ)) ∧
    EqOn (fieldGaugeTransform e (fun _ => 1) (c + v)) (c + v) (tube ρ) := by
  obtain ⟨-, -, -, hsRc, -, -, -, -, -, -, hTT, -, -, -, -, -, hGam⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have hUo : IsOpen (tube ρ) := (hTT ρ).1
  have hcv : ContDiffOn ℝ ∞ (c + v) (tube ρ) := hPP.solvesOn_add.1
  have hc : ContDiffOn ℝ ∞ c (tube ρ) := hRef.solvesOn.1
  have hv : ContDiffOn ℝ ∞ v (tube ρ) := by simpa using hcv.sub hc
  obtain ⟨-, -, -, -, -, hG⟩ := (Fact.out : DeformationOperatorCalculus).2 e (tube ρ) N (c + v) hRef.frame_isSmoothOn hRef.isTubeBackground.contDiffOn_rhs hcv hRef.isTubeBackground.map_groupAction
  obtain ⟨hsm, hsol, -, hcomp, hconst, -⟩ := hG g hg.isSmoothUnitaryOn
  have h1 : EqOn (fieldGaugeTransform e (fun _ => 1) (c + v)) (c + v) (tube ρ) := (hconst 1 hGam.2.1).2
  obtain ⟨-, hE⟩ := (Fact.out : DeformationOperatorDeckEquivariance) L ρ e N hRef.isTubeBackground
  obtain ⟨-, -, -, -, -, -, -, -, hEg⟩ := hE (typeIsotropy y) hyY (c + v) hcv (isDeckEquivariantField_add hRef.isDeckEquivariantField hPP.isDeckEquivariantField)
  have hEX : IsDeckEquivariantField L ρ (typeIsotropy y) (fieldGaugeTransform e g (c + v) - c) := isDeckEquivariantField_sub (hEg (typeIsotropy y) hyY g (isDeckGaugeIntertwiner_of_isEquivariantGaugeTrivialFar hg)).1 hRef.isDeckEquivariantField
  have hO : IsOpen {x | x ∈ tube ρ ∧ R + 2 < threeHalvesRadius x} := hUo.inter (isOpen_lt continuous_const hsRc)
  have hvO : EqOn (fieldGaugeTransform e g (c + v) - c) v {x | x ∈ tube ρ ∧ R + 2 < threeHalvesRadius x} := by
    intro x hx
    have hg1 : g =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hO.mem_nhds hx] with w hw
      exact hg.eq_one_of_le_threeHalvesRadius w hw.1 hw.2.le
    simp only [Pi.sub_apply]
    rw [fieldGaugeTransform_congr_of_eventuallyEq e g _ _ x hg1, h1 hx.1]
    simp
  have hjet : ∀ x ∈ tube ρ, R + 2 ≤ threeHalvesRadius x → ∀ j,
      iteratedFDeriv ℝ j (fieldGaugeTransform e g (c + v) - c) x = iteratedFDeriv ℝ j v x :=
    fun x hx hxR j => iteratedFDeriv_eq_of_eqOn_of_mem_closure (tube ρ) _ hUo hO (fun w hw => hw.1) _ _ (hsm.sub hc) hv hvO x hx
      (mem_closure_setOf_mem_tube_lt_threeHalvesRadius ρ (R + 2) x hx (by linarith) hxR) j
  have hcv' : c + (fieldGaugeTransform e g (c + v) - c) = fieldGaugeTransform e g (c + v) := by funext x; simp
  refine ⟨hsm.sub hc, hEX, hjet, ⟨by rw [hcv']; exact hsol hPP.solvesOn_add, hEX, fun x hx1 hx2 => ?_⟩,
    fun g' hg' => hcomp g' hg', h1⟩
  have hxT : x ∈ tube ρ := show threeHalvesRadius x < ρ by linarith [hRef.add_six_lt_radius]
  have := congrArg (fun m => m (fun _ => (0:RealFourSpace))) (hjet x hxT hx1 0)
  simp only [iteratedFDeriv_zero_apply] at this
  simp only [Pi.add_apply, this]
  exact hPP.isUnitaryGauge_add x hx1 hx2

theorem contDiffOn_potentialPart {U : Set RealFourSpace} {w : RealFourSpace → FieldSpace} (hw : ContDiffOn ℝ ∞ w U) : ContDiffOn ℝ ∞ (potentialPart w) U :=
  (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hw

theorem contDiffOn_spinorPart {U : Set RealFourSpace} {w : RealFourSpace → FieldSpace} (hw : ContDiffOn ℝ ∞ w U) : ContDiffOn ℝ ∞ (spinorPart w) U :=
  (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hw

theorem exists_norm_sq_le_mul_mixedIntegralJetNormSq [Fact FlatPointwiseJetBound] [Fact LocalJetEstimates] [Fact EquivariantJetBoxComparison] [Fact DeformationOperatorDeckEquivariance] [Fact CoverCoordinateDeckProperties]
    {y : Fin 4 → ℝ} {δ R θ : ℝ} {z : ℂ → FieldSpace}
    {N₀ : RealFourSpace → MatterSpace → EquationSpace} {L : DeckLattice} {ρ : ℝ} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace} {c : RealFourSpace → FieldSpace}
    (hθ : θ ≤ 1 / 10) (hyY : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2)) (hRef : IsExactZeroNearModel y δ R θ z N₀ L ρ e N c)
    (r : ℝ) (hr : r < R + 3) :
    ∃ C, 0 ≤ C ∧ ∀ w : RealFourSpace → FieldSpace, ContDiffOn ℝ ∞ w (tube ρ) → IsDeckEquivariantField L ρ (typeIsotropy y) w → ∀ x ∈ tube r,
      ‖w x‖ ^ 2 ≤ C * mixedIntegralJetNormSq (box 1 (R + 3)) 8 w := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hbox, -, -, -, hLatt, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have hNest : CompactNesting (box (1 / 2) r) (box 1 (R + 3)) (tube (R + 4)) :=
    (hbox (1 / 2) r).2.2 1 (R + 3) (R + 4) (by norm_num) hr (by linarith)
  have hsubU : tube (R + 4) ⊆ tube ρ := fun x hx => show threeHalvesRadius x < ρ from lt_trans hx (by linarith [hRef.add_six_lt_radius])
  obtain ⟨C1, hC1⟩ := (Fact.out : FlatPointwiseJetBound) (CotangentTensor GaugeAlgebra) (box (1 / 2) r) (box 1 (R + 3)) (tube (R + 4)) 0 hNest
  obtain ⟨C2, hC2⟩ := (Fact.out : FlatPointwiseJetBound) MatterSpace (box (1 / 2) r) (box 1 (R + 3)) (tube (R + 4)) 0 hNest
  have hmono : ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      (f : RealFourSpace → W), ContDiffOn ℝ ∞ f (tube (R + 4)) → ∀ k m,
      integralJetNormSq (box 1 (R + 3)) k f ≤ integralJetNormSq (box 1 (R + 3)) (k + m) f := by
    intro W _ _ _ f hf k m
    induction m with
    | zero => simp
    | succ m ih =>
      exact ih.trans (((Fact.out : LocalJetEstimates) W W W (box 1 (R + 3)) (tube (R + 4)) (k + m) hNest.isCompact_outer
        hNest.isOpen hNest.subset_open).2.2.2.2 f f hf hf).2.2.2.2
  refine ⟨max C1 0 + max C2 0, by positivity, fun w hw hEX x hx => ?_⟩
  obtain ⟨-, hE⟩ := (Fact.out : DeformationOperatorDeckEquivariance) L ρ e N hRef.isTubeBackground
  obtain ⟨-, -, -, -, -, -, hEv, -⟩ := hE (typeIsotropy y) hyY c hRef.solvesOn.1 hRef.isDeckEquivariantField
  have hDI := (hEv w hw hEX).1
  have hper := (Fact.out : EquivariantJetBoxComparison) ℝ L ρ (ContinuousLinearMap.id ℝ ℝ) (fun _ => 0) (fun _ => by simp)
    contDiffOn_const (fun _ _ => by simp) 0
  have hxρ : x ∈ tube ρ := hsubU (show threeHalvesRadius x < R + 4 from lt_trans hx (by linarith))
  obtain ⟨y', hy'c, hy's, hy'u⟩ := hper.2.2.2 _ hDI x hxρ
  obtain ⟨-, -, -, -, -, -, -, -, -, hcell⟩ := hLatt L
  have hm : L.mesh ≤ 1 / 2 := by linarith [hRef.isCloseToModel.mesh_le]
  have hy'box : y' ∈ box (1 / 2) r :=
    ⟨(hcell y' hy'c).1.trans hm, (hcell y' hy'c).2.trans hm, by rw [hy's]; exact (show threeHalvesRadius x < r from hx).le⟩
  have e1 : ‖w x‖ ^ 2 = ‖potentialPart w y'‖ ^ 2 + ‖spinorPart w y'‖ ^ 2 := by
    rw [← hy'u]; exact WithLp.prod_norm_sq_eq_of_L2 (w y')
  have hA4 := integralJetNormSq_nonneg (box 1 (R + 3)) 4 (potentialPart w)
  have hA8 := integralJetNormSq_nonneg (box 1 (R + 3)) 8 (potentialPart w)
  have hB9 := integralJetNormSq_nonneg (box 1 (R + 3)) 9 (spinorPart w)
  have j1 : ‖potentialPart w y'‖ ^ 2 ≤ max C1 0 * integralJetNormSq (box 1 (R + 3)) 8 (potentialPart w) := by
    rw [← jetNormSq_zero]
    refine (hC1 (potentialPart w) ((contDiffOn_potentialPart hw).mono hsubU) y' hy'box).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_max_left C1 0) hA4).trans ?_
    exact mul_le_mul_of_nonneg_left (hmono _ (potentialPart w) ((contDiffOn_potentialPart hw).mono hsubU) 4 4) (le_max_right _ _)
  have j2 : ‖spinorPart w y'‖ ^ 2 ≤ max C2 0 * integralJetNormSq (box 1 (R + 3)) 9 (spinorPart w) := by
    rw [← jetNormSq_zero]
    refine (hC2 (spinorPart w) ((contDiffOn_spinorPart hw).mono hsubU) y' hy'box).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_max_left C2 0) (integralJetNormSq_nonneg _ _ _)).trans ?_
    exact mul_le_mul_of_nonneg_left (hmono _ (spinorPart w) ((contDiffOn_spinorPart hw).mono hsubU) 4 5) (le_max_right _ _)
  rw [e1]
  unfold mixedIntegralJetNormSq
  have := le_max_right C1 0
  have := le_max_right C2 0
  nlinarith

end EquivariantGaugeLimit
end MonopoleEquations
