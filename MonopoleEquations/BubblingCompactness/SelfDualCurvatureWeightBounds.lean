import MonopoleEquations.BubblingCompactness.ComponentProjectionEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalCurvatureEstimates

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {ι : Type} {F : FramedScaleFamily ι}
  {Lp : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V} {Lm : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V}
  {Gp : GaugeAmbientAlgebra r s → DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V} {Sp : Fin 4 × Fin 4 → DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V}
  {Sneg : Fin 4 × Fin 4 → DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V}
  {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {κ : ℝ} {B' : ι → B.EquivalentOffFinite} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords}
  {a : Fin 𝒜.numCharts}

theorem abs_apply_le_one_of_norm_le_one {N : ℕ} {γ : StandardInnerSpace N} (h : ‖γ‖ ≤ 1) (i : Fin N) : |γ i| ≤ 1 :=
  (PiLp.norm_apply_le γ i).trans h

theorem integral_eq_of_frame_eq (G G' : OrthonormalFrameMetric 𝒜) (h : G.frame = G'.frame) (f : 𝒜.LocalFamily ℝ) : G.integral f = G'.integral f := by
  unfold OrthonormalFrameMetric.integral OrthonormalFrameMetric.frameVolumeMeasure
  rw [h]

theorem frameGeometry_frame (M : CompatibleMetric B) : M.frameGeometry.frame = M.frame := rfl
theorem ofSameSpinTransitions_frame {B' : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B') : (M.ofSameSpinTransitions h).frame = M.frame := rfl

theorem integral_ofSameSpinTransitions {B' : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B') (f : 𝒜.LocalFamily ℝ) :
    (M.ofSameSpinTransitions h).frameGeometry.integral f = M.frameGeometry.integral f :=
  integral_eq_of_frame_eq _ _ ((frameGeometry_frame _).trans ((ofSameSpinTransitions_frame M h).trans (frameGeometry_frame M).symm)) f

theorem matterField_eq_fst_wordValue_field (M : CompatibleMetric B) (m : ℝ) (c : Configuration 𝒜 r s V) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    c.matterField a x = orthogonalSumFst _ _ (M.wordValue m c .field a x) := rfl

theorem selfDualFieldStrength_eq_of_isSolution {M : ℝ → CompatibleMetric B} {τ : ℝ → GaugeFactor r s → ℝ} {η : ℝ → 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))}
    {z : StabilizedConfiguration 𝒜 r s V p.numWords} (h : z.IsSolution M τ η) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (i : Fin 3) :
    selfDualFieldStrength ((M z.time).frame a) (z.configuration.potential a) x i = P.scaledMomentMap (τ z.time)
      ((∑ β, p.extension.blockWeight (p.extension.blockSqNorms (M z.time) z.configuration) β • p.extension.blockProjection β) (z.configuration.matterField a x)) (z.configuration.matterField a x) i +
      (η z.time a x i + selfDualComponentProjection r s V i (p.wordCombination (M z.time) z.configuration z.curvatureParameter a x)) := by
  have := congrArg (fun v : SelfDualTensor (InfinitesimalGaugeAlgebra r s) => v i) (h.curvature_eq a x hx)
  simp only [BlockWeightedExtension.selfDualCurvatureMinusMoment, BlockWeightedExtension.weightOperator, PiLp.sub_apply, PiLp.add_apply, sub_eq_iff_eq_add'] at this
  rw [selfDualComponentProjection_apply]
  exact this

theorem hasWeight_wordCombination [Fact HasWeightLinearityRules] [Fact HasWeightMonotoneAndBoundedSections] [Fact HasWeightBilinearRule]
    (h1 : ∀ n d x t, F.jetBound n d x t → 1 ≤ t) (hF : UniformlyBoundedFrames ⊤ F.domain F.frame)
    (hA : ∀ n, ContDiffOn ℝ ∞ ((z n).configuration.potential a) (F.domain n))
    (hv : ∀ i, F.HasWeight (fun n => associatedConnection Lp ((z n).configuration.potential a))
      (fun n => ((B' n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i) a) 1 1)
    {γ : ι → StandardInnerSpace p.numWords} (hγ : ∀ n, ‖γ n‖ ≤ 1) : F.HasWeight (fun n => associatedConnection Lp ((z n).configuration.potential a))
      (fun n => p.wordCombination ((B' n).metric 𝒟.metric (z n).time) (z n).configuration (γ n) a) 1 1 :=
  hasWeight_sum (fun n => contDiffOn_associatedConnection Lp (hA n)) fun i => hasWeight_bounded_smul h1 hF (fun n => abs_apply_le_one_of_norm_le_one (hγ n) i) (hv i)

theorem hasWeight_selfDualFieldStrength [Fact HasWeightLinearityRules] [Fact HasWeightMonotoneAndBoundedSections] [Fact HasWeightBilinearRule] [Fact RepresentationBracketIdentities] [Fact CurvatureVolumeBounded] [Fact IntegralPropertiesHold]
    (hP : P.IsQuaternionicUnitary) (hx : p.extension.IsAdmissible P) (hW : DeformationConnectionSplitting P Lp Lm Gp Sp Sneg)
    (hz : ∀ n, BoundedStabilizedSolution 𝒟 p κ (B' n) (z n))
    (h1 : ∀ n d x t, F.jetBound n d x t → 1 ≤ t) (hF : UniformlyBoundedFrames ⊤ F.domain F.frame) (hU : ∀ n, F.domain n ⊆ 𝒜.chartTarget a)
    (hφ : F.HasWeight (fun n => associatedConnection Lp ((z n).configuration.potential a))
      (fun n => ((B' n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration .field a) 1 1)
    (hv : ∀ i, F.HasWeight (fun n => associatedConnection Lp ((z n).configuration.potential a))
      (fun n => ((B' n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i) a) 1 1)
    {C : ℝ} (hc : ∀ n f, |𝒟.coupling (z n).time f| ≤ C) (hη : ∀ k, UniformContDiffBound ⊤ F.domain k fun n => 𝒟.perturbation (z n).time a)
    (i : Fin 3) : F.HasWeight (fun n => adjointConnection ((z n).configuration.potential a))
      (fun n x => selfDualFieldStrength ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) x i) 2 1 := by
  have hA : ∀ n, ContDiffOn ℝ ∞ ((z n).configuration.potential a) (F.domain n) :=
    fun n => ((hz n).1.isSmoothConfiguration.isConnection.smooth a).mono (hU n)
  obtain ⟨C₀, -, hC₀⟩ := (Fact.out : CurvatureVolumeBounded) r s V X P 𝒜 B 𝒟.metric hP 𝒟.isSmoothFamily_metric
  obtain ⟨C₁, hC₁⟩ := exists_abs_blockWeight_le hx (κ ^ 2 * |C₀|)
  have hΦ : F.HasWeight (fun n => associatedConnection P.infinitesimalAction ((z n).configuration.potential a)) (fun n => (z n).configuration.matterField a) 1 1 :=
    hasWeight_congr (hasWeight_map (Γ' := fun n => associatedConnection P.infinitesimalAction ((z n).configuration.potential a)) (orthogonalSumFst _ _)
      (fun n => contDiffOn_associatedConnection _ (hA n))
      (fun n x i v => by simp only [associatedConnection, hW.domainRepresentation_eq]; exact infinitesimalAction_orthogonalSumFst _ _) hφ) fun n x _ => matterField_eq_fst_wordValue_field _ _ _ _ _
  have t1 := hasWeight_scaledMomentMap hP h1 hF hA hΦ hx.blocks.isEquivariantProjection
    (α := fun n => p.extension.blockWeight (p.extension.blockSqNorms ((B' n).metric 𝒟.metric (z n).time) (z n).configuration))
    (fun n => hC₁ _ (norm_blockNormalization_le _ hx (hz n).2.2.1 ((integral_ofSameSpinTransitions _ _ _).trans_le (hC₀ _ (hz n).2.1).2.1))) hc i
  have t2 := hasWeight_mono h1 (hasWeight_central_bounded h1 hF hA hη (fun n x => 𝒟.adjointAction_perturbation_eq _ a x) i) 2 1 (by omega) (by omega)
  have t3 := hasWeight_mono h1 (hasWeight_map (Γ' := fun n => adjointConnection ((z n).configuration.potential a)) (selfDualComponentProjection r s V i) t2.contDiffOn_connection
    (fun n x i v => by simp only [associatedConnection, adjointConnection, hW.domainRepresentation_eq]; exact selfDualComponentProjection_infinitesimalActionDomain _ _ _)
    (hasWeight_wordCombination h1 hF hA hv fun n => (hz n).2.2.2.2.1)) 2 1 (by omega) le_rfl
  exact hasWeight_congr (hasWeight_add t1 (hasWeight_add t2 t3)) fun n x hx => selfDualFieldStrength_eq_of_isSolution (hz n).1 (hU n hx) i

theorem hasWeight_adjointChiralCodiffOperator_deformationOperator [Fact HasWeightLinearityRules] [Fact HasWeightMonotoneAndBoundedSections] [Fact HasWeightBilinearRule] [Fact HasWeightWordSource] [Fact SourcesAreSmoothSections] [Fact WordValuesAreSections]
    (hP : P.IsQuaternionicUnitary) (hp : p.IsAdmissible B) (hW : DeformationConnectionSplitting P Lp Lm Gp Sp Sneg) (hz : ∀ n, BoundedStabilizedSolution 𝒟 p κ (B' n) (z n))
    (h1 : ∀ n d x t, F.jetBound n d x t → 1 ≤ t) (hF : UniformlyBoundedFrames ⊤ F.domain F.frame) {K : Set RealFourSpace}
    (hK : IsCompact K) (hKU : K ⊆ 𝒜.chartTarget a) (hU : ∀ n, F.domain n ⊆ K)
    (hv : ∀ i, ∀ w ∈ (p.word i).subwords, F.HasWeight (fun n => associatedConnection Lp ((z n).configuration.potential a))
      (fun n => ((B' n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration w a) 1 1)
    (w : OperatorWord 𝒜 r s V) (hw : w = .field ∨ ∃ i, w ∈ (p.word i).subwords) :
    F.HasWeight (fun n => associatedConnection Lp ((z n).configuration.potential a)) (fun n => P.adjointChiralCodiffOperator ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a)
      (P.unperturbedDeformationOperator ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a)
        (((B' n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration w a))) 3 2 := by
  have hA : ∀ n, ContDiffOn ℝ ∞ ((z n).configuration.potential a) (F.domain n) :=
    fun n => ((hz n).1.isSmoothConfiguration.isConnection.smooth a).mono ((hU n).trans hKU)
  obtain ⟨-, hO, hO', -⟩ := (Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B (𝒟.metric 0) hP
  by_cases hφ : w = .field
  · subst hφ
    have t := hasWeight_mono h1 (hasWeight_map (Γ' := fun n => associatedConnection Lp ((z n).configuration.potential a)) (spinorProjection r s V)
      (fun n => contDiffOn_associatedConnection _ (hA n)) (fun n x i v => by simp only [associatedConnection, hW.domainRepresentation_eq]; exact spinorComponentProjection_infinitesimalActionDomain _ _)
      (hasWeight_wordCombination h1 hF hA (fun i => hv i _ (hO' _)) fun n => (hz n).2.2.2.1)) 3 2 (by omega) (by omega)
    refine hasWeight_congr t fun n x hx => ?_
    rw [spinorComponentProjection_apply, ← (hz n).1.chiralOperatorAdjoint_chiralOperator_eq a x (hKU (hU n hx))]
    exact adjointChiralCodiffOperator_deformationOperator_mk _ _ _ _
  · obtain ⟨i, hi⟩ := hw.resolve_left hφ
    obtain ⟨hok, hsub⟩ := (hO _ (hp.2.1 i)).2 w hi
    have t1 := (Fact.out : HasWeightWordSource) r s V X P 𝒜 B (𝒟.metric 0) hP Lp Lm Gp Sp Sneg hW ι F
      (fun n => (z n).configuration.potential a) a K (fun n => ((B' n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration) w h1 hF hA hK
      hKU hU hok fun w' hw' => hv i w' (hsub w' hw')
    have t2 := hasWeight_bounded_smul h1 hF (c := fun _ => -p.shift) (fun _ => le_rfl) (hv i w hi)
    refine hasWeight_congr (hasWeight_add (hasWeight_mono h1 t1 3 2 (by omega) (by omega))
      (hasWeight_mono h1 t2 3 2 (by omega) (by omega))) fun n x hx => ?_
    have hg := ((((Fact.out : WordValuesAreSections) r s V X P 𝒜 (B' n).1 ((B' n).metric 𝒟.metric (z n).time) hP p.shift (z n).configuration
      hp.1 ⟨(hz n).1.isSmoothConfiguration, (hz n).1.matterField_mem_smoothSections⟩).1 w ((hO w hok).1 _ (B' n).2.1)).2.2.1 hφ).2.2 a x
      (hKU (hU n hx))
    rw [← hg, neg_smul, add_comm, neg_add_cancel_left]
    rfl

theorem contDiffOn_wordValues_and_norm_le [Fact SourcesAreSmoothSections] [Fact WordValuesAreSections] (hP : P.IsQuaternionicUnitary) (hp : p.IsAdmissible B) {B' : B.EquivalentOffFinite}
    {z : StabilizedConfiguration 𝒜 r s V p.numWords} (hz : BoundedStabilizedSolution 𝒟 p κ B' z) {n : ℕ} {wd : Fin n → OperatorWord 𝒜 r s V}
    (hwd : ∀ b, wd b = .field ∨ ∃ i, wd b ∈ (p.word i).subwords) :
    ContDiffOn ℝ ∞ ((B'.metric 𝒟.metric z.time).wordValues p.shift z.configuration wd a) (𝒜.chartTarget a) ∧
      ∀ y ∈ 𝒜.chartTarget a, ‖(B'.metric 𝒟.metric z.time).wordValues p.shift z.configuration wd a y‖ ≤ 1 + n * κ ^ 2 := by
  obtain ⟨-, hO, -⟩ := (Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B (𝒟.metric 0) hP
  refine ⟨(contDiffOn_piLp 2).2 fun b => ?_, fun y hy => norm_tuple_le fun b => ?_⟩
  · have hok : (wd b).IsAdmissible B := by
      rcases hwd b with h | ⟨i, hi⟩
      · rw [h]; trivial
      · exact ((hO _ (hp.2.1 i)).2 _ hi).1
    exact (((Fact.out : WordValuesAreSections) r s V X P 𝒜 B'.1 (B'.metric 𝒟.metric z.time) hP p.shift z.configuration
      hp.1 ⟨hz.1.isSmoothConfiguration, hz.1.matterField_mem_smoothSections⟩).1 _ ((hO _ hok).1 _ B'.2.1)).1.1.1 a
  · show ‖(B'.metric 𝒟.metric z.time).wordValue p.shift z.configuration (wd b) a y‖ ≤ κ
    rcases hwd b with h | ⟨i, hi⟩
    · rw [h]
      refine le_trans (le_of_eq ?_) (hz.2.2.1 a y hy)
      simp [CompatibleMetric.wordValue, orthogonalSumMk]
    · exact hz.2.2.2.2.2.2.2 i _ hi a y hy

end LocalCurvatureEstimates
end MonopoleEquations
