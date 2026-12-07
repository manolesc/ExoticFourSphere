import MonopoleEquations.BubblingCompactness.HalfBallJetDensityControl
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace JetDensityControlLocalization
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem mem_subwords_self (w : OperatorWord 𝒜 r s V) : w ∈ w.subwords := by
  cases w <;> simp [OperatorWord.subwords]

def wordsWithSubwords (p : ThickeningChoice 𝒜 r s V) : List (OperatorWord 𝒜 r s V) :=
  .field :: (List.finRange p.numWords).flatMap fun i => (p.word i).subwords

theorem mem_range_get_wordsWithSubwords_iff (p : ThickeningChoice 𝒜 r s V) :
    ∀ w, w ∈ range (wordsWithSubwords p).get ↔ w = .field ∨ ∃ i, w ∈ (p.word i).subwords := by
  intro w
  rw [Set.mem_range, ← List.mem_iff_get]
  simp [wordsWithSubwords, List.mem_flatMap]

theorem word_mem_wordsWithSubwords (p : ThickeningChoice 𝒜 r s V) (i : Fin p.numWords) : p.word i ∈ wordsWithSubwords p :=
  List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, mem_subwords_self _⟩)

theorem uniformContDiffBound_connectionCoeff [Fact CovariantCoordinateBounds] [Fact UniformContDiffBoundClosure] {ι : Type} (U : ι → Set RealFourSpace) (e : ι → Frame)
    (h : UniformlyBoundedFrames ⊤ U e) (i j k : Fin 4) (m : ℕ) : UniformContDiffBound ⊤ U m fun n => (e n).connectionCoeff i j k := by
  have hc := ((Fact.out : CovariantCoordinateBounds) ι ℝ ⊤ U e h).1 m
  obtain ⟨hEq, -, hAdd, hLin, -, -, -, -, -⟩ := (Fact.out : UniformContDiffBoundClosure) ι RealFourSpace ℝ ℝ ℝ ⊤ U
  have h1 := hLin m ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) _ (hc.2.2 i j k)
  have h2 := hLin m ((-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) _ (hc.2.2 i k j)
  have h3 := hLin m ((-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) _ (hc.2.2 j k i)
  refine hEq m _ _ (hAdd m _ _ (hAdd m _ _ h1 h2) h3) (Eventually.of_forall fun n y _ => ?_)
  simp [Frame.connectionCoeff]
  ring

end JetDensityControlLocalization

open JetDensityControlLocalization in
theorem stabilizedSolutionsControlled [Fact LocalDifferentialInequalitySystem] [Fact ExistsSpinGaugeSplitting] [Fact ExistsDiagonalRepresentation] [Fact SmallBallGradientEnergyBound]
    [Fact ConnectionPerturbationJetBound] [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections] [Fact CovariantCoordinateBounds] [Fact UniformContDiffBoundClosure] [Fact JetInequalitiesRestrictLocalLimit] :
    StabilizedSolutionsControlled := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p κ hp hpx
  have hP : P.IsQuaternionicUnitary := hS.isAdmissible
  refine ⟨?_, ?_⟩
  · intro B' z hz i
    have hOp := ((Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B (𝒟.metric 0) hP).2.1 (p.word i) (hp.2.1 i)
    have hok : (p.word i).IsAdmissible B'.1 := hOp.1 B'.1 B'.2.1
    exact ((((Fact.out : WordValuesAreSections) r s V X P 𝒜 B'.1 (B'.metric 𝒟.metric z.time) hP) p.shift z.configuration hp.1
      ⟨hz.1.isSmoothConfiguration, hz.1.matterField_mem_smoothSections⟩).1 (p.word i) hok).1
  · intro a x hx
    obtain ⟨Lp, Lm, Gp, Sp, Sneg, hW⟩ := (Fact.out : ExistsSpinGaugeSplitting) r s V P (fun _ => 0) hP
    obtain ⟨actN, ρN, -, hρN, -, hρc, hdiag⟩ :=
      (Fact.out : ExistsDiagonalRepresentation) r s (wordsWithSubwords p).length (DeformationDomainFiber r s V) Gp Lp hW.isSmoothOrthogonalAction_domain hW.isSkewAdjointRepresentation_domain
    obtain ⟨R, hR, hR1, hRU, C, KT, κ', hκ', hTL⟩ := (Fact.out : LocalDifferentialInequalitySystem) r s V X P 𝒜 B 𝒟 hP p κ
      hp hpx Lp Lm Gp Sp Sneg hW (wordsWithSubwords p).length (wordsWithSubwords p).get ρN hρN hρc (mem_range_get_wordsWithSubwords_iff p) a x hx
    have hsubR : ball x (R / 2) ⊆ ball x R := ball_subset_ball (by linarith)
    have hRU' : ball x R ⊆ 𝒜.chartTarget a := ball_subset_closedBall.trans hRU
    let ι := {q : B.EquivalentOffFinite × StabilizedConfiguration 𝒜 r s V p.numWords // BoundedStabilizedSolution 𝒟 p κ q.1 q.2}
    let e : ι → Frame := fun q => (𝒟.metric q.1.2.time).frame a
    let Aq : ι → GaugePotential r s := fun q => q.1.2.configuration.potential a
    have hA : ∀ q : ι, ContDiffOn ℝ ∞ (Aq q) (𝒜.chartTarget a) := fun q => q.2.1.isSmoothConfiguration.isConnection.smooth a
    have hFU : UniformlyBoundedFrames ⊤ (fun _ : ι => ball x (R / 2)) e := fun k =>
      ⟨KT k, Eventually.of_forall fun q =>
        ⟨isSmoothOn_mono ((hTL q.1.1 q.1.2 q.2).2.2.1 0).frame_isSmoothOn isOpen_ball hsubR,
          frameBoundedOn_mono ((hTL q.1.1 q.1.2 q.2).1 k) hsubR le_rfl⟩⟩
    obtain ⟨Cs, hCs⟩ : ∃ Cs : ℕ → ℝ, ∀ k, 0 ≤ Cs k ∧ ∀ (q : ι) (u : RealFourSpace → DeformationDomainFiber r s V),
        ContDiffOn ℝ ∞ u (ball x (R / 2)) → ∀ y ∈ ball x (R / 2),
        iteratedCovariantDerivNormSq (e q) (P.domainFiberConnection (e q) (Aq q)) k u y ≤
          Cs k * ∑ i ∈ Finset.range (k + 1), iteratedCovariantDerivNormSq (e q) (associatedConnection Lp (Aq q)) i u y := by
      have hcs := (Fact.out : ConnectionPerturbationJetBound) ι (DeformationDomainFiber r s V) (Fin 4 × Fin 4) (fun _ => ball x (R / 2)) e
        (fun q => associatedConnection Lp (Aq q)) (fun q => P.domainFiberConnection (e q) (Aq q)) (fun q i c => (e q).connectionCoeff i c.1 c.2)
        Sp hFU (fun q => contDiffOn_associatedConnection Lp ((hA q).mono (hsubR.trans hRU')))
        (fun i c k => uniformContDiffBound_connectionCoeff _ e hFU i c.1 c.2 k) (fun q y i c v => (hW.gaugeAction_comm_spin (Aq q y i) c).1 v)
        (fun q y _ i => hW.domainConnection_eq _ _ _ _)
      choose Cs hCs using hcs
      exact ⟨Cs, fun k => ⟨(hCs k).1, (hCs k).2⟩⟩
    obtain ⟨CPS, hCPS0, hCPS⟩ := (Fact.out : SmallBallGradientEnergyBound) (KT 2) κ' κ'
    refine ⟨R / 2, by linarith, by linarith, hsubR.trans hRU', C,
      fun k => max (KT k) (κ' + CPS + Cs (k + 1) * κ' ^ 2), ?_⟩
    intro B' z hz
    have hz' : BoundedStabilizedSolution 𝒟 p κ B' z := hz
    obtain ⟨hfr, hψ, hB, hI, hIb, hpt⟩ := hTL B' z hz'
    have hAz : ContDiffOn ℝ ∞ (z.configuration.potential a) (ball x R) := (hA ⟨(B', z), hz'⟩).mono hRU'
    have hκ'0 : (0 : ℝ) ≤ κ' := by linarith
    refine ⟨fieldSpinorJetNormSq ρN ((𝒟.metric z.time).frame a) (z.configuration.potential a) ((B'.metric 𝒟.metric z.time).wordValues p.shift z.configuration (wordsWithSubwords p).get a), ?_, ?_⟩
    · exact jetDensityControl_half_ball ρN hρN Fact.out _ _ _ x R κ κ' CPS C KT _ hR hR1 hfr hψ hAz hB hI hIb hpt
        (fun y hy => hz.2.2.2.2.2.2.1 a y (hRU' hy)) hCPS0 (hCPS _)
        (fun k => ⟨le_max_left _ _, le_max_of_le_right
          (le_add_of_nonneg_right (mul_nonneg (hCs (k + 1)).1 (sq_nonneg _)))⟩)
    · intro i
      obtain ⟨b0, hb0⟩ := List.mem_iff_get.1 (word_mem_wordsWithSubwords p i)
      have hw : (B'.metric 𝒟.metric z.time).wordValue p.shift z.configuration (p.word i) a =
          fun y => (B'.metric 𝒟.metric z.time).wordValues p.shift z.configuration (wordsWithSubwords p).get a y b0 := by
        funext y
        show _ = (B'.metric 𝒟.metric z.time).wordValue p.shift z.configuration ((wordsWithSubwords p).get b0) a y
        rw [hb0]
      rw [hw]
      exact domainSectionControl_component P Lp ρN _ _ _ b0 (ball x (R / 2)) κ' _ Cs (hψ.mono hsubR)
        (fun y hy => (hpt y (hsubR hy)).1) hκ'
        (fun y hy k => ((hdiag _ _ _ _ (isSmoothOn_mono (hB 0).frame_isSmoothOn isOpen_ball hsubR)
          (hAz.mono hsubR) (hψ.mono hsubR)) y hy).2 k)
        (fun k => ⟨(hCs k).1, (hCs k).2 ⟨(B', z), hz'⟩⟩)
        (fun k => ⟨le_max_of_le_right (by nlinarith [(hCs (k + 1)).1, sq_nonneg κ']),
          le_max_of_le_right (by linarith)⟩)

instance instFactThickeningControl
    [Fact LocalDifferentialInequalitySystem] [Fact ExistsSpinGaugeSplitting] [Fact ExistsDiagonalRepresentation] [Fact SmallBallGradientEnergyBound] [Fact ConnectionPerturbationJetBound]
    [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections] [Fact CovariantCoordinateBounds] [Fact UniformContDiffBoundClosure] [Fact JetInequalitiesRestrictLocalLimit] : Fact StabilizedSolutionsControlled :=
  ⟨stabilizedSolutionsControlled⟩

end MonopoleEquations
