import MonopoleEquations.ThinTubeGluing.LiftAtPreimage
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.CoveringPushforward
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback

theorem eq_apply_deckTransform_of_equivariant [Fact CoverCoordinateDeckProperties] {β : Type} {L : DeckLattice} {ρ : ℝ} (f : RealFourSpace → β) (α : ℤ → β → β)
    (h0 : ∀ u, α 0 u = u) (hadd : ∀ m u, α (m + 1) u = α m (α 1 u))
    (hsub : ∀ m u, α (m - 1) u = α m (α (-1) u)) (hinv : ∀ u, α (-1) (α 1 u) = u)
    (hz : ∀ x ∈ tube ρ, f x = α 1 (f (L.screwMotion x))) (hm : ∀ x ∈ tube ρ, f x = f (L.translation x)) :
    ∀ (m n : ℤ), ∀ x ∈ tube ρ, f x = α m (f (L.deckTransform m n x)) := by
  have cl := deckTransform_smoothAction_preserves_threeHalvesRadius L
  have Q : ∀ n : ℤ, ∀ x ∈ tube ρ, f (L.deckTransform 0 n x) = f x := fun n => by
    induction n using Int.induction_on with
    | zero => intro x _; rw [cl.1]
    | succ i ih =>
      intro x hx
      have e : L.deckTransform 0 (i + 1) x = L.translation (L.deckTransform 0 i x) := by
        simp only [DeckLattice.translation]; rw [cl.2.1]; congr 1 <;> ring
      rw [e, ← hm _ (deckTransform_mem_tube hx _ _), ih x hx]
    | pred i ih =>
      intro x hx
      have e : L.translation (L.deckTransform 0 (-i - 1) x) = L.deckTransform 0 (-i) x := by
        simp only [DeckLattice.translation]; rw [cl.2.1]; congr 1 <;> ring
      rw [hm _ (deckTransform_mem_tube hx _ _), e, ih x hx]
  have R : ∀ m : ℤ, ∀ x ∈ tube ρ, f x = α m (f (L.deckTransform m 0 x)) := fun m => by
    induction m using Int.induction_on with
    | zero => intro x _; rw [cl.1, h0]
    | succ i ih =>
      intro x hx
      have e : L.screwMotion (L.deckTransform i 0 x) = L.deckTransform (i + 1) 0 x := by
        simp only [DeckLattice.screwMotion]; rw [cl.2.1]; congr 1 <;> ring
      rw [ih x hx, hz _ (deckTransform_mem_tube hx _ _), e, hadd]
    | pred i ih =>
      intro x hx
      have e : L.screwMotion (L.deckTransform (-i - 1) 0 x) = L.deckTransform (-i) 0 x := by
        simp only [DeckLattice.screwMotion]; rw [cl.2.1]; congr 1 <;> ring
      rw [ih x hx, ← e]
      conv_rhs => rw [hz _ (deckTransform_mem_tube hx _ _)]
      rw [hsub, hinv]
  intro m n x hx
  have e : L.deckTransform 0 n (L.deckTransform m 0 x) = L.deckTransform m n x := by rw [cl.2.1]; congr 1 <;> ring
  rw [R m x hx, ← e, Q n _ (deckTransform_mem_tube hx _ _)]

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {M : CompatibleMetric B}
  {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem liftAtPreimage_chosenLift [Fact TubeChartPullbackViaAnyLift] (hB : B.HasDiagonalTransitions) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    ∃ W, LiftAtPreimage T (T.chartIndex x) (T.chartCoord x) x W (T.chosenLift x) := by
  have hs := (Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hB
  have src : T.coveringMap x ∈ (𝒜.chart (T.chartIndex x)).source := (𝒜.exists_mem_chart_source (T.coveringMap x)).choose_spec
  have hex : ∃ k W, T.DiagonalLift (T.chartIndex x) W k ∧ x ∈ W := hs.1 _ x ⟨hx, src⟩
  have e : T.chosenLift x = hex.choose := by simp only [TubeCoveringChart.chosenLift, dif_pos hex]
  obtain ⟨hL, hxW⟩ := hex.choose_spec.choose_spec
  rw [e]
  exact ⟨_, hxW, (hs.2 _ _ _ hL).1, hL, rfl⟩

theorem exists_liftAtPreimage_iff_mem_chartTargetOver [Fact TubeChartPullbackViaAnyLift] (hB : B.HasDiagonalTransitions) {b : Fin 𝒜.numCharts} {y : RealFourSpace} :
    (∃ x W k, LiftAtPreimage T b y x W k) ↔ y ∈ 𝒜.chartTargetOver (T.coveringMap '' tube ρ) b :=
  ⟨fun ⟨_, _, _, h⟩ => h.mem_chartTargetOver, exists_liftAtPreimage_of_mem_chartTargetOver T hB⟩

theorem liftAtPreimage_transition (hB : B.HasDiagonalTransitions) {a b : Fin 𝒜.numCharts} {y x : RealFourSpace} {W : Set RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid 2 2}
    (h : LiftAtPreimage T a y x W k) (hy : y ∈ 𝒜.overlap a b) :
    LiftAtPreimage T b (𝒜.transition a b y) x (W ∩ T.coveringMap ⁻¹' (𝒜.chart b).source) (fun z => k z * B.liftedTransition a b ((𝒜.chart a ∘ T.coveringMap) z)) := by
  have src : T.coveringMap x ∈ (𝒜.chart b).source := by rw [← h.chart_symm_eq]; exact hy.2
  obtain ⟨o, hL⟩ := diagonalLift_mul_liftedTransition T hB h.diagonalLift h.isOpen
  exact ⟨⟨h.mem, src⟩, o, hL, by simp only [FiniteAtlas.transition, Function.comp_apply, h.chart_symm_eq]⟩
end

end MonopoleEquations.CoveringPushforward
