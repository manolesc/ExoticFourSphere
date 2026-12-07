import MonopoleEquations.NeckSplicingLimits.SplicingDisjointSupportIntegral
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleSplicingSum
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def splicedBubbleSupport {ι : Type} {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} (𝒟 : DeformationPath B) (z : ι → StabilizedConfiguration 𝒜 r s V N) (T : BubbleTree B N k)
    (zv : Fin T.numVertices → ι → RealFourSpace) (lam : Fin T.numVertices → ι → ℝ) (Q : Fin T.numVertices → Set RealFourSpace) (n : ι) (v : Fin T.numVertices) : Set X :=
  (𝒜.chart (T.chartIndex v)).symm '' (rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v) '' Q v)

theorem continuous_rescalingMap (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) : Continuous (rescalingMap e z lam pq) := by
  unfold rescalingMap; fun_prop

theorem eventually_splicedBubbleSupport_closed_disjoint [Fact BubbleTreeCombinatorics] [Fact VertexBodiesDisjoint] [Fact AtlasPropertiesHold] {B : LiftedPrincipalBundle P 𝒜} (hB : GaugeEquivalentOffFinite B B)
    (𝒟 : DeformationPath B) (hSet : StandingHypotheses 𝒟) (p : ThickeningChoice 𝒜 r s V) {ι : Type} (l : Ultrafilter ι) {k : ℕ}
    (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (T : BubbleTree B p.numWords k) (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (m : X → GaugeFactor r s → ℕ) (zv : Fin T.numVertices → ι → RealFourSpace) (lam : Fin T.numVertices → ι → ℝ)
    (gv : Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s) (hc : BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z T S g m zv lam gv)
    (O : Set X) (hO : IsOpen O) (hSO : ↑S ⊆ O) (Q : Fin T.numVertices → Set RealFourSpace)
    (hQ : ∀ v, Q v ⊆ (T.childAttachPoints v)ᶜ ∧ IsCompact (Q v)) :
    ∀ᶠ n in (l : Filter ι), ∀ v, IsClosed (splicedBubbleSupport 𝒟 z T zv lam Q n v) ∧ splicedBubbleSupport 𝒟 z T zv lam Q n v ⊆ O ∧
      ∀ w, v ≠ w → Disjoint (splicedBubbleSupport 𝒟 z T zv lam Q n v) (splicedBubbleSupport 𝒟 z T zv lam Q n w) := by
  have CT := (Fact.out (p := BubbleTreeCombinatorics)) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv hc
  have AA := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  obtain ⟨hAT, -, hbase, hBel, hroot⟩ := CT
  have hptS : ∀ v, T.basePoint v ∈ (S : Set X) := fun v => (hc.mem_iff_exists_basePoint (T.basePoint v)).2 ⟨v, rfl⟩
  have near : ∀ v (W : Set X), IsOpen W → T.basePoint v ∈ W → ∀ᶠ n in (l : Filter ι),
      rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v) '' Q v ⊆ 𝒜.chartTargetOver W (T.chartIndex v) := by
    intro v W hW hpW
    have hUO := AA.isOpen_chartImage W hW (T.chartIndex v)
    have hb : T.chartBasePoint v ∈ 𝒜.chartTargetOver W (T.chartIndex v) := by
      refine ⟨(hbase v).2.1, ?_⟩
      show (𝒜.chart (T.chartIndex v)).symm (𝒜.chart (T.chartIndex v) (T.basePoint v)) ∈ W
      rw [(𝒜.chart (T.chartIndex v)).left_inv (hc.basePoint_mem_source v).1]; exact hpW
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUO _ hb
    exact (eventually_affineMap_image_subset_ball (hAT.shrinkingAffineChart v) (hQ v).2 hδ).mono fun n hn => hn.trans hball
  have cl : ∀ v n, rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v) '' Q v ⊆ 𝒜.chartTarget (T.chartIndex v) →
      IsClosed (splicedBubbleSupport 𝒟 z T zv lam Q n v) := by
    intro v n hsub
    have hK : IsCompact (rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v) '' Q v) :=
      (hQ v).2.image (continuous_rescalingMap _ _ _ _)
    exact (hK.image_of_continuousOn ((𝒜.chart (T.chartIndex v)).continuousOn_symm.mono hsub)).isClosed
  have disj : ∀ v w, v ≠ w → ∀ᶠ n in (l : Filter ι),
      Disjoint (splicedBubbleSupport 𝒟 z T zv lam Q n v) (splicedBubbleSupport 𝒟 z T zv lam Q n w) := by
    intro v w hvw
    by_cases hp : T.basePoint v = T.basePoint w
    · obtain ⟨v₀, -, h0, hall⟩ := hroot _ (hptS v)
      have hv := hall v rfl
      have hw := hall w hp.symm
      have hch : T.chartIndex v = T.chartIndex w := ((hBel v v₀ hv).2).trans ((hBel w v₀ hw).2).symm
      have TD := ((Fact.out (p := VertexBodiesDisjoint)) ι (Fin T.numVertices) l T.parent T.attachingPoint T.chartBasePoint zv lam (T.rescalingLinearSeq 𝒟 z zv)
        (T.limitRescalingLinear 𝒟) hAT).2.2 v w v₀ hvw hv hw (Q v) (Q w) (hQ v).2 (hQ w).2 (hQ v).1 (hQ w).1
      filter_upwards [TD, near v univ isOpen_univ (mem_univ _), near w univ isOpen_univ (mem_univ _)]
        with n hn h1 h2
      rw [Set.disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
      have hyU : y ∈ (𝒜.chart (T.chartIndex v)).target := (h1 hy).1
      have hy'U : y' ∈ (𝒜.chart (T.chartIndex v)).target := by rw [hch]; exact (h2 hy').1
      rw [← hch] at he
      have := (𝒜.chart (T.chartIndex v)).symm.injOn ?_ ?_ he
      · subst this
        exact Set.disjoint_left.1 hn hy hy'
      · exact hy'U
      · exact hyU
    · obtain ⟨U₁, U₂, h₁, h₂, hp₁, hp₂, hU⟩ := t2_separation hp
      filter_upwards [near v U₁ h₁ hp₁, near w U₂ h₂ hp₂] with n hn hn'
      refine hU.mono ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩; exact (hn hy).2
      · rintro _ ⟨y, hy, rfl⟩; exact (hn' hy).2
  have E1 : ∀ᶠ n in (l : Filter ι), ∀ v, rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v) '' Q v ⊆
      𝒜.chartTargetOver O (T.chartIndex v) := eventually_all.2 fun v => near v O hO (hSO (hptS v))
  have E2 : ∀ᶠ n in (l : Filter ι), ∀ v w, v ≠ w →
      Disjoint (splicedBubbleSupport 𝒟 z T zv lam Q n v) (splicedBubbleSupport 𝒟 z T zv lam Q n w) := by
    refine eventually_all.2 fun v => eventually_all.2 fun w => ?_
    by_cases h : v = w
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact (disj v w h).mono fun _ hn _ => hn
  filter_upwards [E1, E2] with n h1 h2 v
  refine ⟨cl v n fun y hy => (h1 v hy).1, ?_, h2 v⟩
  rintro _ ⟨y, hy, rfl⟩; exact (h1 v hy).2

end BubbleSplicingSum
end MonopoleEquations
