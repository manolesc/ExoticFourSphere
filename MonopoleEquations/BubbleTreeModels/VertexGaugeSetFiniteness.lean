import MonopoleEquations.BubbleTreeModels.SimilarityGaugeFiniteness
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace TreeAutomorphismFiniteness
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {k : ℕ}

def parentFibreElement (T : BubbleTree B p.numWords k) (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (u : Fin T.numVertices → RealFourSpace → GaugeAmbientAlgebra r s) (v : Fin T.numVertices) : GaugeAmbientAlgebra r s :=
  ((T.parent v).map fun q => u q (T.attachingPoint v)).getD (h (T.chartIndex v) (T.attachingPoint v))

theorem isIsomorphism_gauge_mem_ker_groupAction (hP : P.IsQuaternionicUnitary) (T : BubbleTree B p.numWords k) (hF : (T.bundle.metric 𝒟.metric T.configuration.time).StabilizerActsTrivially T.configuration.configuration) {β h w u}
    (hI : BubbleTree.IsIsomorphism 𝒟.metric T T β h w u) : ∀ a, ∀ x ∈ 𝒜.chartTarget a, h a x ∈ {g ∈ unitary (GaugeAmbientAlgebra r s) | P.groupAction g = 1} := by
  intro a x hx
  have hG : T.bundle.1.IsGaugeTransformation h := ⟨fun a => (hI.isBundleIsomorphism.1 a).contDiffOn, fun a => (hI.isBundleIsomorphism.1 a).mem_unitary, hI.isBundleIsomorphism.2⟩
  have hK := hF.2 h hG hI.configuration_eqOnTargets_gaugeTransform.2.1 hI.configuration_eqOnTargets_gaugeTransform.2.2.1 a x hx
  refine ⟨(hI.isBundleIsomorphism.1 a).mem_unitary x hx, ?_⟩
  have := hK.2.2.2.1
  simpa [QuaternionicRepresentation.positiveAction, hP.quaternionMul_one] using this

variable [Fact LeftRightMulIsDoubleCover]

theorem relatedBySimilarityGauge_of_isIsomorphism (T : BubbleTree B p.numWords k) {β h w u} (hI : BubbleTree.IsIsomorphism 𝒟.metric T T β h w u) (v : Fin T.numVertices) :
    RelatedBySimilarityGauge (T.bubble v) (T.bubble (β v)) (star (T.gaugeIdentification v) * parentFibreElement T h u v) (T.gaugeIdentification (β v)) (w v) (u v) := by
  refine ⟨⟨(hI.scale_pos_norm_eq_one_unitary v).1, (hI.scale_pos_norm_eq_one_unitary v).2.1⟩, (hI.scale_pos_norm_eq_one_unitary v).2.2, fun y => hI.potential_eq_gaugeTransform_flat v y, fun Y θ hθ => ?_⟩
  rw [← mul_assoc]; exact hI.transportFromInfinity_eq v Y θ hθ

def automorphismDataAt (T : BubbleTree B p.numWords k) (β : Fin T.numVertices ≃ Fin T.numVertices) (v : Fin T.numVertices) : Set (SimilarityData × (RealFourSpace → GaugeAmbientAlgebra r s)) :=
  {q | ∃ (f : Fin T.numVertices → SimilarityData × (RealFourSpace → GaugeAmbientAlgebra r s)) (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)),
    BubbleTree.IsIsomorphism 𝒟.metric T T β h (fun v => (f v).1) (fun v => (f v).2) ∧ f v = q}

theorem finite_vertexGaugeSet_of_isAdmissible [Fact SimilaritySymmetriesFinite] [Fact TwoChartConnectionProperties] [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant] [Fact ConstantCurvatureModels]
    (hS : StandingHypotheses 𝒟) {ε₀ : ℝ} (hε : 0 < ε₀) (T : BubbleTree B p.numWords k) (hT : T.IsAdmissible 𝒟 ε₀)
    (hF : (T.bundle.metric 𝒟.metric T.configuration.time).StabilizerActsTrivially T.configuration.configuration) (β : Fin T.numVertices ≃ Fin T.numVertices) :
    ∀ v, (automorphismDataAt (𝒟 := 𝒟) T β v).Finite := by
  have hP := hS.isAdmissible
  have hbi : ∀ x : Fin T.numVertices, ∀ Y θ, ‖θ‖ = 1 → (T.bubble x).transportFromInfinity Y θ ∈ unitary (GaugeAmbientAlgebra r s) := fun x Y θ hθ =>
    (((Fact.out : TwoChartConnectionProperties) r s V P (fun _ => 0) hP (T.bubble x) (hT.bubble_isInstanton x)).2.2.2.2.2.2.1 Y θ hθ).1
  suffices H : ∀ m (v : Fin T.numVertices), v.1 = m → (automorphismDataAt (𝒟 := 𝒟) T β v).Finite from fun v => H _ v rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro v hv
  obtain ⟨S, hSf, hSu, hcover⟩ : ∃ S : Set (GaugeAmbientAlgebra r s), S.Finite ∧ S ⊆ unitary (GaugeAmbientAlgebra r s) ∧
      ∀ (f : Fin T.numVertices → SimilarityData × (RealFourSpace → GaugeAmbientAlgebra r s)) h, BubbleTree.IsIsomorphism 𝒟.metric T T β h (fun v => (f v).1) (fun v => (f v).2) →
        parentFibreElement T h (fun v => (f v).2) v ∈ S := by
    cases hp : T.parent v with
    | none =>
      refine ⟨{g ∈ unitary (GaugeAmbientAlgebra r s) | P.groupAction g = 1}, hS.finite_actionKernel, fun g hg => hg.1, fun f h hI => ?_⟩
      have hatt : T.attachingPoint v ∈ 𝒜.chartTarget (T.chartIndex v) := by
        rw [(hT.basePoint_mem_chart_source v).2 hp]; exact (𝒜.chart (T.chartIndex v)).map_source (hT.basePoint_mem_chart_source v).1
      simp only [parentFibreElement, hp, Option.map_none, Option.getD_none]
      exact isIsomorphism_gauge_mem_ker_groupAction hP T hF hI _ _ hatt
    | some q =>
      have hq : q.1 < m := hv ▸ (hT.parent_lt_and_basePoint_eq v q hp).1
      refine ⟨(fun q' => q'.2 (T.attachingPoint v)) '' automorphismDataAt (𝒟 := 𝒟) T β q, (ih q.1 hq q rfl).image _, ?_, ?_⟩
      · rintro _ ⟨_, ⟨f, h, hI, rfl⟩, rfl⟩
        exact (hI.scale_pos_norm_eq_one_unitary q).2.2.mem_unitary _ (mem_univ _)
      · intro f h hI
        simp only [parentFibreElement, hp, Option.map_some, Option.getD_some]
        exact ⟨f q, ⟨f, h, hI, rfl⟩, rfl⟩
  have hR : ∀ Xa ∈ S, {q : SimilarityData × (RealFourSpace → GaugeAmbientAlgebra r s) | RelatedBySimilarityGauge (T.bubble v) (T.bubble (β v)) (star (T.gaugeIdentification v) * Xa) (T.gaugeIdentification (β v)) q.1 q.2 ∧
      ∀ c, T.parent c = some v → similarityMap q.1 (T.attachingPoint c) = T.attachingPoint (β c)}.Finite := by
    intro Xa hXa
    have hZ : star (T.gaugeIdentification v) * Xa ∈ unitary (GaugeAmbientAlgebra r s) :=
      Submonoid.mul_mem _ (Unitary.star_mem (hT.norm_spinFrame_eq_one_and_unitary v).2.2) (hSu hXa)
    rcases hT.le_energy_or_flat_with_two_children v with hm | ⟨hen, c, c', hcc, hc, hc'⟩
    · exact (finite_setOf_relatedBySimilarityGauge_of_energy_pos (hT.bubble_isInstanton v) (lt_of_lt_of_le hε hm) (hT.bubble_isInstanton (β v)) hZ (hT.norm_spinFrame_eq_one_and_unitary (β v)).2.2
        (hbi (β v))).subset fun q hq => hq.1
    · have hne : T.attachingPoint c ≠ T.attachingPoint c' :=
        (hT.siblings_separated c c' hcc (hc.trans hc'.symm)).2 (by rw [hc]; simp)
      exact (subsingleton_setOf_relatedBySimilarityGauge_mapsTo (Z := star (T.gaugeIdentification v) * Xa) (hT.norm_spinFrame_eq_one_and_unitary (β v)).2.2 (hbi (β v)) hne
        (q1 := T.attachingPoint (β c)) (q2 := T.attachingPoint (β c'))).finite.subset fun q hq => ⟨hq.1, hq.2 c hc, hq.2 c' hc'⟩
  refine (hSf.biUnion hR).subset ?_
  rintro _ ⟨f, h, hI, rfl⟩
  refine mem_biUnion (hcover f h hI) ⟨relatedBySimilarityGauge_of_isIsomorphism T hI v, fun c hc => (hI.attachingPoint_eq_similarity c v hc).symm⟩

end TreeAutomorphismFiniteness
end MonopoleEquations
