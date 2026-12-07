import MonopoleEquations.BubbleTreeModels.TreeCoverIndex
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeCover
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {Dt : TreeChartData B p.numWords p.extension.numConstraints}

theorem paramDim_coverIndexOfTree_lt {k k0 : ℕ} (T' : BubbleTree B p.numWords k) {ε₀ : ℝ} (hT : T'.IsAdmissible 𝒟 ε₀) (hN : T'.IsNormalized)
    (hne : T'.numVertices ≠ 0) (d : ℕ) (hrank : p.numWords + d + ∑ v, (T'.bubble v).codiffSelfDualKernelDim ≤ k + p.extension.numConstraints) (hqN : p.extension.numConstraints ≤ p.numWords + d)
    (Xv : Fin T'.numVertices → GaugeAmbientAlgebra r s) (U : Fin T'.numVertices → VertexData Dt) (hU : ∀ v, IsAdmissibleVertexData T' v (Xv v) (U v))
    (rt : Fin T'.numVertices → Fin T'.numVertices) (i0 : (Dt.rootCharts d).index)
    (eq : Fin k0 ≃ (Fin ((Dt.rootCharts d).numFrameVectors i0) ⊕ Σ v : Fin T'.numVertices, Fin (U v).1.numSections)) :
    (coverIndexOfTree T' rt (attachmentKind T') U d i0 eq).paramDim < k := by
  have hcard := card_coordinates (coverIndexOfTree T' rt (attachmentKind T') U d i0 eq).combinatorics (1 + p.numWords + d - p.extension.numConstraints)
  have hdd : (coverIndexOfTree T' rt (attachmentKind T') U d i0 eq).paramDim = (1 + p.numWords + d - p.extension.numConstraints) + ∑ v : Fin T'.numVertices, (U v).1.dim +
      4 * (Finset.univ.filter fun v : Fin T'.numVertices => attachmentKind T' v = 0).card := hcard
  have hgc := two_mul_card_energy_eq_zero_le_card_attach_ne_zero T' hT hN
  have hdimK : ∀ v, (T'.bubble v).codiffSelfDualKernelDim = (U v).1.dim + (if (T'.bubble v).energy = 0 then 0 else 5) + (U v).1.rotationIndicator := by
    intro v
    obtain ⟨-, -, -, -, -, hiff, h0, h1, -, -⟩ := hU v
    by_cases hm : (T'.bubble v).energy = 0
    · have hκ := hiff.1 hm
      rw [if_pos hm, h0 hκ, hκ]; simp [VertexKind.dim, VertexKind.rotationIndicator]
    · rw [if_neg hm]; exact h1 (fun e => hm (hiff.2 e))
  have hsum : ∑ v, (T'.bubble v).codiffSelfDualKernelDim = ∑ v, (U v).1.dim +
      5 * (Finset.univ.filter fun v : Fin T'.numVertices => ¬ (T'.bubble v).energy = 0).card + ∑ v, (U v).1.rotationIndicator := by
    rw [Finset.sum_congr rfl (fun v _ => hdimK v), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite]
    simp [Finset.sum_const, mul_comm]
  have hc1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T'.numVertices)))
    (fun v : Fin T'.numVertices => (T'.bubble v).energy = 0)
  have hc2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T'.numVertices)))
    (fun v : Fin T'.numVertices => attachmentKind T' v = 0)
  simp only [Finset.card_univ, Fintype.card_fin] at hc1 hc2
  have hR : T'.numVertices = 1 → (Finset.univ.filter fun v : Fin T'.numVertices => ¬ (T'.bubble v).energy = 0).card ≤
      ∑ v, (U v).1.rotationIndicator := by
    intro hn1
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨-, -, -, -, -, hiff, -, -, -, h9⟩ := hU v
    by_cases hm : (T'.bubble v).energy = 0
    · simp [hm]
    · simp only [hm, not_false_eq_true, if_true]
      rw [h9 hn1 (fun e => hm (hiff.2 e))]
  have hpos : 0 < T'.numVertices := Nat.pos_of_ne_zero hne
  have hc2' : (Finset.univ.filter fun v : Fin T'.numVertices => attachmentKind T' v = 0).card +
      (Finset.univ.filter fun v : Fin T'.numVertices => attachmentKind T' v ≠ 0).card = T'.numVertices := hc2
  rw [hdd]
  generalize (Finset.univ.filter fun v : Fin T'.numVertices => attachmentKind T' v = 0).card = F at hc2' ⊢
  generalize (Finset.univ.filter fun v : Fin T'.numVertices => attachmentKind T' v ≠ 0).card = NF at hc2' hgc
  generalize (Finset.univ.filter fun v : Fin T'.numVertices => (T'.bubble v).energy = 0).card = G at hc1 hgc
  generalize (Finset.univ.filter fun v : Fin T'.numVertices => ¬ (T'.bubble v).energy = 0).card = CH at hc1 hsum hR
  generalize ∑ v, (U v).1.rotationIndicator = R at hsum hR
  generalize ∑ v : Fin T'.numVertices, (U v).1.dim = D at hsum ⊢
  generalize ∑ v, (T'.bubble v).codiffSelfDualKernelDim = K at hsum hrank
  clear hcard hdd hdimK hc2 hU
  by_cases hn1 : T'.numVertices = 1
  · have := hR hn1
    omega
  · omega

end BubbleTreeCover
end MonopoleEquations
