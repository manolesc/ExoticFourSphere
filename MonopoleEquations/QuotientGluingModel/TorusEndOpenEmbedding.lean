import MonopoleEquations.QuotientGluingModel.RemovedCircleFoldGluing
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TorusEndBoxes
open MonopoleEquations.BubbleGluing

section
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

theorem isOpen_image_of_isLocalDiffeomorphAt {f : M → N} {W : Set M} (hW : IsOpen W)
    (hf : ∀ x ∈ W, IsLocalDiffeomorphAt I J ∞ f x) : IsOpen (f '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxW, rfl⟩
  obtain ⟨Φ, hx, hΦ⟩ := hf x hxW
  have h1 := Φ.toOpenPartialHomeomorph.image_mem_nhds hx
    (Filter.inter_mem (hW.mem_nhds hxW) (Φ.open_source.mem_nhds hx))
  have h2 : Φ.toOpenPartialHomeomorph x = f x := (hΦ hx).symm
  rw [h2] at h1
  refine Filter.mem_of_superset h1 ?_
  rintro _ ⟨y, ⟨hyW, hys⟩, rfl⟩
  exact ⟨y, hyW, hΦ hys⟩
end

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma pieceMap_eq_iff_relAfterSectors (M : QuotientModel g C X) {a b : LabeledPiece × ComplexTwoSpace} (ha : g.IsMiddlePoint a) (hb : g.IsMiddlePoint b) :
    M.pieceMap a.1 a.2 = M.pieceMap b.1 b.2 ↔ g.RelAfterSectors a b :=
  M.isQuotientPresentation.eq_iff_rel a.1 b.1 a.2 (mem_pieceDomain_of_middle ha.1 ha.2) b.2 (mem_pieceDomain_of_middle hb.1 hb.2)

lemma scaledLogNorm_circle_mul (u : Circle) (z : ℂ) : g.scaledLogNorm ((u : ℂ) * z) = g.scaledLogNorm z := by
  unfold GluingData.scaledLogNorm logNorm; rw [norm_mul, Circle.norm_coe, one_mul]

lemma middleImageOf_eq_iUnion (M : QuotientModel g C X) (Cn : LabeledPiece × ComplexTwoSpace → Prop) :
    M.middleImageOf Cn = ⋃ b : Bool,
      M.pieceMap (.middle, b) '' {u | u ∈ g.middleDomain ∧ 0 < g.sectorCutoff ((.middle, b), u) ∧ Cn ((.middle, b), u)} := by
  ext x
  constructor
  · rintro ⟨⟨⟨pc, b⟩, u⟩, ⟨ha1, ha2⟩, h3, hc, rfl⟩
    simp only at ha1; subst ha1
    exact mem_iUnion.mpr ⟨b, u, ⟨ha2, h3, hc⟩, rfl⟩
  · intro hx
    obtain ⟨b, u, ⟨hu, h3, hc⟩, rfl⟩ := mem_iUnion.mp hx
    exact ⟨((.middle, b), u), ⟨rfl, hu⟩, h3, hc, rfl⟩

lemma isOpen_middleImageOf (M : QuotientModel g C X) (Cn : LabeledPiece × ComplexTwoSpace → Prop)
    (hO : ∀ b : Bool, IsOpen {u | u ∈ g.middleDomain ∧ 0 < g.sectorCutoff ((.middle, b), u) ∧ Cn ((.middle, b), u)}) :
    IsOpen (M.middleImageOf Cn) := by
  rw [middleImageOf_eq_iUnion]
  refine isOpen_iUnion fun b => isOpen_image_of_isLocalDiffeomorphAt (I := modelComplexTwoSpace) (J := 𝓡 4) (hO b) fun u hu => ?_
  exact M.isQuotientPresentation.isLocalDiffeomorphAt (.middle, b) u hu.1

lemma continuousOn_min {f h : ComplexTwoSpace → ℝ} {s : Set ComplexTwoSpace} (hf : ContinuousOn f s) (hh : ContinuousOn h s) :
    ContinuousOn (fun u => min (f u) (h u)) s :=
  continuous_min.comp_continuousOn (hf.prodMk hh)

lemma isOpen_middleImage (hOU : IsOpen g.middleDomain) (hC : g.RelClassDescription) (M : QuotientModel g C X) : IsOpen M.middleImage := by
  refine isOpen_middleImageOf M _ fun b => ?_
  have := (hC.continuousOn_sectorCutoff b).isOpen_inter_preimage hOU (isOpen_Ioi (a := (0 : ℝ)))
  convert this using 1
  ext u; simp

lemma isOpen_middleImageOffFoldAxis (hT : g.TopologicalProperties) (hOU : IsOpen g.middleDomain) (hC : g.RelClassDescription) (M : QuotientModel g C X) :
    IsOpen M.middleImageOffFoldAxis := by
  have hR : ∀ D, ContinuousOn (g.truncLogRadius D 1) g.middleDomain := fun D =>
    (hT.continuousOn_truncLogRadius D 1 (by norm_num)).mono middleDomain_subset_setOfLogRadiusGe
  refine isOpen_middleImageOf M _ fun b => ?_
  have c1 := (hC.continuousOn_sectorCutoff b).isOpen_inter_preimage hOU (isOpen_Ioi (a := (0 : ℝ)))
  have cw : ContinuousOn (fun u => g.horizontalMinLogRadius u) g.middleDomain := continuousOn_min (hR .horizontal) (hR .horizontalNegDeck)
  have e2 : (fun u => g.foldCutoff ((.middle, b), u)) = fun u => min (min (g.truncLogRadius .verticalDeck 1 u)
      (g.truncLogRadius .verticalInv 1 u)) (min (g.truncLogRadius .horizontalNeg 1 u) (g.truncLogRadius .horizontalDeck 1 u)) := funext fun u => foldCutoff_of_middle rfl
  have c2 : ContinuousOn (fun u => g.foldCutoff ((.middle, b), u)) g.middleDomain := by
    rw [e2]
    exact continuousOn_min (continuousOn_min (hR .verticalDeck) (hR .verticalInv)) (continuousOn_min (hR .horizontalNeg) (hR .horizontalDeck))
  have o1 := cw.isOpen_inter_preimage hOU (isOpen_compl_singleton (x := (0 : ℝ)))
  have o2 := c2.isOpen_inter_preimage hOU (isOpen_compl_singleton (x := (0 : ℝ)))
  convert c1.inter (o1.union o2) using 1
  ext u
  simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, mem_union, mem_compl_iff,
    mem_singleton_iff]
  tauto

lemma normalizedTubeChart_eq_of_pieceMap_eq (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (hC : g.RelClassDescription)
    (hG : ∀ D W, IsTubeFold g D W → IsInvolutiveStripFold g D W) (M : QuotientModel g C X) {i j : Bool}
    (hsubi : g.torusEndNeighborhood (boxFace i) (boxIndex i) ⊆ g.tubeStrip (boxFace i) 1) (hsubj : g.torusEndNeighborhood (boxFace j) (boxIndex j) ⊆ g.tubeStrip (boxFace j) 1)
    {p q : ComplexTwoSpace} (hp : p ∈ g.torusEndNeighborhood (boxFace i) (boxIndex i)) (hq : q ∈ g.torusEndNeighborhood (boxFace j) (boxIndex j))
    (h : M.pieceMap (.middle, true) (g.normalizedTubeChart (boxFace i) p) = M.pieceMap (.middle, true) (g.normalizedTubeChart (boxFace j) q)) :
    g.normalizedTubeChart (boxFace i) p = g.normalizedTubeChart (boxFace j) q := by
  have bp := isBoxPoint_normalizedTubeChart hS hM hN i hsubi hp
  have bq := isBoxPoint_normalizedTubeChart hS hM hN j hsubj hq
  have hR := (pieceMap_eq_iff_relAfterSectors M (a := ((.middle, true), g.normalizedTubeChart (boxFace i) p)) (b := ((.middle, true), g.normalizedTubeChart (boxFace j) q))
    ⟨rfl, bp.1⟩ ⟨rfl, bq.1⟩).mp h
  have hR2 := (hC.relAfterSectors_iff_relAfterFolds _ _ ⟨rfl, bp.1⟩ ⟨rfl, bq.1⟩).mp hR
  exact congrArg Prod.snd (eq_of_relAfterFolds_of_isBoxPoint hM hN hC hG rfl rfl bp bq hR2)

lemma isOpenEmbedding_pieceMap_torusEndNeighborhood (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (hC : g.RelClassDescription)
    (hG : ∀ D W, IsTubeFold g D W → IsInvolutiveStripFold g D W) (M : QuotientModel g C X) (i : Bool)
    (hsub : g.torusEndNeighborhood (boxFace i) (boxIndex i) ⊆ g.tubeStrip (boxFace i) 1) (hopen : IsOpen (g.torusEndNeighborhood (boxFace i) (boxIndex i))) :
    Topology.IsOpenEmbedding
      (fun p : ↥(g.torusEndNeighborhood (boxFace i) (boxIndex i)) => M.pieceMap (.middle, true) (g.normalizedTubeChart (boxFace i) p.1)) := by
  have hMt : ∀ p ∈ g.torusEndNeighborhood (boxFace i) (boxIndex i), g.normalizedTubeChart (boxFace i) p ∈ g.middleDomain :=
    fun p hp => (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM (hsub hp)).2
  have hca : ∀ p ∈ g.torusEndNeighborhood (boxFace i) (boxIndex i),
      ContinuousAt (fun p => M.pieceMap (.middle, true) (g.normalizedTubeChart (boxFace i) p)) p := by
    intro p hp
    exact ContinuousAt.comp (f := g.normalizedTubeChart (boxFace i)) (g := M.pieceMap (.middle, true))
      ((M.isQuotientPresentation.isLocalDiffeomorphAt (.middle, true) _ (hMt p hp)).contMDiffAt.continuousAt)
      (continuousAt_of_isSmoothLocalDiffeomorphAt (hS.isSmoothLocalDiffeomorphAt_normalizedTubeChart (boxFace i) p hp.1))
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_iff_continuousAt.mpr fun p =>
      (hca p.1 p.2).comp continuous_subtype_val.continuousAt
  · intro p q h
    exact Subtype.ext ((hS.injOn_normalizedTubeChart (boxFace i)) p.2.1 q.2.1 (normalizedTubeChart_eq_of_pieceMap_eq hS hM hN hC hG M hsub hsub p.2 q.2 h))
  · intro W hW
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.mp hW
    have e : (fun p : ↥(g.torusEndNeighborhood (boxFace i) (boxIndex i)) => M.pieceMap (.middle, true) (g.normalizedTubeChart (boxFace i) p.1)) ''
        (Subtype.val ⁻¹' W') =
          M.pieceMap (.middle, true) '' (g.normalizedTubeChart (boxFace i) '' (g.torusEndNeighborhood (boxFace i) (boxIndex i) ∩ W')) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p.1, ⟨p.2, hp⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩; exact ⟨⟨p, hp1⟩, hp2, rfl⟩
    rw [e]
    refine isOpen_image_of_isLocalDiffeomorphAt (I := modelComplexTwoSpace) (J := 𝓡 4)
      (hS.isOpen_image_normalizedTubeChart _ _ (hopen.inter hW') (fun p hp => hp.1.1)) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact M.isQuotientPresentation.isLocalDiffeomorphAt (.middle, true) _ (hMt p hp.1)

end MonopoleEquations.TorusEndBoxes
