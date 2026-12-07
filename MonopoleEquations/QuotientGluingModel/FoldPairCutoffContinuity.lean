import MonopoleEquations.QuotientGluingModel.FoldPairCutoffPositiveImage
open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FoldCutoffExcision

section
variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem continuousOn_min {f f' : ComplexTwoSpace → ℝ} {s : Set ComplexTwoSpace} (hf : ContinuousOn f s) (hg : ContinuousOn f' s) :
    ContinuousOn (fun x => min (f x) (f' x)) s := hf.inf hg

theorem isOpen_middleImageOf (M : QuotientModel g C X) (Cn : LabeledPiece × ComplexTwoSpace → Prop)
    (hO : ∀ b : Bool, IsOpen {u | u ∈ g.middleDomain ∧ 0 < g.sectorCutoff ((.middle, b), u) ∧ Cn ((.middle, b), u)}) :
    IsOpen (M.middleImageOf Cn) := by
  have : M.middleImageOf Cn = ⋃ b : Bool,
      M.pieceMap (.middle, b) '' {u | u ∈ g.middleDomain ∧ 0 < g.sectorCutoff ((.middle, b), u) ∧ Cn ((.middle, b), u)} := by
    ext x
    simp only [QuotientModel.middleImageOf, mem_iUnion, mem_image]
    constructor
    · rintro ⟨⟨⟨l, b⟩, u⟩, ⟨hl, hu⟩, h3, hc, rfl⟩
      dsimp only at hl hu; subst hl
      exact ⟨b, u, ⟨hu, h3, hc⟩, rfl⟩
    · rintro ⟨b, u, ⟨hu, h3, hc⟩, rfl⟩
      exact ⟨((.middle, b), u), ⟨rfl, hu⟩, h3, hc, rfl⟩
  rw [this]
  exact isOpen_iUnion fun b => isOpen_image_of_map_nhds_eq (hO b) fun u hu =>
    map_nhds_eq_of_isLocalDiffeomorphAt (M.isQuotientPresentation.isLocalDiffeomorphAt (.middle, b) u hu.1)

theorem middleDomain_subset_setOfLogRadiusGe (g : GluingData) : g.middleDomain ⊆ g.setOfLogRadiusGe (-50) := fun u hu =>
  ⟨hu.1, fun D p hp he => by linarith [hu.2.1 D p hp he]⟩

theorem continuousOn_truncLogRadius (hT : g.TopologicalProperties) (D : TubeFace) : ContinuousOn (g.truncLogRadius D 1) g.middleDomain :=
  (hT.continuousOn_truncLogRadius D 1 (by norm_num)).mono (middleDomain_subset_setOfLogRadiusGe g)

theorem continuousOn_pairGluingCutoff (hT : g.TopologicalProperties) (b : Bool) : ContinuousOn (fun u => g.pairGluingCutoff ((.middle, b), u)) g.middleDomain := by
  have : (fun u => g.pairGluingCutoff ((.middle, b), u)) = fun u =>
      min (min (g.truncLogRadius .horizontal 1 u) (g.truncLogRadius .horizontalNegDeck 1 u)) (min (g.truncLogRadius .verticalInvDeck 1 u) (g.truncLogRadius .vertical 1 u)) :=
    funext fun u => pairGluingCutoff_middle_eq g b u
  rw [this]
  exact continuousOn_min (continuousOn_min (continuousOn_truncLogRadius hT _) (continuousOn_truncLogRadius hT _)) (continuousOn_min (continuousOn_truncLogRadius hT _) (continuousOn_truncLogRadius hT _))

theorem continuousOn_foldCutoff (hT : g.TopologicalProperties) (b : Bool) : ContinuousOn (fun u => g.foldCutoff ((.middle, b), u)) g.middleDomain := by
  have : (fun u => g.foldCutoff ((.middle, b), u)) = fun u =>
      min (min (g.truncLogRadius .verticalDeck 1 u) (g.truncLogRadius .verticalInv 1 u)) (min (g.truncLogRadius .horizontalNeg 1 u) (g.truncLogRadius .horizontalDeck 1 u)) :=
    funext fun u => foldCutoff_middle_eq g b u
  rw [this]
  exact continuousOn_min (continuousOn_min (continuousOn_truncLogRadius hT _) (continuousOn_truncLogRadius hT _)) (continuousOn_min (continuousOn_truncLogRadius hT _) (continuousOn_truncLogRadius hT _))

theorem isOpen_middleDomain_inter_two_pos {g1 g2 : ComplexTwoSpace → ℝ} (hMt : IsOpen g.middleDomain) (h1 : ContinuousOn g1 g.middleDomain)
    (h2 : ContinuousOn g2 g.middleDomain) : IsOpen {u | u ∈ g.middleDomain ∧ 0 < g1 u ∧ 0 < g2 u} := by
  have := (continuousOn_min h1 h2).isOpen_inter_preimage hMt (isOpen_Ioi (a := (0 : ℝ)))
  convert this using 1
  ext u; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, lt_min_iff]

theorem isOpen_middleDomain_inter_three_pos {g1 g2 g3 : ComplexTwoSpace → ℝ} (hMt : IsOpen g.middleDomain) (h1 : ContinuousOn g1 g.middleDomain)
    (h2 : ContinuousOn g2 g.middleDomain) (h3 : ContinuousOn g3 g.middleDomain) :
    IsOpen {u | u ∈ g.middleDomain ∧ 0 < g1 u ∧ 0 < g2 u ∧ 0 < g3 u} := by
  have := (continuousOn_min (continuousOn_min h1 h2) h3).isOpen_inter_preimage hMt (isOpen_Ioi (a := (0 : ℝ)))
  convert this using 1
  ext u; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, lt_min_iff]; tauto

theorem isRotationInvariant_diff_scaledLogNorm_eq_zero {S : Set ComplexTwoSpace} (h : IsRotationInvariant S) : IsRotationInvariant (S \ (S ∩ {p | g.scaledLogNorm p.1 = 0})) := by
  intro p hp
  obtain ⟨h0, hr⟩ := h p hp.1
  refine ⟨h0, fun u => ⟨hr u, fun hm => hp.2 ⟨hp.1, ?_⟩⟩⟩
  have := hm.2
  simp only [mem_ofPred_eq, GluingData.scaledLogNorm, logNorm, norm_mul, Circle.norm_coe, one_mul] at this ⊢
  exact this

end
end MonopoleEquations.FoldCutoffExcision
