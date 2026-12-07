import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.AdaptedChartCellAttachment
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.SublevelRelativeHomology
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Function Filter Topology Metric CategoryTheory
open scoped Manifold ContDiff Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

universe v u

variable (Cat : Type u) [Category.{v} Cat] [Abelian Cat] [Limits.HasCoproducts.{0} Cat] (R : Cat)
  {n : ℕ} {C : ManifoldTriad.{0} n} (T : C.NondegenerateHeightFunction)
  {S : GradientSlabData (𝓡 (n + 1)) (ManifoldInterior n C.total)}
  {p : ManifoldInterior n C.total} {lam : ℕ} (Ψ : S.AdaptedChart p lam) (hlam : lam = negativeIndex (secondDeriv (𝓡 (n + 1)) S.heightFunction p)) {ε : ℝ} (hε : 0 < ε)
  (hball : {y : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ | sumSq y ≤ 2 * ε} ⊆ Ψ.chart.target)

namespace NondegenerateHeightFunction

lemma isCompact_heightFunction_preimage_Icc (hF : S.heightFunction = T.toFun ∘ Subtype.val) (hl : 0 < S.heightFunction p - ε) (hu : S.heightFunction p + ε < 1) : IsCompact (S.heightFunction ⁻¹' Icc (S.heightFunction p - ε) (S.heightFunction p + ε)) := by
  have h := isCompact_preimage_comp_interior_val_Icc (n := n) T.contMDiff.continuous T.toFun_eq_zero_or_eq_one_of_mem_boundary hl hu
  rwa [← hF] at h

def descendingDiscToSublevel (hF : S.heightFunction = T.toFun ∘ Subtype.val) {a : ℝ} (A : S.CriticalPointAboveLevel p a) (ha : S.RegularInteriorLevel a) (haε : a < S.heightFunction p - ε) (u : disk lam) :
    ↥(T.toFun ⁻¹' Iic (S.heightFunction p + ε)) :=
  ⟨(Ψ.descendingDiscPairMap hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith) u : ↥(sublevelSet S.heightFunction (S.heightFunction p + ε))).1.1, by
    have h : S.heightFunction (Ψ.descendingDiscPairMap hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith) u).1 ≤ S.heightFunction p + ε :=
      (Ψ.descendingDiscPairMap hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith) u).2
    have hFx := congrFun hF (Ψ.descendingDiscPairMap hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith) u).1
    rw [hFx] at h
    exact h⟩

def descendingDiscMapToSublevel (hF : S.heightFunction = T.toFun ∘ Subtype.val) {a : ℝ} (A : S.CriticalPointAboveLevel p a) (ha : S.RegularInteriorLevel a) (haε : a < S.heightFunction p - ε) :
    C(disk lam, ↥(T.toFun ⁻¹' Iic (S.heightFunction p + ε))) :=
  ⟨descendingDiscToSublevel T Ψ hlam hε hball hF A ha haε, (continuous_subtype_val.comp (continuous_subtype_val.comp
    (Ψ.descendingDiscPairMap hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith)).continuous)).subtype_mk _⟩

@[simp] lemma descendingDiscMapToSublevel_apply_coe (hF : S.heightFunction = T.toFun ∘ Subtype.val) {a : ℝ} (A : S.CriticalPointAboveLevel p a) (ha : S.RegularInteriorLevel a)
    (haε : a < S.heightFunction p - ε) (u : disk lam) :
    ((descendingDiscMapToSublevel T Ψ hlam hε hball hF A ha haε u : ↥(T.toFun ⁻¹' Iic (S.heightFunction p + ε))) : C.total) = (Ψ.descendingDisc hlam hε hball a u.1).1 := rfl

lemma descendingDiscMapToSublevel_mapsTo (hF : S.heightFunction = T.toFun ∘ Subtype.val) {a : ℝ} (A : S.CriticalPointAboveLevel p a) (ha : S.RegularInteriorLevel a) (haε : a < S.heightFunction p - ε) :
    MapsTo (descendingDiscMapToSublevel T Ψ hlam hε hball hF A ha haε) (diskBoundary lam) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (S.heightFunction p - ε))) := fun u hu => by
  have h : S.heightFunction (Ψ.descendingDiscPairMap hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith) u).1 ≤ S.heightFunction p - ε :=
    Ψ.descendingDiscPairMap_mapsTo_sublevelSet hlam hε hball A ha haε hu
  have hFx := congrFun hF (Ψ.descendingDiscPairMap hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith) u).1
  rw [hFx] at h
  exact h

section

def totalCell : Set C.total := Subtype.val '' (Ψ.toCriticalPassageData hlam hε hball).descendingCellSet

lemma isCompact_totalCell : IsCompact (totalCell Ψ hlam hε hball : Set C.total) :=
  ((Ψ.toCriticalPassageData hlam hε hball).isCompact_descendingCellSet).image continuous_subtype_val

def cellSetHomeomorphTotalCell : ↥(Ψ.toCriticalPassageData hlam hε hball).descendingCellSet ≃ₜ ↥(totalCell Ψ hlam hε hball : Set C.total) := by
  have : CompactSpace ↥(Ψ.toCriticalPassageData hlam hε hball).descendingCellSet := isCompact_iff_compactSpace.1 (Ψ.toCriticalPassageData hlam hε hball).isCompact_descendingCellSet
  refine Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x => ⟨x.1.1, mem_image_of_mem _ x.2⟩) ⟨fun x y hxy => ?_, fun y => ?_⟩) ?_
  · exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥(totalCell Ψ hlam hε hball : Set C.total) => (z : C.total)) hxy))
  · obtain ⟨x, hx, hxy⟩ := y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

@[simp] lemma cellSetHomeomorphTotalCell_apply_coe (x : ↥(Ψ.toCriticalPassageData hlam hε hball).descendingCellSet) :
    ((cellSetHomeomorphTotalCell Ψ hlam hε hball x : ↥(totalCell Ψ hlam hε hball : Set C.total)) : C.total) = x.1.1 := rfl

lemma cellSetHomeomorphTotalCell_symm_coe (x : ↥(totalCell Ψ hlam hε hball : Set C.total)) :
    (((cellSetHomeomorphTotalCell Ψ hlam hε hball).symm x : ↥(Ψ.toCriticalPassageData hlam hε hball).descendingCellSet) : ManifoldInterior n C.total).1 = x := by
  have h := cellSetHomeomorphTotalCell_apply_coe Ψ hlam hε hball ((cellSetHomeomorphTotalCell Ψ hlam hε hball).symm x)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

lemma totalCell_mem_sublevel_iff_mem_sphere (hF : S.heightFunction = T.toFun ∘ Subtype.val) (x : ↥(totalCell Ψ hlam hε hball : Set C.total)) :
    (x : C.total) ∈ T.toFun ⁻¹' Iic (S.heightFunction p - ε) ↔
      ((((cellSetHomeomorphTotalCell Ψ hlam hε hball).symm.trans (Ψ.toCriticalPassageData hlam hε hball).descendingCellHomeomorphClosedBall) x).1 : EuclideanSpace ℝ (Fin lam)) ∈
        sphere (0 : EuclideanSpace ℝ (Fin lam)) 1 := by
  have h1 := (Ψ.toCriticalPassageData hlam hε hball).mem_sublevelSet_iff_norm_eq_one ((cellSetHomeomorphTotalCell Ψ hlam hε hball).symm x)
  rw [← cellSetHomeomorphTotalCell_symm_coe Ψ hlam hε hball x]
  have hFx := congrFun hF (((cellSetHomeomorphTotalCell Ψ hlam hε hball).symm x : ↥(Ψ.toCriticalPassageData hlam hε hball).descendingCellSet) : ManifoldInterior n C.total)
  simp only [Function.comp] at hFx
  rw [mem_preimage, mem_Iic, ← hFx]
  exact h1

def totalCellAttachment (hF : S.heightFunction = T.toFun ∘ Subtype.val) : ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.ClosedCellAttachment ↥(T.toFun ⁻¹' Iic (S.heightFunction p - ε) ∪ totalCell Ψ hlam hε hball)
    (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (S.heightFunction p - ε))) (Subtype.val ⁻¹' totalCell Ψ hlam hε hball) lam :=
  (CWComplex.cellAttachmentOfUnion (isClosed_le T.contMDiff.continuous continuous_const) (isCompact_totalCell Ψ hlam hε hball).isClosed
    ((cellSetHomeomorphTotalCell Ψ hlam hε hball).symm.trans (Ψ.toCriticalPassageData hlam hε hball).descendingCellHomeomorphClosedBall) (totalCell_mem_sublevel_iff_mem_sphere T Ψ hlam hε hball hF)).toHomotopyTheory

@[simp] lemma totalCellAttachment_characteristicMap_coe (hF : S.heightFunction = T.toFun ∘ Subtype.val) (u : disk lam) :
    (((totalCellAttachment T Ψ hlam hε hball hF).characteristicMap u : ↥(T.toFun ⁻¹' Iic (S.heightFunction p - ε) ∪ totalCell Ψ hlam hε hball)) : C.total) =
      ((Ψ.toCriticalPassageData hlam hε hball).descendingCellOfRescaledCoords u.1).1 := by
  rw [ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.ClosedCellAttachment.characteristicMap_apply]
  exact cellSetHomeomorphTotalCell_symm_coe Ψ hlam hε hball _ ▸ rfl

def totalCellHomotopyEquiv (hF : S.heightFunction = T.toFun ∘ Subtype.val) (honly : ∀ x, IsCriticalPoint (𝓡 (n + 1)) S.heightFunction x → S.heightFunction x ∈ Icc (S.heightFunction p - ε) (S.heightFunction p + ε) → x = p)
    (hl : 0 < S.heightFunction p - ε) (hu : S.heightFunction p + ε < 1) :
    { G : ContinuousMap.HomotopyEquiv ↥(T.toFun ⁻¹' Iic (S.heightFunction p - ε) ∪ totalCell Ψ hlam hε hball) ↥(T.toFun ⁻¹' Iic (S.heightFunction p + ε)) //
      ∀ x, (G.toFun x : C.total) = x } := by
  classical
  let D := Ψ.toCriticalPassageData hlam hε hball
  have hK := NondegenerateHeightFunction.isCompact_heightFunction_preimage_Icc T (S := S) (p := p) (ε := ε) hF hl hu
  let hdef := D.exists_deformationRetraction_onto_cellUnion S.contMDiff_heightFunction honly hK
  let Hd := hdef.choose
  have hHd := hdef.choose_spec
  have hsub : ∀ t : ℝ, sublevelSet S.heightFunction t = sublevelSet (T.toFun ∘ Subtype.val) t := fun t => by rw [hF]
  let Hd' : C(unitInterval × ↥(sublevelSet (T.toFun ∘ Subtype.val) (S.heightFunction p + ε)), ManifoldInterior n C.total) :=
    Hd.comp ⟨fun q => (q.1, ⟨q.2.1, by rw [hsub]; exact q.2.2⟩), by fun_prop⟩
  have hl' : 0 < S.heightFunction p - ε := hl
  have hsubmem : ∀ (t : ℝ) (x : ManifoldInterior n C.total), x ∈ sublevelSet S.heightFunction t ↔ x ∈ sublevelSet (T.toFun ∘ Subtype.val) t :=
    fun t x => by rw [hsub]
  have hmem : ∀ y : ↥(sublevelSet (T.toFun ∘ Subtype.val) (S.heightFunction p + ε)), (y.1 : ManifoldInterior n C.total) ∈ sublevelSet S.heightFunction (S.heightFunction p + ε) :=
    fun y => (hsubmem _ _).2 y.2
  have hHd'0 : ∀ y, Hd' (0, y) = y.1 := fun y => hHd.1 ⟨y.1, hmem y⟩
  have hHd'le : ∀ t y, T.toFun (Hd' (t, y)) ≤ S.heightFunction p + ε := fun t y => by
    have h1 := hHd.2.1 t ⟨y.1, hmem y⟩
    have h2 : S.heightFunction (Hd (t, ⟨y.1, hmem y⟩)) = T.toFun (Hd (t, ⟨y.1, hmem y⟩)).1 := congrFun hF _
    show T.toFun (Hd (t, ⟨y.1, hmem y⟩)).1 ≤ S.heightFunction p + ε
    linarith
  have hHd'1 : ∀ y, Hd' (1, y) ∈ sublevelSet (T.toFun ∘ Subtype.val) (S.heightFunction p - ε) ∪ D.descendingCellSet := fun y =>
    (hHd.2.2.1 ⟨y.1, hmem y⟩).imp (hsubmem _ _).1 id
  have hHd'eq : ∀ t y, y.1 ∈ sublevelSet (T.toFun ∘ Subtype.val) (S.heightFunction p - ε) ∪ D.descendingCellSet → Hd' (t, y) = y.1 := fun t y hy =>
    hHd.2.2.2 t ⟨y.1, hmem y⟩ (hy.imp (hsubmem _ _).2 id)
  let hK₂ := T.exists_extend_deformation_bounded (eM := D.descendingCellSet) (u := S.heightFunction p + ε) (l := S.heightFunction p - ε) hl' hu Hd'
    hHd'0 hHd'le hHd'1 hHd'eq
  let K₂ := hK₂.choose
  have hK := hK₂.choose_spec
  have hZsub : T.toFun ⁻¹' Iic (S.heightFunction p - ε) ∪ totalCell Ψ hlam hε hball ⊆ T.toFun ⁻¹' Iic (S.heightFunction p + ε) := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact show T.toFun x ≤ S.heightFunction p + ε from le_trans (mem_Iic.1 hx) (by linarith)
    · have := D.descendingCell_subset_sublevelSet hy
      show T.toFun y.1 ≤ S.heightFunction p + ε
      have hFy := congrFun hF y; simp only [Function.comp] at hFy; rw [← hFy]; exact this
  exact NondegenerateHeightFunction.homotopyEquivOfStrongDeformationRetract hZsub K₂ hK.1 (fun t y => hK.2.1 t y) hK.2.2.1 hK.2.2.2

end

section

def relHomologyDiskIsoSublevelPair (hF : S.heightFunction = T.toFun ∘ Subtype.val) (honly : ∀ x, IsCriticalPoint (𝓡 (n + 1)) S.heightFunction x → S.heightFunction x ∈ Icc (S.heightFunction p - ε) (S.heightFunction p + ε) → x = p)
    (hl : 0 < S.heightFunction p - ε) (hu : S.heightFunction p + ε < 1) (k : ℕ) : relativeSingularHomologyDisk Cat R lam k ≅
    relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic (S.heightFunction p + ε))) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (S.heightFunction p - ε)))) k :=
  (totalCellAttachment T Ψ hlam hε hball hF).relativeHomologyDiskIso Cat R k ≪≫
    relativeSingularHomologyIsoOfInclusionHomotopyEquiv Cat R subset_union_left
      (fun x (hx : T.toFun x ≤ _) => show T.toFun x ≤ S.heightFunction p + ε by linarith) (totalCellHomotopyEquiv T Ψ hlam hε hball hF honly hl hu).1
      (totalCellHomotopyEquiv T Ψ hlam hε hball hF honly hl hu).2 k

def cellToSublevel (hF : S.heightFunction = T.toFun ∘ Subtype.val) (u : disk lam) : ↥(T.toFun ⁻¹' Iic (S.heightFunction p + ε)) :=
  ⟨((Ψ.toCriticalPassageData hlam hε hball).descendingCellOfRescaledCoords u.1).1, by
    have h := (Ψ.toCriticalPassageData hlam hε hball).descendingCell_subset_sublevelSet
      ((Ψ.toCriticalPassageData hlam hε hball).descendingCellOfRescaledCoords_mem_descendingCell (mem_closedBall_zero_iff.1 u.2))
    have hFx := congrFun hF ((Ψ.toCriticalPassageData hlam hε hball).descendingCellOfRescaledCoords u.1)
    show T.toFun _ ≤ S.heightFunction p + ε
    simp only [Function.comp] at hFx; rw [← hFx]; exact h⟩

def cellMapToSublevel (hF : S.heightFunction = T.toFun ∘ Subtype.val) : C(disk lam, ↥(T.toFun ⁻¹' Iic (S.heightFunction p + ε))) :=
  ⟨cellToSublevel T Ψ hlam hε hball hF, (continuous_subtype_val.comp ((Ψ.toCriticalPassageData hlam hε hball).continuousOn_descendingCellOfRescaledCoords.comp_continuous
    continuous_subtype_val fun u => u.2)).subtype_mk _⟩

lemma cellMapToSublevel_mapsTo (hF : S.heightFunction = T.toFun ∘ Subtype.val) : MapsTo (cellMapToSublevel T Ψ hlam hε hball hF) (diskBoundary lam) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (S.heightFunction p - ε))) :=
  fun u hu => by
  have hu1 : ‖(u : EuclideanSpace ℝ (Fin lam))‖ = 1 := hu
  have hFx := congrFun hF ((Ψ.toCriticalPassageData hlam hε hball).descendingCellOfRescaledCoords u.1)
  show T.toFun ((Ψ.toCriticalPassageData hlam hε hball).descendingCellOfRescaledCoords u.1).1 ≤ S.heightFunction p - ε
  simp only [Function.comp] at hFx
  rw [← hFx, (Ψ.toCriticalPassageData hlam hε hball).apply_descendingCellOfRescaledCoords hu1.le, hu1]; linarith

theorem relHomologyDiskIsoSublevelPair_hom (hF : S.heightFunction = T.toFun ∘ Subtype.val) (honly : ∀ x, IsCriticalPoint (𝓡 (n + 1)) S.heightFunction x → S.heightFunction x ∈ Icc (S.heightFunction p - ε) (S.heightFunction p + ε) → x = p)
    (hl : 0 < S.heightFunction p - ε) (hu : S.heightFunction p + ε < 1) (k : ℕ) : (relHomologyDiskIsoSublevelPair Cat R T Ψ hlam hε hball hF honly hl hu k).hom =
    relativeSingularHomologyMapOfMapsTo Cat R (cellMapToSublevel T Ψ hlam hε hball hF) (cellMapToSublevel_mapsTo T Ψ hlam hε hball hF) k := by
  rw [relHomologyDiskIsoSublevelPair, Iso.trans_hom, ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.ClosedCellAttachment.relativeHomologyDiskIso_hom]
  unfold CriticalPointTheory.relativeSingularHomologyIsoOfInclusionHomotopyEquiv
  simp only [relativeSingularHomologyIsoOfHomologyIso_hom]
  set G := totalCellHomotopyEquiv T Ψ hlam hε hball hF honly hl hu with hGdef
  have hc := relativeSingularHomologyMap_comp Cat R
    (i := subspaceInclusion (TopCat.of (disk lam)) (diskBoundary lam))
    (i' := ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.ClosedCellAttachment.baseInclusion
      (A := (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (S.heightFunction p - ε)) : Set ↥(T.toFun ⁻¹' Iic (S.heightFunction p - ε) ∪ totalCell Ψ hlam hε hball))))
    (i'' := subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic (S.heightFunction p + ε))) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (S.heightFunction p - ε))))
    (fA := restrictMapsToHom (totalCellAttachment T Ψ hlam hε hball hF).characteristicMap (totalCellAttachment T Ψ hlam hε hball hF).characteristicMap_mapsTo_diskBoundary)
    (fX := TopCat.ofHom (totalCellAttachment T Ψ hlam hε hball hF).characteristicMap) (w := subspaceInclusion_comp_ofHom _ _)
    (gA := restrictMapsToHom G.1.toFun (CriticalPointTheory.homotopyEquiv_mapsTo_preimage_val_of_coe_eq (A₀ := T.toFun ⁻¹' Iic (S.heightFunction p - ε)) G.1 G.2))
    (gX := TopCat.ofHom G.1.toFun) (w' := subspaceInclusion_comp_ofHom _ _) (w'' := rfl) (k := k)
  refine hc.trans ?_
  refine relativeSingularHomologyMap_congr Cat R _ _ ?_ ?_ _ _ k
  · apply TopCat.ext; intro u; apply Subtype.ext; apply Subtype.ext
    exact (G.2 _).trans (totalCellAttachment_characteristicMap_coe T Ψ hlam hε hball hF u)
  · apply TopCat.ext; intro u; apply Subtype.ext
    exact (G.2 _).trans (totalCellAttachment_characteristicMap_coe T Ψ hlam hε hball hF u)

variable {a : ℝ} (A : S.CriticalPointAboveLevel p a) (ha : S.RegularInteriorLevel a) (haε : a < S.heightFunction p - ε)

def discShrinkToSublevel (hF : S.heightFunction = T.toFun ∘ Subtype.val) (q : unitInterval × disk lam) : ↥(T.toFun ⁻¹' Iic (S.heightFunction p + ε)) :=
  ⟨(Ψ.descendingDiscShrinkHomotopy hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith) q).1.1, by
    have h : S.heightFunction (Ψ.descendingDiscShrinkHomotopy hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith) q).1 ≤ S.heightFunction p + ε :=
      (Ψ.descendingDiscShrinkHomotopy hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith) q).2
    have hFx := congrFun hF (Ψ.descendingDiscShrinkHomotopy hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith) q).1
    rw [hFx] at h; exact h⟩

def descendingDiscHomotopyCellMap (hF : S.heightFunction = T.toFun ∘ Subtype.val) : (descendingDiscMapToSublevel T Ψ hlam hε hball hF A ha haε).Homotopy (cellMapToSublevel T Ψ hlam hε hball hF) where
  toFun := discShrinkToSublevel T Ψ hlam hε hball A ha haε hF
  continuous_toFun := (continuous_subtype_val.comp (continuous_subtype_val.comp
    (Ψ.descendingDiscShrinkHomotopy hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith)).continuous)).subtype_mk _
  map_zero_left u := by
    apply Subtype.ext
    show (Ψ.descendingDiscShrinkHomotopy hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith) (0, u)).1.1 =
      (Ψ.descendingDiscPairMap hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith) u).1.1
    rw [Ψ.descendingDiscShrinkHomotopy_zero hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith) u]
  map_one_left u := by
    apply Subtype.ext
    show (Ψ.descendingDiscShrinkHomotopy hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith) (1, u)).1.1 = ((Ψ.toCriticalPassageData hlam hε hball).descendingCellOfRescaledCoords u.1).1
    rw [Ψ.descendingDiscShrinkHomotopy_one hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith) u]

theorem homologyMap_descendingDiscMapToSublevel_eq (hF : S.heightFunction = T.toFun ∘ Subtype.val) (honly : ∀ x, IsCriticalPoint (𝓡 (n + 1)) S.heightFunction x → S.heightFunction x ∈ Icc (S.heightFunction p - ε) (S.heightFunction p + ε) → x = p)
    (hl : 0 < S.heightFunction p - ε) (hu : S.heightFunction p + ε < 1) (k : ℕ) :
    relativeSingularHomologyMapOfMapsTo Cat R (descendingDiscMapToSublevel T Ψ hlam hε hball hF A ha haε) (descendingDiscMapToSublevel_mapsTo T Ψ hlam hε hball hF A ha haε) k =
      (relHomologyDiskIsoSublevelPair Cat R T Ψ hlam hε hball hF honly hl hu k).hom := by
  rw [relHomologyDiskIsoSublevelPair_hom]
  refine relativeSingularHomologyMapOfMapsTo_eq_of_homotopy Cat R _ _ _ _ (descendingDiscHomotopyCellMap T Ψ hlam hε hball A ha haε hF) (fun s u hu' => ?_) k
  have h := Ψ.heightFunction_descendingDiscShrinkHomotopy_le hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith) s hu'
  have hFx := congrFun hF (Ψ.descendingDiscShrinkHomotopy hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith) (s, u)).1
  show T.toFun (Ψ.descendingDiscShrinkHomotopy hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith) (s, u)).1.1 ≤ S.heightFunction p - ε
  simp only [Function.comp] at hFx
  rw [← hFx]; exact h

theorem isIso_homologyMap_descendingDiscMapToSublevel (hF : S.heightFunction = T.toFun ∘ Subtype.val) (honly : ∀ x, IsCriticalPoint (𝓡 (n + 1)) S.heightFunction x → S.heightFunction x ∈ Icc (S.heightFunction p - ε) (S.heightFunction p + ε) → x = p)
    (hl : 0 < S.heightFunction p - ε) (hu : S.heightFunction p + ε < 1) (k : ℕ) :
    IsIso (relativeSingularHomologyMapOfMapsTo Cat R (descendingDiscMapToSublevel T Ψ hlam hε hball hF A ha haε) (descendingDiscMapToSublevel_mapsTo T Ψ hlam hε hball hF A ha haε) k) := by
  rw [homologyMap_descendingDiscMapToSublevel_eq Cat R T Ψ hlam hε hball A ha haε hF honly hl hu k]; infer_instance

end

end NondegenerateHeightFunction

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
