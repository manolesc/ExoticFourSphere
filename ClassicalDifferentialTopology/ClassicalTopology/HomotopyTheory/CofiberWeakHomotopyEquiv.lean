import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyExcision
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CellAttachmentCofiber
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.WeakEquivalenceInclusion
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeGenLoopConstructions
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SphereConnectivity
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HemisphereWeakHomotopyEquiv

noncomputable section

open Set Topology
open scoped unitInterval Topology Topology.Homotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma subsingleton_homotopyGroup_fin_zero [PathConnectedSpace Y] (y : Y) : Subsingleton (HomotopyGroup (Fin 0) Y y) :=
  ⟨fun a b => by
    induction a using Quotient.inductionOn with | h p =>
    induction b using Quotient.inductionOn with | h q =>
    exact Quotient.sound ((GenLoop.homotopic_iff_joined_of_isEmpty p q).mpr (PathConnectedSpace.joined _ _))⟩

lemma subsingleton_homotopyGroup_of_homotopyEquiv {N : Type*} [Fintype N] (e : ContinuousMap.HomotopyEquiv X Y) (x : X)
    [Subsingleton (HomotopyGroup N Y (e x))] : Subsingleton (HomotopyGroup N X x) :=
  (HomotopyGroup.bijective_map_of_homotopyEquiv (N := N) e x).1.subsingleton

lemma RelativeHomotopyGroup.eq_const_of_subsingleton_homotopyGroup {A : Set X} {x : X} {hx : x ∈ A} {k : ℕ}
    [Subsingleton (HomotopyGroup (Fin k) A ⟨x, hx⟩)] [Subsingleton (HomotopyGroup (Fin (k + 1)) X x)]
    (b : RelativeHomotopyGroup k X A x hx) : b = ⟦GenLoop.const⟧ := by
  obtain ⟨a, ha⟩ := (RelativeHomotopyGroup.boundaryMap_eq_const_iff_exists_absoluteToRelative_eq b).mp (Subsingleton.elim _ _)
  obtain ⟨a', ha'⟩ := (RelativeHomotopyGroup.boundaryMap_eq_const_iff_exists_absoluteToRelative_eq
    (⟦GenLoop.const⟧ : RelativeHomotopyGroup k X A x hx)).mp (Subsingleton.elim _ _)
  rw [← ha, ← ha', Subsingleton.elim a a']

lemma subsingleton_homotopyGroup_unitSphere_of_lt {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : k < n)
    (y : ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.unitSphere n) :
    Subsingleton (HomotopyGroup (Fin k) (ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.unitSphere n) y) := by
  rcases k with _ | k
  · haveI := (isNConnected_unitSphere n hn).pathConnectedSpace
    exact subsingleton_homotopyGroup_fin_zero y
  · exact subsingleton_homotopyGroup_unitSphere k hk y

end

namespace CofiberWeakHomotopyEquiv

open CellAttachmentCofiber ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

universe u

variable {C : Type u} [TopologicalSpace C] [T2Space C] [CWComplex (univ : Set C)]
  [RelCWComplex.Finite (univ : Set C)] {n : ℕ} (g : C(unitSphere n, C))

lemma puncturedOpenCell_subset_centreCompl : puncturedOpenCell g ⊆ centreCompl g := inter_subset_left
lemma puncturedOpenCell_subset_openCell : puncturedOpenCell g ⊆ openCell g := inter_subset_right

lemma subsingleton_homotopyGroup_puncturedOpenCell (hn : 1 ≤ n) (k : ℕ) (hk : k < n) (c : puncturedOpenCell g) :
    Subsingleton (HomotopyGroup (Fin k) (puncturedOpenCell g) c) :=
  haveI := subsingleton_homotopyGroup_unitSphere_of_lt hn k hk ((sphereHomotopyEquivPuncturedOpenCell g).symm c)
  subsingleton_homotopyGroup_of_homotopyEquiv (sphereHomotopyEquivPuncturedOpenCell g).symm c

lemma subsingleton_homotopyGroup_preimage_puncturedOpenCell {K : Set (Cofiber g)} (hK : puncturedOpenCell g ⊆ K) (hn : 1 ≤ n) (k : ℕ) (hk : k < n)
    (c : ↥(Subtype.val ⁻¹' puncturedOpenCell g : Set K)) :
    Subsingleton (HomotopyGroup (Fin k) ↥(Subtype.val ⁻¹' puncturedOpenCell g : Set K) c) :=
  haveI := subsingleton_homotopyGroup_puncturedOpenCell g hn k hk ((preimageValHomeomorph hK).toHomotopyEquiv c)
  subsingleton_homotopyGroup_of_homotopyEquiv (preimageValHomeomorph hK).toHomotopyEquiv c

def puncturedOpenCellBasepoint : Cofiber g := (halfRadiusSphere g (unitSphere.northPole n) : Cofiber g)

lemma puncturedOpenCellBasepoint_mem : puncturedOpenCellBasepoint g ∈ puncturedOpenCell g := (halfRadiusSphere g (unitSphere.northPole n)).2

theorem pairConnectivity_openCell (hn : 1 ≤ n) : HomotopyExcision.PairConnectivity (openCell g) (puncturedOpenCell g) n where
  exists_mem_joinedIn z hz := ⟨puncturedOpenCellBasepoint g, puncturedOpenCellBasepoint_mem g,
    (joinedIn_iff_joined hz (puncturedOpenCell_subset_openCell g (puncturedOpenCellBasepoint_mem g))).mpr (PathConnectedSpace.joined _ _)⟩
  subsingleton_relativeHomotopyGroup k hk c hc b := by
    haveI := subsingleton_homotopyGroup_preimage_puncturedOpenCell g (puncturedOpenCell_subset_openCell g) hn k (by omega) ⟨c, hc⟩
    exact RelativeHomotopyGroup.eq_const_of_subsingleton_homotopyGroup b

lemma joined_rangeInclusion_centreComplRetraction (a : centreCompl g) : Joined a (rangeInclusionCentreCompl g (centreComplRetraction g a)) :=
  ⟨{ toFun := fun t => centreComplDeformation g (t, a)
     continuous_toFun := (centreComplDeformation g).continuous.comp (by fun_prop)
     source' := (centreComplDeformation g).apply_zero a
     target' := (centreComplDeformation g).apply_one a }⟩

variable [PathConnectedSpace C]

instance instPathConnectedSpaceRangeBaseInclusion : PathConnectedSpace (range (baseInclusion g)) :=
  (homeomorphRangeBaseInclusion g).surjective.pathConnectedSpace (homeomorphRangeBaseInclusion g).continuous

instance instPathConnectedSpaceCentreCompl : PathConnectedSpace (centreCompl g) := by
  haveI : Nonempty (centreCompl g) := ⟨rangeInclusionCentreCompl g (Classical.arbitrary _)⟩
  refine ⟨inferInstance, fun a a' => ?_⟩
  have h : Joined (rangeInclusionCentreCompl g (centreComplRetraction g a)) (rangeInclusionCentreCompl g (centreComplRetraction g a')) :=
    ⟨(PathConnectedSpace.somePath _ _).map (rangeInclusionCentreCompl g).continuous⟩
  exact ((joined_rangeInclusion_centreComplRetraction g a).trans h).trans (joined_rangeInclusion_centreComplRetraction g a').symm

theorem relativeHomotopyGroup_centreCompl_eq_const (hn : 2 ≤ n) (hQ : ∀ (k : ℕ) (q : Cofiber g), Subsingleton (π_ (k + 1) (Cofiber g) q)) :
    ∀ (k : ℕ) (x₀ : Cofiber g) (hA : x₀ ∈ centreCompl g) (hB : x₀ ∈ openCell g)
      (b : RelativeHomotopyGroup k (centreCompl g) (Subtype.val ⁻¹' (centreCompl g ∩ openCell g)) ⟨x₀, hA⟩ ⟨hA, hB⟩), b = ⟦GenLoop.const⟧ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x₀ hA hB b
    have hconnA : HomotopyExcision.PairConnectivity (centreCompl g) (centreCompl g ∩ openCell g) k :=
      { exists_mem_joinedIn := fun z hz => ⟨puncturedOpenCellBasepoint g, puncturedOpenCellBasepoint_mem g,
          (joinedIn_iff_joined hz (puncturedOpenCell_subset_centreCompl g (puncturedOpenCellBasepoint_mem g))).mpr (PathConnectedSpace.joined _ _)⟩
        subsingleton_relativeHomotopyGroup := fun j hj c hc b' => ih j (by omega) c.1 c.2 hc.2 b' }
    have hinj := HomotopyExcision.injective_inclusionMap (isOpen_centreCompl g) (isOpen_openCell g) (centreCompl_union_openCell g) hconnA
      (pairConnectivity_openCell g (by omega)) hA hB (N := k) (by omega)
    haveI : Subsingleton (HomotopyGroup (Fin (k + 1)) (Cofiber g) x₀) := hQ k x₀
    haveI : Subsingleton (RelativeHomotopyGroup k (Cofiber g) (openCell g) x₀ hB) :=
      ⟨fun a a' => (RelativeHomotopyGroup.eq_const_of_subsingleton_homotopyGroup a).trans
        (RelativeHomotopyGroup.eq_const_of_subsingleton_homotopyGroup a').symm⟩
    exact hinj (Subsingleton.elim _ _)

theorem isWeakHomotopyEquiv_puncturedOpenCellInclusion (hn : 2 ≤ n) (hQ : ∀ (k : ℕ) (q : Cofiber g), Subsingleton (π_ (k + 1) (Cofiber g) q)) :
    IsWeakHomotopyEquiv (puncturedOpenCellInclusion g) := by
  have hincl : IsWeakHomotopyEquiv (subsetInclusion (Subtype.val ⁻¹' puncturedOpenCell g : Set (centreCompl g))) := by
    refine isWeakHomotopyEquiv_subsetInclusion_of_relativeHomotopyGroup_trivial (fun z => ?_) (fun k c hc b => ?_)
    · exact ⟨puncturedOpenCellInclusion g (halfRadiusSphere g (unitSphere.northPole n)), puncturedOpenCellBasepoint_mem g, PathConnectedSpace.joined _ _⟩
    · exact relativeHomotopyGroup_centreCompl_eq_const g hn hQ k c.1 c.2 hc.2 b
  have he : puncturedOpenCellInclusion g = (subsetInclusion (Subtype.val ⁻¹' puncturedOpenCell g : Set (centreCompl g))).comp
      ((preimageValHomeomorph (puncturedOpenCell_subset_centreCompl g)).symm : C(puncturedOpenCell g, ↥(Subtype.val ⁻¹' puncturedOpenCell g : Set (centreCompl g)))) := by
    ext1 a; rfl
  rw [he]
  exact hincl.comp (preimageValHomeomorph (puncturedOpenCell_subset_centreCompl g)).symm.toHomotopyEquiv.isWeakHomotopyEquiv

theorem isWeakHomotopyEquiv_of_subsingleton_homotopyGroup_cofiber (hn : 2 ≤ n)
    (hQ : ∀ (k : ℕ) (q : Cofiber g), Subsingleton (π_ (k + 1) (Cofiber g) q)) : IsWeakHomotopyEquiv g := by
  have h1 : IsWeakHomotopyEquiv ((centreComplRetraction g).comp ((puncturedOpenCellInclusion g).comp (halfRadiusSphere g))) :=
    (centreComplHomotopyEquiv g).symm.isWeakHomotopyEquiv.comp
      ((isWeakHomotopyEquiv_puncturedOpenCellInclusion g hn hQ).comp (sphereHomotopyEquivPuncturedOpenCell g).isWeakHomotopyEquiv)
  have he : (centreComplRetraction g).comp ((puncturedOpenCellInclusion g).comp (halfRadiusSphere g)) =
      (homeomorphRangeBaseInclusion g : C(C, range (baseInclusion g))).comp g := by
    ext1 y; exact centreComplRetraction_halfRadiusSphere g y
  rw [he] at h1
  have h2 : IsWeakHomotopyEquiv (((homeomorphRangeBaseInclusion g).symm : C(range (baseInclusion g), C)).comp
      ((homeomorphRangeBaseInclusion g : C(C, range (baseInclusion g))).comp g)) :=
    (homeomorphRangeBaseInclusion g).symm.toHomotopyEquiv.isWeakHomotopyEquiv.comp h1
  have he2 : ((homeomorphRangeBaseInclusion g).symm : C(range (baseInclusion g), C)).comp
      ((homeomorphRangeBaseInclusion g : C(C, range (baseInclusion g))).comp g) = g := by
    ext1 y; exact (homeomorphRangeBaseInclusion g).symm_apply_apply (g y)
  rwa [he2] at h2

end CofiberWeakHomotopyEquiv

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
