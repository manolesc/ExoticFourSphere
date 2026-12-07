import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.PairExactSequence
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.OpenCoverExactSequence
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Homology.ShortComplex.Exact

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace CellularFiltration

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {X : TopCat.{w}} (G : ℕ → Set X) (hmono : ∀ n, G n ⊆ G (n + 1))

abbrev levelInclusion (n : ℕ) : TopCat.of (G n) ⟶ TopCat.of (G (n + 1)) := subspaceInclusionOfSubset (X := X) (hmono n)

lemma levelInclusion_injective (n : ℕ) : Function.Injective (levelInclusion G hmono n) := Set.inclusion_injective (hmono n)

abbrev levelHomology (n k : ℕ) : C := singularHomology C R (TopCat.of (G n)) k

abbrev layerHomology (n k : ℕ) : C := relativeSingularHomology C R (levelInclusion G hmono n) k

abbrev levelHomologyMap (n k : ℕ) : levelHomology C R G n k ⟶ levelHomology C R G (n + 1) k := inclusionHomologyMap C R (levelInclusion G hmono n) k

abbrev toLayerHomology (n k : ℕ) : levelHomology C R G (n + 1) k ⟶ layerHomology C R G hmono n k := toRelativeSingularHomology C R (levelInclusion G hmono n) k

abbrev filtrationPairConnectingHom (n k : ℕ) : layerHomology C R G hmono n (k + 1) ⟶ levelHomology C R G n k :=
  pairConnectingHom C R (levelInclusion G hmono n) (levelInclusion_injective G hmono n) (k + 1) k rfl

def HasConcentratedRelativeHomology : Prop := ∀ n k, k ≠ n → IsZero (layerHomology C R G hmono n k)

variable {C R G hmono}

section

variable (hG0 : G 0 = ∅) (hcell : HasConcentratedRelativeHomology C R G hmono)
include hcell

omit hcell in
lemma exact_levelHomologyMap_toLayerHomology (n k : ℕ) :
    (ShortComplex.mk (levelHomologyMap C R G hmono n k) (toLayerHomology C R G hmono n k)
      (singularHomologyMap_toRelativeSingularHomology_eq_zero C R _ k)).Exact :=
  exact_singularHomologyMap_toRelativeSingularHomology C R _ (levelInclusion_injective G hmono n) k

omit hcell in
lemma exact_toLayerHomology_layerConnectingHom (n k : ℕ) :
    (ShortComplex.mk (toLayerHomology C R G hmono n (k + 1)) (filtrationPairConnectingHom C R G hmono n k)
      ((pairShortComplex_shortExact C R _ (levelInclusion_injective G hmono n)).comp_δ (k + 1) k _)).Exact :=
  exact_toRelativeSingularHomology_pairConnectingHom C R _ (levelInclusion_injective G hmono n) (k + 1) k rfl

omit hcell in
lemma exact_layerConnectingHom_levelHomologyMap (n k : ℕ) :
    (ShortComplex.mk (filtrationPairConnectingHom C R G hmono n k) (levelHomologyMap C R G hmono n k)
      ((pairShortComplex_shortExact C R _ (levelInclusion_injective G hmono n)).δ_comp (k + 1) k _)).Exact :=
  exact_pairConnectingHom_singularHomologyMap C R _ (levelInclusion_injective G hmono n) (k + 1) k rfl

include hG0 in
omit hcell in
lemma isZero_levelHomology_zero (k : ℕ) : IsZero (levelHomology C R G 0 k) := by
  have : IsEmpty (G 0) := by rw [hG0]; infer_instance
  have hε : IsEmpty (SingularSimplex.Simplex (TopCat.of (G 0)) k) :=
    ⟨fun σ => IsEmpty.false (σ.toContinuousMap (Classical.arbitrary _))⟩
  have hX : IsZero ((singularChains C R (TopCat.of (G 0))).X k) :=
    (IsZero.iff_id_eq_zero _).mpr (singularChains_hom_ext _ _ fun σ => isEmptyElim σ)
  have : (singularChains C R (TopCat.of (G 0))).ExactAt k :=
    ShortComplex.exact_of_isZero_X₂ _ hX
  exact this.isZero_homology

theorem isZero_levelHomology_of_le (hG0 : G 0 = ∅) : ∀ (n k : ℕ), n ≤ k → IsZero (levelHomology C R G n k) := by
  intro n
  induction n with
  | zero => intro k _; exact isZero_levelHomology_zero hG0 k
  | succ n ih =>
    intro k hk
    refine (exact_levelHomologyMap_toLayerHomology (hmono := hmono) n k).isZero_X₂ ?_ ?_
    · exact (ih k (by omega)).eq_of_src _ _
    · exact (hcell n k (by omega)).eq_of_tgt _ _

theorem isIso_levelHomologyMap (n k : ℕ) (hk : k ≠ n) (hk' : k + 1 ≠ n) : IsIso (levelHomologyMap C R G hmono n k) := by
  have hm : Mono (levelHomologyMap C R G hmono n k) :=
    (exact_layerConnectingHom_levelHomologyMap (hmono := hmono) n k).mono_g ((hcell n (k + 1) hk').eq_of_src _ _)
  have he : Epi (levelHomologyMap C R G hmono n k) :=
    (exact_levelHomologyMap_toLayerHomology (hmono := hmono) n k).epi_f ((hcell n k hk).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

noncomputable def levelHomologyIsoAdd (k n : ℕ) (hkn : k + 1 < n) : ∀ d : ℕ, levelHomology C R G n k ≅ levelHomology C R G (n + d) k
  | 0 => Iso.refl _
  | d + 1 =>
    haveI := isIso_levelHomologyMap hcell (n + d) k (by omega) (by omega)
    levelHomologyIsoAdd k n hkn d ≪≫ asIso (levelHomologyMap C R G hmono (n + d) k)

def levelHomologyIsoOfEqUniv {n : ℕ} (hn : G n = Set.univ) (k : ℕ) : levelHomology C R G n k ≅ singularHomology C R X k :=
  singularHomologyIsoOfSetEq C R hn k ≪≫ singularHomologyUnivIso C R X k

omit hcell in
include hmono in
lemma eq_univ_of_le {d n : ℕ} (hd : G d = Set.univ) (h : d ≤ n) : G n = Set.univ :=
  Set.eq_univ_of_univ_subset (hd ▸ monotone_nat_of_le_succ hmono h)

def levelHomologyIsoOfLt {d : ℕ} (hd : G d = Set.univ) (n k : ℕ) (hkn : k + 1 < n) : levelHomology C R G n k ≅ singularHomology C R X k :=
  levelHomologyIsoAdd hcell k n hkn d ≪≫ levelHomologyIsoOfEqUniv (eq_univ_of_le (hmono := hmono) hd (by omega)) k

theorem isZero_singularHomology_of_le (hG0 : G 0 = ∅) {d : ℕ} (hd : G d = Set.univ) (k : ℕ) (hk : d ≤ k) :
    IsZero (singularHomology C R X k) :=
  (isZero_levelHomology_of_le hcell hG0 d k hk).of_iso ((singularHomologyIsoOfSetEq C R hd k ≪≫ singularHomologyUnivIso C R X k).symm)

def cellularDifferential (n : ℕ) : layerHomology C R G hmono (n + 1) (n + 1) ⟶ layerHomology C R G hmono n n :=
  filtrationPairConnectingHom C R G hmono (n + 1) n ≫ toLayerHomology C R G hmono n n

omit hcell in
lemma cellularDifferential_comp_cellularDifferential (n : ℕ) : cellularDifferential (C := C) (R := R) (hmono := hmono) (n + 1) ≫ cellularDifferential n = 0 := by
  simp only [cellularDifferential, Category.assoc]
  have : toLayerHomology C R G hmono (n + 1) (n + 1) ≫ filtrationPairConnectingHom C R G hmono (n + 1) n = 0 :=
    (pairShortComplex_shortExact C R _ (levelInclusion_injective G hmono (n + 1))).comp_δ (n + 1) n _
  rw [reassoc_of% this, zero_comp, comp_zero]

theorem mono_toLayerHomology (hG0 : G 0 = ∅) (n : ℕ) : Mono (toLayerHomology C R G hmono n n) :=
  (exact_levelHomologyMap_toLayerHomology (hmono := hmono) n n).mono_g ((isZero_levelHomology_of_le hcell hG0 n n le_rfl).eq_of_src _ _)

theorem epi_levelHomologyMap (n : ℕ) : Epi (levelHomologyMap C R G hmono (n + 1) n) :=
  (exact_levelHomologyMap_toLayerHomology (hmono := hmono) (n + 1) n).epi_f ((hcell (n + 1) n (by omega)).eq_of_tgt _ _)

omit hcell in
lemma toLayerHomology_comp_layerConnectingHom (n k : ℕ) : toLayerHomology C R G hmono n (k + 1) ≫ filtrationPairConnectingHom C R G hmono n k = 0 :=
  (pairShortComplex_shortExact C R _ (levelInclusion_injective G hmono n)).comp_δ (k + 1) k _

omit hcell in
lemma layerConnectingHom_comp_levelHomologyMap (n k : ℕ) : filtrationPairConnectingHom C R G hmono n k ≫ levelHomologyMap C R G hmono n k = 0 :=
  (pairShortComplex_shortExact C R _ (levelInclusion_injective G hmono n)).δ_comp (k + 1) k _

def toLayerHomologyIsKernelConnectingHom (hG0 : G 0 = ∅) (n : ℕ) :
    IsLimit (KernelFork.ofι (toLayerHomology C R G hmono (n + 1) (n + 1)) (toLayerHomology_comp_layerConnectingHom (n + 1) n)) :=
  haveI := mono_toLayerHomology hcell hG0 (n + 1)
  (exact_toLayerHomology_layerConnectingHom (hmono := hmono) (n + 1) n).fIsKernel

abbrev cellularShortComplex (n : ℕ) : ShortComplex C :=
  ShortComplex.mk (cellularDifferential (C := C) (R := R) (hmono := hmono) (n + 1)) (cellularDifferential n) (cellularDifferential_comp_cellularDifferential n)

omit hcell in
lemma toLayerHomology_comp_cellularDifferential (n : ℕ) : toLayerHomology C R G hmono (n + 1) (n + 1) ≫ cellularDifferential (hmono := hmono) n = 0 := by
  rw [cellularDifferential, ← Category.assoc, toLayerHomology_comp_layerConnectingHom, zero_comp]

def toLayerHomologyIsKernelCellularDifferential (hG0 : G 0 = ∅) (n : ℕ) :
    IsLimit (KernelFork.ofι (toLayerHomology C R G hmono (n + 1) (n + 1)) (toLayerHomology_comp_cellularDifferential (hmono := hmono) n)) :=
  haveI := mono_toLayerHomology hcell hG0 n
  isKernelCompMono (toLayerHomologyIsKernelConnectingHom hcell hG0 n) (toLayerHomology C R G hmono n n) rfl

lemma toLayerHomologyIsKernelCellularDifferential_lift (hG0 : G 0 = ∅) (n : ℕ) :
    (toLayerHomologyIsKernelCellularDifferential hcell hG0 n).lift (KernelFork.ofι _ (cellularShortComplex (C := C) (R := R) (hmono := hmono) n).zero) =
      filtrationPairConnectingHom C R G hmono (n + 2) (n + 1) := by
  apply Fork.IsLimit.hom_ext (toLayerHomologyIsKernelCellularDifferential hcell hG0 n)
  rw [Fork.IsLimit.lift_ι]
  simp [cellularShortComplex, cellularDifferential]

def cellularLeftHomologyData (hG0 : G 0 = ∅) (n : ℕ) :
    (cellularShortComplex (C := C) (R := R) (hmono := hmono) n).LeftHomologyData where
  K := levelHomology C R G (n + 2) (n + 1)
  H := levelHomology C R G (n + 3) (n + 1)
  i := toLayerHomology C R G hmono (n + 1) (n + 1)
  π := levelHomologyMap C R G hmono (n + 2) (n + 1)
  wi := toLayerHomology_comp_cellularDifferential n
  hi := toLayerHomologyIsKernelCellularDifferential hcell hG0 n
  wπ := by rw [toLayerHomologyIsKernelCellularDifferential_lift]; exact layerConnectingHom_comp_levelHomologyMap (n + 2) (n + 1)
  hπ := by
    haveI := epi_levelHomologyMap hcell (n + 1)
    exact CokernelCofork.IsColimit.ofπ' _ _ (fun {A} k hk => by
      have hk' : filtrationPairConnectingHom C R G hmono (n + 2) (n + 1) ≫ k = 0 := by rw [← toLayerHomologyIsKernelCellularDifferential_lift hcell hG0 n]; exact hk
      let e := (exact_layerConnectingHom_levelHomologyMap (C := C) (R := R) (hmono := hmono) (n + 2) (n + 1)).gIsCokernel
      exact ⟨e.desc (CokernelCofork.ofπ k hk'), Cofork.IsColimit.π_desc e⟩)

omit hcell in
theorem epi_toLayerHomology_zero (n : ℕ) : Epi (toLayerHomology C R G hmono n 0) := by
  haveI : Epi ((pairShortComplex C R (levelInclusion G hmono n)).g.f 0) := by
    dsimp [pairShortComplex]; infer_instance
  exact HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0 (fun j h => by simp at h)

theorem isIso_toLayerHomology_zero (hG0 : G 0 = ∅) : IsIso (toLayerHomology C R G hmono 0 0) :=
  haveI := mono_toLayerHomology hcell hG0 0
  haveI := epi_toLayerHomology_zero (hmono := hmono) (C := C) (R := R) 0
  isIso_of_mono_of_epi _

abbrev cellularShortComplexZero : ShortComplex C :=
  ShortComplex.mk (cellularDifferential (C := C) (R := R) (hmono := hmono) 0) (0 : layerHomology C R G hmono 0 0 ⟶ layerHomology C R G hmono 0 0) comp_zero

def toLayerHomologyIsKernelZero (hG0 : G 0 = ∅) :
    IsLimit (KernelFork.ofι (f := (0 : layerHomology C R G hmono 0 0 ⟶ layerHomology C R G hmono 0 0)) (toLayerHomology C R G hmono 0 0) comp_zero) :=
  haveI := isIso_toLayerHomology_zero hcell hG0
  KernelFork.IsLimit.ofι' _ _ (fun k _ => ⟨k ≫ inv (toLayerHomology C R G hmono 0 0), by simp⟩)

lemma toLayerHomologyIsKernelZero_lift (hG0 : G 0 = ∅) :
    (toLayerHomologyIsKernelZero hcell hG0).lift (KernelFork.ofι _ (cellularShortComplexZero (C := C) (R := R) (hmono := hmono)).zero) =
      filtrationPairConnectingHom C R G hmono 1 0 := by
  apply Fork.IsLimit.hom_ext (toLayerHomologyIsKernelZero hcell hG0)
  rw [Fork.IsLimit.lift_ι]
  simp [cellularDifferential]

def cellularLeftHomologyDataZero (hG0 : G 0 = ∅) :
    (cellularShortComplexZero (C := C) (R := R) (hmono := hmono)).LeftHomologyData where
  K := levelHomology C R G 1 0
  H := levelHomology C R G 2 0
  i := toLayerHomology C R G hmono 0 0
  π := levelHomologyMap C R G hmono 1 0
  wi := comp_zero
  hi := toLayerHomologyIsKernelZero hcell hG0
  wπ := by rw [toLayerHomologyIsKernelZero_lift]; exact layerConnectingHom_comp_levelHomologyMap 1 0
  hπ := by
    haveI := epi_levelHomologyMap hcell 0
    exact CokernelCofork.IsColimit.ofπ' _ _ (fun {A} k hk => by
      have hk' : filtrationPairConnectingHom C R G hmono 1 0 ≫ k = 0 := by rw [← toLayerHomologyIsKernelZero_lift hcell hG0]; exact hk
      let e := (exact_layerConnectingHom_levelHomologyMap (C := C) (R := R) (hmono := hmono) 1 0).gIsCokernel
      exact ⟨e.desc (CokernelCofork.ofπ k hk'), Cofork.IsColimit.π_desc e⟩)

def cellularHomologyIsoZero (hG0 : G 0 = ∅) {d : ℕ} (hd : G d = Set.univ) :
    (cellularShortComplexZero (C := C) (R := R) (hmono := hmono)).homology ≅ singularHomology C R X 0 :=
  (cellularLeftHomologyDataZero hcell hG0).homologyIso ≪≫ levelHomologyIsoOfLt hcell hd 2 0 (by omega)

def cellularHomologyIso (hG0 : G 0 = ∅) {d : ℕ} (hd : G d = Set.univ) (n : ℕ) :
    (cellularShortComplex (C := C) (R := R) (hmono := hmono) n).homology ≅ singularHomology C R X (n + 1) :=
  (cellularLeftHomologyData hcell hG0 n).homologyIso ≪≫ levelHomologyIsoOfLt hcell hd (n + 3) (n + 1) (by omega)

end

end CellularFiltration

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
