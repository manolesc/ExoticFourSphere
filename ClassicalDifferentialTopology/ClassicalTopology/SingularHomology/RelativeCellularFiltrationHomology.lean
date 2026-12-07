import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.CellularFiltrationHomology
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.TripleLongExactSequence
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeHomologyFunctoriality

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace CellularFiltration

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {X : TopCat.{w}} (G : ℕ → Set X) (hmono : ∀ n, G n ⊆ G (n + 1))

include hmono in
lemma bottom_subset (n : ℕ) : G 0 ⊆ G n := monotone_nat_of_le_succ hmono (Nat.zero_le n)

abbrev bottomInclusion (n : ℕ) : TopCat.of (G 0) ⟶ TopCat.of (G n) :=
  subspaceInclusionOfSubset (X := X) (A := G 0) (B := G n) (bottom_subset G hmono n)

lemma bottomInclusion_injective (n : ℕ) : Function.Injective (bottomInclusion G hmono n) :=
  Set.inclusion_injective (bottom_subset G hmono n)

lemma bottomInclusion_comp_levelInclusion (n : ℕ) : bottomInclusion G hmono n ≫ levelInclusion G hmono n = bottomInclusion G hmono (n + 1) := rfl

abbrev levelRelHomology (n k : ℕ) : C := relativeSingularHomology C R (bottomInclusion G hmono n) k

abbrev levelRelHomologyInclusion (n k : ℕ) : levelRelHomology C R G hmono n k ⟶ levelRelHomology C R G hmono (n + 1) k :=
  tripleHomologyInclusion C R (bottomInclusion G hmono n) (levelInclusion G hmono n) (bottomInclusion G hmono (n + 1)) (bottomInclusion_comp_levelInclusion G hmono n) k

abbrev levelToLayerHomology (n k : ℕ) : levelRelHomology C R G hmono (n + 1) k ⟶ layerHomology C R G hmono n k :=
  tripleHomologyProjection C R (bottomInclusion G hmono n) (levelInclusion G hmono n) (bottomInclusion G hmono (n + 1)) (bottomInclusion_comp_levelInclusion G hmono n) k

abbrev filtrationTripleConnectingHom (n k : ℕ) : layerHomology C R G hmono n (k + 1) ⟶ levelRelHomology C R G hmono n k :=
  tripleConnectingHom C R (bottomInclusion_comp_levelInclusion G hmono n) (levelInclusion_injective G hmono n) (k + 1) k rfl

variable {C R G hmono}

section

variable (hcell : HasConcentratedRelativeHomology C R G hmono)
include hcell

omit hcell in
lemma exact_levelRelHomologyInclusion_levelToLayerHomology (n k : ℕ) :
    (ShortComplex.mk (levelRelHomologyInclusion C R G hmono n k) (levelToLayerHomology C R G hmono n k)
      (tripleHomologyInclusion_comp_tripleHomologyProjection C R _ k)).Exact :=
  exact_tripleHomologyInclusion_tripleHomologyProjection C R _ (levelInclusion_injective G hmono n) k

omit hcell in
lemma exact_levelToLayerHomology_layerConnectingHom (n k : ℕ) :
    (ShortComplex.mk (levelToLayerHomology C R G hmono n (k + 1)) (filtrationTripleConnectingHom C R G hmono n k)
      ((tripleShortComplex_shortExact C R _ (levelInclusion_injective G hmono n)).comp_δ
        (k + 1) k _)).Exact :=
  exact_tripleHomologyProjection_tripleConnectingHom C R _ (levelInclusion_injective G hmono n) (k + 1) k rfl

omit hcell in
lemma exact_layerConnectingHom_levelRelHomologyInclusion (n k : ℕ) :
    (ShortComplex.mk (filtrationTripleConnectingHom C R G hmono n k) (levelRelHomologyInclusion C R G hmono n k)
      ((tripleShortComplex_shortExact C R _ (levelInclusion_injective G hmono n)).δ_comp
        (k + 1) k _)).Exact :=
  exact_tripleConnectingHom_tripleHomologyInclusion C R _ (levelInclusion_injective G hmono n) (k + 1) k rfl

omit hcell in
lemma isZero_levelRelHomology_zero (k : ℕ) : IsZero (levelRelHomology C R G hmono 0 k) := by
  have h1 : bottomInclusion G hmono 0 = 𝟙 _ := rfl
  have hepi : Epi (singularChainsMap C R (bottomInclusion G hmono 0)) := by
    rw [h1]
    change Epi (((singularChainComplexFunctor C).obj R).map (𝟙 _))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  have hZ : IsZero (relativeSingularChains C R (bottomInclusion G hmono 0)) := isZero_cokernel_of_epi _
  have hX : IsZero ((relativeSingularChains C R (bottomInclusion G hmono 0)).X k) := by
    rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.id_f, hZ.eq_of_src (𝟙 _) 0, HomologicalComplex.zero_f]
  have h : (relativeSingularChains C R (bottomInclusion G hmono 0)).ExactAt k := ShortComplex.exact_of_isZero_X₂ _ hX
  exact h.isZero_homology

theorem isZero_levelRelHomology_of_le : ∀ (n k : ℕ), n ≤ k → IsZero (levelRelHomology C R G hmono n k) := by
  intro n
  induction n with
  | zero => intro k _; exact isZero_levelRelHomology_zero k
  | succ n ih =>
    intro k hk
    refine (exact_levelRelHomologyInclusion_levelToLayerHomology (hmono := hmono) n k).isZero_X₂ ?_ ?_
    · exact (ih k (by omega)).eq_of_src _ _
    · exact (hcell n k (by omega)).eq_of_tgt _ _

theorem isIso_levelRelHomologyInclusion (n k : ℕ) (hk : k ≠ n) (hk' : k + 1 ≠ n) : IsIso (levelRelHomologyInclusion C R G hmono n k) := by
  have hm : Mono (levelRelHomologyInclusion C R G hmono n k) :=
    (exact_layerConnectingHom_levelRelHomologyInclusion (hmono := hmono) n k).mono_g ((hcell n (k + 1) hk').eq_of_src _ _)
  have he : Epi (levelRelHomologyInclusion C R G hmono n k) :=
    (exact_levelRelHomologyInclusion_levelToLayerHomology (hmono := hmono) n k).epi_f ((hcell n k hk).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

noncomputable def levelRelHomologyIsoAdd (k n : ℕ) (hkn : k + 1 < n) :
    ∀ d : ℕ, levelRelHomology C R G hmono n k ≅ levelRelHomology C R G hmono (n + d) k
  | 0 => Iso.refl _
  | d + 1 =>
    haveI := isIso_levelRelHomologyInclusion hcell (n + d) k (by omega) (by omega)
    levelRelHomologyIsoAdd k n hkn d ≪≫ asIso (levelRelHomologyInclusion C R G hmono (n + d) k)

omit hcell in
lemma isIso_subspaceInclusion_of_eq_univ {S : Set X} (hS : S = Set.univ) : IsIso (subspaceInclusion X S) :=
  ⟨⟨TopCat.ofHom ⟨fun x => ⟨x, hS ▸ Set.mem_univ x⟩, by fun_prop⟩, by ext; rfl, by ext; rfl⟩⟩

omit hcell in
def levelRelHomologyIsoOfEqUniv {n : ℕ} (hn : G n = Set.univ) (k : ℕ) : levelRelHomology C R G hmono n k ≅ relativeSingularHomology C R (subspaceInclusion X (G 0)) k :=
  haveI := isIso_subspaceInclusion_of_eq_univ (X := X) hn
  relativeSingularHomologyIsoOfIsIsoPair C R (bottomInclusion G hmono n) (subspaceInclusion X (G 0)) (𝟙 _) (subspaceInclusion X (G n))
    (by rw [Category.id_comp]; rfl) (bottomInclusion_injective G hmono n) (subspaceInclusion_injective X (G 0)) k

def levelRelHomologyIsoTotal {d : ℕ} (hd : G d = Set.univ) (n k : ℕ) (hkn : k + 1 < n) :
    levelRelHomology C R G hmono n k ≅ relativeSingularHomology C R (subspaceInclusion X (G 0)) k :=
  levelRelHomologyIsoAdd hcell k n hkn d ≪≫ levelRelHomologyIsoOfEqUniv (eq_univ_of_le (hmono := hmono) hd (by omega)) k

def relativeCellularDifferential (n : ℕ) : layerHomology C R G hmono (n + 1) (n + 1) ⟶ layerHomology C R G hmono n n :=
  filtrationTripleConnectingHom C R G hmono (n + 1) n ≫ levelToLayerHomology C R G hmono n n

omit hcell in
theorem tripleCellularDifferential_eq_cellularDifferential (n : ℕ) : relativeCellularDifferential (C := C) (R := R) (hmono := hmono) n = cellularDifferential n := by
  rw [relativeCellularDifferential, cellularDifferential, filtrationTripleConnectingHom, ← pairConnectingHom_comp_toRelativeSingularHomology C R (bottomInclusion_comp_levelInclusion G hmono (n + 1)), Category.assoc,
    toRelativeSingularHomology_comp_tripleHomologyProjection]

omit hcell in
lemma tripleCellularDifferential_comp_tripleCellularDifferential (n : ℕ) : relativeCellularDifferential (C := C) (R := R) (hmono := hmono) (n + 1) ≫ relativeCellularDifferential n = 0 := by
  rw [tripleCellularDifferential_eq_cellularDifferential, tripleCellularDifferential_eq_cellularDifferential]
  exact cellularDifferential_comp_cellularDifferential n

omit hcell in
lemma levelToLayerHomology_comp_layerConnectingHom (n k : ℕ) : levelToLayerHomology C R G hmono n (k + 1) ≫ filtrationTripleConnectingHom C R G hmono n k = 0 :=
  (tripleShortComplex_shortExact C R _ (levelInclusion_injective G hmono n)).comp_δ (k + 1) k _

omit hcell in
lemma layerConnectingHom_comp_levelRelHomologyInclusion (n k : ℕ) : filtrationTripleConnectingHom C R G hmono n k ≫ levelRelHomologyInclusion C R G hmono n k = 0 :=
  (tripleShortComplex_shortExact C R _ (levelInclusion_injective G hmono n)).δ_comp (k + 1) k _

theorem mono_levelToLayerHomology (n : ℕ) : Mono (levelToLayerHomology C R G hmono n n) :=
  (exact_levelRelHomologyInclusion_levelToLayerHomology (hmono := hmono) n n).mono_g ((isZero_levelRelHomology_of_le hcell n n le_rfl).eq_of_src _ _)

theorem epi_levelRelHomologyInclusion (n : ℕ) : Epi (levelRelHomologyInclusion C R G hmono (n + 1) n) :=
  (exact_levelRelHomologyInclusion_levelToLayerHomology (hmono := hmono) (n + 1) n).epi_f ((hcell (n + 1) n (by omega)).eq_of_tgt _ _)

def levelToLayerIsKernelConnectingHom (n : ℕ) :
    IsLimit (KernelFork.ofι (levelToLayerHomology C R G hmono (n + 1) (n + 1)) (levelToLayerHomology_comp_layerConnectingHom (n + 1) n)) :=
  haveI := mono_levelToLayerHomology hcell (n + 1)
  (exact_levelToLayerHomology_layerConnectingHom (hmono := hmono) (n + 1) n).fIsKernel

abbrev relativeCellularShortComplex (n : ℕ) : ShortComplex C :=
  ShortComplex.mk (relativeCellularDifferential (C := C) (R := R) (hmono := hmono) (n + 1)) (relativeCellularDifferential n) (tripleCellularDifferential_comp_tripleCellularDifferential n)

omit hcell in
lemma levelToLayerHomology_comp_tripleCellularDifferential (n : ℕ) : levelToLayerHomology C R G hmono (n + 1) (n + 1) ≫ relativeCellularDifferential (hmono := hmono) n = 0 := by
  rw [relativeCellularDifferential, ← Category.assoc, levelToLayerHomology_comp_layerConnectingHom, zero_comp]

def levelToLayerIsKernelCellularDifferential (n : ℕ) :
    IsLimit (KernelFork.ofι (levelToLayerHomology C R G hmono (n + 1) (n + 1)) (levelToLayerHomology_comp_tripleCellularDifferential (hmono := hmono) n)) :=
  haveI := mono_levelToLayerHomology hcell n
  isKernelCompMono (levelToLayerIsKernelConnectingHom hcell n) (levelToLayerHomology C R G hmono n n) rfl

lemma levelToLayerIsKernelCellularDifferential_lift (n : ℕ) :
    (levelToLayerIsKernelCellularDifferential hcell n).lift (KernelFork.ofι _ (relativeCellularShortComplex (C := C) (R := R) (hmono := hmono) n).zero) =
      filtrationTripleConnectingHom C R G hmono (n + 2) (n + 1) := by
  apply Fork.IsLimit.hom_ext (levelToLayerIsKernelCellularDifferential hcell n)
  rw [Fork.IsLimit.lift_ι]
  simp [relativeCellularShortComplex, relativeCellularDifferential]

def relativeCellularLeftHomologyData (n : ℕ) :
    (relativeCellularShortComplex (C := C) (R := R) (hmono := hmono) n).LeftHomologyData where
  K := levelRelHomology C R G hmono (n + 2) (n + 1)
  H := levelRelHomology C R G hmono (n + 3) (n + 1)
  i := levelToLayerHomology C R G hmono (n + 1) (n + 1)
  π := levelRelHomologyInclusion C R G hmono (n + 2) (n + 1)
  wi := levelToLayerHomology_comp_tripleCellularDifferential n
  hi := levelToLayerIsKernelCellularDifferential hcell n
  wπ := by rw [levelToLayerIsKernelCellularDifferential_lift]; exact layerConnectingHom_comp_levelRelHomologyInclusion (n + 2) (n + 1)
  hπ := by
    haveI := epi_levelRelHomologyInclusion hcell (n + 1)
    exact CokernelCofork.IsColimit.ofπ' _ _ (fun {A} k hk => by
      have hk' : filtrationTripleConnectingHom C R G hmono (n + 2) (n + 1) ≫ k = 0 := by rw [← levelToLayerIsKernelCellularDifferential_lift hcell n]; exact hk
      let e := (exact_layerConnectingHom_levelRelHomologyInclusion (C := C) (R := R) (hmono := hmono) (n + 2) (n + 1)).gIsCokernel
      exact ⟨e.desc (CokernelCofork.ofπ k hk'), Cofork.IsColimit.π_desc e⟩)

omit hcell in
theorem epi_levelToLayerHomology_zero (n : ℕ) : Epi (levelToLayerHomology C R G hmono n 0) := by
  have : Epi (tripleShortComplex C R (bottomInclusion G hmono n) (levelInclusion G hmono n) (bottomInclusion G hmono (n + 1))
      (bottomInclusion_comp_levelInclusion G hmono n)).g :=
    (tripleShortComplex_shortExact C R _ (levelInclusion_injective G hmono n)).epi_g
  have : Epi ((tripleShortComplex C R (bottomInclusion G hmono n) (levelInclusion G hmono n) (bottomInclusion G hmono (n + 1))
      (bottomInclusion_comp_levelInclusion G hmono n)).g.f 0) := inferInstance
  exact HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0 (fun j h => by simp at h)

theorem isIso_levelToLayerHomology_zero_zero : IsIso (levelToLayerHomology C R G hmono 0 0) :=
  have := mono_levelToLayerHomology hcell 0
  have := epi_levelToLayerHomology_zero (hmono := hmono) (C := C) (R := R) 0
  isIso_of_mono_of_epi _

abbrev relativeCellularShortComplexZero : ShortComplex C :=
  ShortComplex.mk (relativeCellularDifferential (C := C) (R := R) (hmono := hmono) 0) (0 : layerHomology C R G hmono 0 0 ⟶ layerHomology C R G hmono 0 0)
    comp_zero

def levelToLayerIsKernelZero :
    IsLimit (KernelFork.ofι (f := (0 : layerHomology C R G hmono 0 0 ⟶ layerHomology C R G hmono 0 0)) (levelToLayerHomology C R G hmono 0 0) comp_zero) :=
  haveI := isIso_levelToLayerHomology_zero_zero hcell
  KernelFork.IsLimit.ofι' _ _ (fun k _ => ⟨k ≫ inv (levelToLayerHomology C R G hmono 0 0), by simp⟩)

lemma levelToLayerIsKernelZero_lift :
    (levelToLayerIsKernelZero hcell).lift (KernelFork.ofι _ (relativeCellularShortComplexZero (C := C) (R := R) (hmono := hmono)).zero) =
      filtrationTripleConnectingHom C R G hmono 1 0 := by
  apply Fork.IsLimit.hom_ext (levelToLayerIsKernelZero hcell)
  rw [Fork.IsLimit.lift_ι]
  simp [relativeCellularDifferential]

def relativeCellularLeftHomologyDataZero :
    (relativeCellularShortComplexZero (C := C) (R := R) (hmono := hmono)).LeftHomologyData where
  K := levelRelHomology C R G hmono 1 0
  H := levelRelHomology C R G hmono 2 0
  i := levelToLayerHomology C R G hmono 0 0
  π := levelRelHomologyInclusion C R G hmono 1 0
  wi := comp_zero
  hi := levelToLayerIsKernelZero hcell
  wπ := by rw [levelToLayerIsKernelZero_lift]; exact layerConnectingHom_comp_levelRelHomologyInclusion 1 0
  hπ := by
    haveI := epi_levelRelHomologyInclusion hcell 0
    exact CokernelCofork.IsColimit.ofπ' _ _ (fun {A} k hk => by
      have hk' : filtrationTripleConnectingHom C R G hmono 1 0 ≫ k = 0 := by rw [← levelToLayerIsKernelZero_lift hcell]; exact hk
      let e := (exact_layerConnectingHom_levelRelHomologyInclusion (C := C) (R := R) (hmono := hmono) 1 0).gIsCokernel
      exact ⟨e.desc (CokernelCofork.ofπ k hk'), Cofork.IsColimit.π_desc e⟩)

def cellularHomologyZeroIsoRelativeHomology {d : ℕ} (hd : G d = Set.univ) :
    (relativeCellularShortComplexZero (C := C) (R := R) (hmono := hmono)).homology ≅ relativeSingularHomology C R (subspaceInclusion X (G 0)) 0 :=
  (relativeCellularLeftHomologyDataZero hcell).homologyIso ≪≫ levelRelHomologyIsoTotal hcell hd 2 0 (by omega)

def cellularHomologySuccIsoRelativeHomology {d : ℕ} (hd : G d = Set.univ) (n : ℕ) :
    (relativeCellularShortComplex (C := C) (R := R) (hmono := hmono) n).homology ≅ relativeSingularHomology C R (subspaceInclusion X (G 0)) (n + 1) :=
  (relativeCellularLeftHomologyData hcell n).homologyIso ≪≫ levelRelHomologyIsoTotal hcell hd (n + 3) (n + 1) (by omega)

end

end CellularFiltration

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
