import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.ClopenSumAdditivity
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeSmallChains
set_option backward.isDefEq.respectTransparency false

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

attribute [local instance] Abelian.hasFiniteBiproducts

namespace SingularSimplex

variable {X : TopCat.{w}} {n : ℕ} {ι : Type*} (P : ι → Set X)

lemma Simplex.exists_forall_toContinuousMap_mem (hP : ∀ i, IsClopen (P i)) (hcover : ∀ x, ∃ i, x ∈ P i)
    (σ : Simplex X n) : ∃ i, ∀ p, σ.toContinuousMap p ∈ P i := by
  obtain ⟨p₀⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
  obtain ⟨i, hi⟩ := hcover (σ.toContinuousMap p₀)
  refine ⟨i, fun p => ?_⟩
  have hc : IsClopen (σ.toContinuousMap ⁻¹' P i) := (hP i).preimage σ.toContinuousMap.continuous
  rcases isClopen_iff.mp hc with h | h
  · have : p₀ ∈ σ.toContinuousMap ⁻¹' P i := hi
    rw [h] at this
    exact absurd this (Set.notMem_empty _)
  · have : p ∈ (Set.univ : Set (stdSimplex ℝ (Fin (n + 1)))) := Set.mem_univ p
    rw [← h] at this
    exact this

lemma Simplex.eq_of_forall_toContinuousMap_mem (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (σ : Simplex X n)
    {i j : ι} (hi : ∀ p, σ.toContinuousMap p ∈ P i) (hj : ∀ p, σ.toContinuousMap p ∈ P j) : i = j := by
  by_contra h
  obtain ⟨p₀⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
  exact Set.disjoint_left.mp (hdisj i j h) (hi p₀) (hj p₀)

variable (hP : ∀ i, IsClopen (P i)) (hcover : ∀ x, ∃ i, x ∈ P i)

def Simplex.coverIndex (σ : Simplex X n) : ι := (Simplex.exists_forall_toContinuousMap_mem P hP hcover σ).choose

lemma Simplex.toContinuousMap_mem_coverIndex (σ : Simplex X n) : ∀ p, σ.toContinuousMap p ∈ P (σ.coverIndex P hP hcover) :=
  (Simplex.exists_forall_toContinuousMap_mem P hP hcover σ).choose_spec

end SingularSimplex

open SingularSimplex

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  (X : TopCat.{w}) {ι : Type} [Finite ι] (P : ι → Set X)
  (hP : ∀ i, IsClopen (P i)) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
  (hcover : ∀ x, ∃ i, x ∈ P i)

abbrev singularChainsBiproductDesc :
    (⨁ fun i => singularChains C R (TopCat.of ↥(P i))) ⟶ singularChains C R X :=
  biproduct.desc fun i => singularChainsMap C R (subspaceInclusion X (P i))

def singularChainsBiproductDescDegreewise (n : ℕ) :
    (⨁ fun i => (singularChains C R (TopCat.of ↥(P i))).X n) ⟶ (singularChains C R X).X n :=
  biproduct.desc fun i => (singularChainsMap C R (subspaceInclusion X (P i))).f n

def singularChainsSplitDegreewise (n : ℕ) :
    (singularChains C R X).X n ⟶ ⨁ fun i => (singularChains C R (TopCat.of ↥(P i))).X n :=
  Sigma.desc fun (σ : Simplex X n) =>
    singularSimplexInclusion C R (TopCat.of ↥(P (σ.coverIndex P hP hcover))) n
        (σ.corestrict (P _) (σ.toContinuousMap_mem_coverIndex P hP hcover)) ≫
      biproduct.ι (fun i => (singularChains C R (TopCat.of ↥(P i))).X n) (σ.coverIndex P hP hcover)

include hdisj in
lemma simplexInclusion_comp_singularChainsSplitDegreewise (n : ℕ) (σ : Simplex X n) (i : ι) (h : ∀ p, σ.toContinuousMap p ∈ P i) :
    singularSimplexInclusion C R X n σ ≫ singularChainsSplitDegreewise C R X P hP hcover n =
      singularSimplexInclusion C R (TopCat.of ↥(P i)) n (σ.corestrict (P i) h) ≫
        biproduct.ι (fun i => (singularChains C R (TopCat.of ↥(P i))).X n) i := by
  rw [singularChainsSplitDegreewise, simplexInclusion_sigmaDesc]
  obtain rfl := Simplex.eq_of_forall_toContinuousMap_mem P hdisj σ (σ.toContinuousMap_mem_coverIndex P hP hcover) h
  rfl

include hdisj in
@[reassoc]
lemma biproductDescDegreewise_comp_splitDegreewise (n : ℕ) :
    singularChainsBiproductDescDegreewise C R X P n ≫ singularChainsSplitDegreewise C R X P hP hcover n = 𝟙 _ := by
  apply biproduct.hom_ext'
  intro i
  rw [singularChainsBiproductDescDegreewise, biproduct.ι_desc_assoc, Category.comp_id]
  apply singularChains_hom_ext
  intro τ
  rw [simplexInclusion_singularChainsMap_f_assoc,
    simplexInclusion_comp_singularChainsSplitDegreewise C R X P hP hdisj hcover n _ i (Simplex.toContinuousMap_map_subspaceInclusion_mem (P i) τ),
    Simplex.corestrict_map_subspaceInclusion]

include hdisj in
@[reassoc]
lemma splitDegreewise_comp_biproductDescDegreewise (n : ℕ) :
    singularChainsSplitDegreewise C R X P hP hcover n ≫ singularChainsBiproductDescDegreewise C R X P n = 𝟙 _ := by
  apply singularChains_hom_ext
  intro σ
  rw [← Category.assoc, simplexInclusion_comp_singularChainsSplitDegreewise C R X P hP hdisj hcover n σ _ (σ.toContinuousMap_mem_coverIndex P hP hcover),
    Category.assoc, singularChainsBiproductDescDegreewise, biproduct.ι_desc, Category.comp_id, simplexInclusion_singularChainsMap_f,
    Simplex.map_subspaceInclusion_corestrict]

include hP hdisj hcover in
lemma isIso_singularChainsBiproductDescDegreewise (n : ℕ) : IsIso (singularChainsBiproductDescDegreewise C R X P n) :=
  ⟨singularChainsSplitDegreewise C R X P hP hcover n, biproductDescDegreewise_comp_splitDegreewise C R X P hP hdisj hcover n,
    splitDegreewise_comp_biproductDescDegreewise C R X P hP hdisj hcover n⟩

include hP hdisj hcover in
lemma isIso_singularChainsBiproductDesc_f (n : ℕ) : IsIso ((singularChainsBiproductDesc C R X P).f n) := by
  change IsIso ((HomologicalComplex.eval C (ComplexShape.down ℕ) n).map (singularChainsBiproductDesc C R X P))
  rw [← biproduct.mapBiproduct_hom_desc]
  exact IsIso.comp_isIso' inferInstance (isIso_singularChainsBiproductDescDegreewise C R X P hP hdisj hcover n)

include hP hdisj hcover in
lemma isIso_singularChainsBiproductDesc : IsIso (singularChainsBiproductDesc C R X P) := by
  have := isIso_singularChainsBiproductDesc_f C R X P hP hdisj hcover
  exact HomologicalComplex.Hom.isIso_of_components _

def singularChainsBiproductIsoOfPartition :
    (⨁ fun i => singularChains C R (TopCat.of ↥(P i))) ≅ singularChains C R X :=
  haveI := isIso_singularChainsBiproductDesc C R X P hP hdisj hcover
  asIso (singularChainsBiproductDesc C R X P)

@[simp] lemma singularChainsBiproductIsoOfPartition_hom :
    (singularChainsBiproductIsoOfPartition C R X P hP hdisj hcover).hom =
      singularChainsBiproductDesc C R X P := rfl

def singularHomologyIsoBiproductOfClopenPartition (n : ℕ) :
    singularHomology C R X n ≅ ⨁ fun i => singularHomology C R (TopCat.of ↥(P i)) n :=
  ((HomologicalComplex.homologyFunctor C _ n).mapIso
      (singularChainsBiproductIsoOfPartition C R X P hP hdisj hcover)).symm ≪≫
    (HomologicalComplex.homologyFunctor C _ n).mapBiproduct _

@[reassoc (attr := simp)]
lemma biproductInclusion_comp_singularHomologyIsoBiproduct_inv (n : ℕ) (i : ι) :
    biproduct.ι _ i ≫ (singularHomologyIsoBiproductOfClopenPartition C R X P hP hdisj hcover n).inv =
      singularHomologyMap C R (subspaceInclusion X (P i)) n := by
  change biproduct.ι _ i ≫ ((HomologicalComplex.homologyFunctor C _ n).mapBiproduct _).inv ≫
    (HomologicalComplex.homologyFunctor C _ n).map (singularChainsBiproductDesc C R X P) = _
  rw [Functor.mapBiproduct_inv]
  erw [biproduct.ι_desc_assoc]
  change (HomologicalComplex.homologyFunctor C _ n).map _ ≫
    (HomologicalComplex.homologyFunctor C _ n).map _ = _
  rw [← Functor.map_comp, biproduct.ι_desc]
  rfl

end

section

variable {D : Type*} [Category D] [Abelian D] {J : Type} [Finite J] {A B : J → D}
  (p : ∀ j, A j ⟶ B j)

omit [Finite J] in
@[reassoc]
lemma biproduct_map_comp_map_cokernelProjection [HasBiproduct A] [HasBiproduct B]
    [HasBiproduct fun j => cokernel (p j)] :
    biproduct.map p ≫ biproduct.map (fun j => cokernel.π (p j)) = 0 := by
  apply biproduct.hom_ext'
  intro j
  rw [biproduct.ι_map_assoc, biproduct.ι_map, comp_zero, cokernel.condition_assoc, zero_comp]

def isColimitCokernelCoforkBiproductMap :
    IsColimit (CokernelCofork.ofπ (biproduct.map fun j => cokernel.π (p j))
      (biproduct_map_comp_map_cokernelProjection p)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => biproduct.desc fun j => cokernel.desc (p j) (biproduct.ι B j ≫ g) (by
      rw [← Category.assoc, ← biproduct.ι_map, Category.assoc, hg, comp_zero]))
    (fun g hg => by
      apply biproduct.hom_ext'
      intro j
      rw [biproduct.ι_map_assoc, biproduct.ι_desc, cokernel.π_desc])
    (fun g hg m hm => by
      apply biproduct.hom_ext'
      intro j
      rw [biproduct.ι_desc, ← cancel_epi (cokernel.π (p j)), cokernel.π_desc, ← Category.assoc,
        ← biproduct.ι_map (fun j => cokernel.π (p j)) j, Category.assoc, hm])

def cokernelBiproductMapIso : cokernel (biproduct.map p) ≅ ⨁ fun j => cokernel (p j) :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (isColimitCokernelCoforkBiproductMap p)

@[reassoc (attr := simp)]
lemma cokernelProjection_comp_cokernelBiproductMapIso_hom :
    cokernel.π (biproduct.map p) ≫ (cokernelBiproductMapIso p).hom =
      biproduct.map fun j => cokernel.π (p j) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

@[reassoc (attr := simp)]
lemma map_cokernelProjection_comp_cokernelBiproductMapIso_inv :
    (biproduct.map fun j => cokernel.π (p j)) ≫ (cokernelBiproductMapIso p).inv =
      cokernel.π (biproduct.map p) := by
  rw [← cokernelProjection_comp_cokernelBiproductMapIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc]
lemma cokernelProjection_inclusion_cokernelBiproductMapIso_inv (j : J) :
    cokernel.π (p j) ≫ biproduct.ι (fun j => cokernel (p j)) j ≫ (cokernelBiproductMapIso p).inv =
      biproduct.ι B j ≫ cokernel.π (biproduct.map p) := by
  rw [← map_cokernelProjection_comp_cokernelBiproductMapIso_inv, biproduct.ι_map_assoc]

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  (X : TopCat.{w}) {ι : Type} [Finite ι] (P : ι → Set X)
  (hP : ∀ i, IsClopen (P i)) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
  (hcover : ∀ x, ∃ i, x ∈ P i) (B : Set X)

abbrev traceOnPiece (i : ι) : Set ↥(P i) := Subtype.val ⁻¹' B

abbrev traceOnPieceInclusion (i : ι) : TopCat.of ↥(traceOnPiece X P B i) ⟶ TopCat.of ↥B :=
  TopCat.ofHom ⟨fun x => ⟨x.1.1, x.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

omit [Finite ι] in
lemma subspaceInclusion_comp_eq_traceOnPieceInclusion_comp (i : ι) :
    subspaceInclusion (TopCat.of ↥(P i)) (traceOnPiece X P B i) ≫ subspaceInclusion X (P i) =
      traceOnPieceInclusion X P B i ≫ subspaceInclusion X B := rfl

abbrev subspacePartition (i : ι) : Set ↥B := Subtype.val ⁻¹' P i

include hP in
omit [Finite ι] in
lemma isClopen_subspacePartition (i : ι) : IsClopen (subspacePartition X P B i) := (hP i).preimage continuous_subtype_val

include hdisj in
omit [Finite ι] in
lemma disjoint_subspacePartition (i j : ι) (h : i ≠ j) : Disjoint (subspacePartition X P B i) (subspacePartition X P B j) :=
  (hdisj i j h).preimage Subtype.val

include hcover in
omit [Finite ι] in
lemma exists_mem_subspacePartition (x : ↥B) : ∃ i, x ∈ subspacePartition X P B i := hcover x.1

def traceOnPieceHomeomorph (i : ι) : ↥(traceOnPiece X P B i) ≃ₜ ↥(subspacePartition X P B i) where
  toFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  invFun y := ⟨⟨y.1.1, y.2⟩, y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

omit [Finite ι] in
lemma traceOnPieceInclusion_eq (i : ι) : traceOnPieceInclusion X P B i =
    (TopCat.isoOfHomeo (traceOnPieceHomeomorph X P B i)).hom ≫ subspaceInclusion (TopCat.of ↥B) (subspacePartition X P B i) :=
  rfl

abbrev sumChainsOfSubspacePartition :
    (⨁ fun i => singularChains C R (TopCat.of ↥(traceOnPiece X P B i))) ⟶
      singularChains C R (TopCat.of ↥B) :=
  biproduct.desc fun i => singularChainsMap C R (traceOnPieceInclusion X P B i)

lemma sumChainsOfSubspacePartition_eq : sumChainsOfSubspacePartition C R X P B =
    (biproduct.mapIso fun i => ((singularChainComplexFunctor C).obj R).mapIso
        (TopCat.isoOfHomeo (traceOnPieceHomeomorph X P B i))).hom ≫
      singularChainsBiproductDesc C R (TopCat.of ↥B) (subspacePartition X P B) := by
  apply biproduct.hom_ext'
  intro i
  rw [biproduct.ι_desc, biproduct.mapIso_hom, biproduct.ι_map_assoc, biproduct.ι_desc,
    Functor.mapIso_hom]
  change _ = ((singularChainComplexFunctor C).obj R).map _ ≫
    ((singularChainComplexFunctor C).obj R).map _
  rw [← Functor.map_comp]
  rfl

include hP hdisj hcover in
lemma isIso_sumChainsOfSubspacePartition : IsIso (sumChainsOfSubspacePartition C R X P B) := by
  rw [sumChainsOfSubspacePartition_eq]
  haveI := isIso_singularChainsBiproductDesc C R (TopCat.of ↥B) (subspacePartition X P B) (isClopen_subspacePartition X P hP B)
    (disjoint_subspacePartition X P hdisj B) (exists_mem_subspacePartition X P hcover B)
  exact IsIso.comp_isIso' inferInstance this

abbrev sumChainsTraceInclusion :
    (⨁ fun i => singularChains C R (TopCat.of ↥(traceOnPiece X P B i))) ⟶
      ⨁ fun i => singularChains C R (TopCat.of ↥(P i)) :=
  biproduct.map fun i => singularChainsMap C R (subspaceInclusion (TopCat.of ↥(P i)) (traceOnPiece X P B i))

lemma sumChainsTraceInclusion_comp_singularChainsBiproductDesc :
    sumChainsTraceInclusion C R X P B ≫ singularChainsBiproductDesc C R X P =
      sumChainsOfSubspacePartition C R X P B ≫ singularChainsMap C R (subspaceInclusion X B) := by
  apply biproduct.hom_ext'
  intro i
  rw [biproduct.ι_map_assoc, biproduct.ι_desc, biproduct.ι_desc_assoc]
  exact singularChainsMap_comp_eq C R _ _ _ _ (subspaceInclusion_comp_eq_traceOnPieceInclusion_comp X P B i)

def relativeChainsIsoOfPartition :
    cokernel (singularChainsMap C R (subspaceInclusion X B)) ≅
      ⨁ fun i => cokernel (singularChainsMap C R (subspaceInclusion (TopCat.of ↥(P i)) (traceOnPiece X P B i))) :=
  haveI := isIso_sumChainsOfSubspacePartition C R X P hP hdisj hcover B
  haveI := isIso_singularChainsBiproductDesc C R X P hP hdisj hcover
  (cokernel.mapIso (sumChainsTraceInclusion C R X P B) (singularChainsMap C R (subspaceInclusion X B))
      (asIso (sumChainsOfSubspacePartition C R X P B)) (asIso (singularChainsBiproductDesc C R X P))
      (sumChainsTraceInclusion_comp_singularChainsBiproductDesc C R X P B)).symm ≪≫
    cokernelBiproductMapIso _

@[reassoc]
lemma biproductInclusion_comp_relativeChainsIsoOfPartition_inv (i : ι) :
    biproduct.ι _ i ≫ (relativeChainsIsoOfPartition C R X P hP hdisj hcover B).inv =
      relativeSingularChainsMap C R (subspaceInclusion (TopCat.of ↥(P i)) (traceOnPiece X P B i))
        (subspaceInclusion X B) (traceOnPieceInclusion X P B i) (subspaceInclusion X (P i)) (subspaceInclusion_comp_eq_traceOnPieceInclusion_comp X P B i) := by
  rw [← cancel_epi (cokernel.π _), cokernelProj_comp_relativeSingularChainsMap, relativeChainsIsoOfPartition,
    Iso.trans_inv, Iso.symm_inv, cokernel.mapIso_hom,
    cokernelProjection_inclusion_cokernelBiproductMapIso_inv_assoc
      (fun i => singularChainsMap C R (subspaceInclusion (TopCat.of ↥(P i)) (traceOnPiece X P B i))) i,
    cokernel.π_desc, asIso_hom, biproduct.ι_desc_assoc]

def relativeSingularHomologyIsoBiproductOfClopenPartition (n : ℕ) :
    relativeSingularHomology C R (subspaceInclusion X B) n ≅
      ⨁ fun i => relativeSingularHomology C R (subspaceInclusion (TopCat.of ↥(P i)) (traceOnPiece X P B i)) n :=
  (HomologicalComplex.homologyFunctor C _ n).mapIso
      (relativeChainsIsoOfPartition C R X P hP hdisj hcover B) ≪≫
    (HomologicalComplex.homologyFunctor C _ n).mapBiproduct _

@[reassoc (attr := simp)]
lemma biproductInclusion_comp_relativeHomologyIsoBiproduct_inv (n : ℕ) (i : ι) :
    biproduct.ι _ i ≫ (relativeSingularHomologyIsoBiproductOfClopenPartition C R X P hP hdisj hcover B n).inv =
      relativeSingularHomologyMap C R (subspaceInclusion (TopCat.of ↥(P i)) (traceOnPiece X P B i)) (subspaceInclusion X B)
        (traceOnPieceInclusion X P B i) (subspaceInclusion X (P i)) (subspaceInclusion_comp_eq_traceOnPieceInclusion_comp X P B i) n := by
  change biproduct.ι _ i ≫ ((HomologicalComplex.homologyFunctor C _ n).mapBiproduct _).inv ≫
    (HomologicalComplex.homologyFunctor C _ n).map
      (relativeChainsIsoOfPartition C R X P hP hdisj hcover B).inv = _
  rw [Functor.mapBiproduct_inv]
  erw [biproduct.ι_desc_assoc]
  change (HomologicalComplex.homologyFunctor C _ n).map _ ≫
    (HomologicalComplex.homologyFunctor C _ n).map _ = _
  rw [← Functor.map_comp, biproductInclusion_comp_relativeChainsIsoOfPartition_inv]
  rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
