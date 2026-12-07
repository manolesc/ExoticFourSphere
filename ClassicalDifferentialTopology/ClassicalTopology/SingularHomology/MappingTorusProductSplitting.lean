import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.MappingTorusSemiconjugacy

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits ContinuousMap Set

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace MappingTorusExactSequence

open MappingTorusOpenCover ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace BiprodEndExactness

variable {F F' : Type w} [TopologicalSpace F] [TopologicalSpace F'] (f : C(F, F'))
  (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

abbrev fibreProjectionHomologyMap (n : ℕ) : mappingTorusHomology (Homeomorph.refl F) C R n ⟶ fibreHomology C R (F := F) n :=
  singularHomologyMap C R (TopCat.ofHom (fibreProjection F)) n

variable (F) in
lemma monodromyHomologyMap_refl (n : ℕ) : monodromyHomologyMap (Homeomorph.refl F) C R n = 𝟙 _ :=
  singularHomologyMap_id C R (TopCat.of F) n

variable (F) in
lemma monodromyHomologyMap_refl_sub_id (n : ℕ) : monodromyHomologyMap (Homeomorph.refl F) C R n - 𝟙 _ = 0 := by
  rw [monodromyHomologyMap_refl, sub_self]

variable (F) in
@[reassoc (attr := simp)]
lemma fibreInclusionHomologyMap_comp_fibreProjectionHomologyMap (c : ℝ) (n : ℕ) : fibreInclusionHomologyMap (Homeomorph.refl F) C R c n ≫ fibreProjectionHomologyMap C R n = 𝟙 _ := by
  rw [← singularHomologyMap_comp, ← TopCat.ofHom_comp, fibreProjection_comp_fibreInclusion, TopCat.ofHom_id, singularHomologyMap_id]

variable (F) in
lemma mono_fibreInclusionHomologyMap_refl (c : ℝ) (n : ℕ) : Mono (fibreInclusionHomologyMap (Homeomorph.refl F) C R c n) :=
  (exact_monodromy_sub_id_fibreInclusion (Homeomorph.refl F) C R c n).mono_g (monodromyHomologyMap_refl_sub_id F C R n)

variable (F) in
lemma epi_connectingHom_refl (n m : ℕ) (h : m + 1 = n) : Epi (connectingHom (Homeomorph.refl F) C R n m h) :=
  (exact_connectingHom_monodromy_sub_id (Homeomorph.refl F) C R n m h).epi_f (monodromyHomologyMap_refl_sub_id F C R m)

variable (F) in
abbrev reflShortComplex (n m : ℕ) (h : m + 1 = n) : ShortComplex C :=
  ShortComplex.mk (fibreInclusionHomologyMap (Homeomorph.refl F) C R 0 n) (connectingHom (Homeomorph.refl F) C R n m h)
    (fibreInclusion_comp_connectingHom_eq_zero _ C R 0 n m h)

variable (F) in
theorem reflShortComplex_shortExact (n m : ℕ) (h : m + 1 = n) : (reflShortComplex F C R n m h).ShortExact :=
  ShortComplex.ShortExact.mk' (exact_fibreInclusion_connectingHom _ C R 0 n m h) (mono_fibreInclusionHomologyMap_refl F C R 0 n) (epi_connectingHom_refl F C R n m h)

variable (F) in
def reflSplitting (n m : ℕ) (h : m + 1 = n) : (reflShortComplex F C R n m h).Splitting :=
  ShortComplex.Splitting.ofExactOfRetraction _ (reflShortComplex_shortExact F C R n m h).exact (fibreProjectionHomologyMap C R n)
    (fibreInclusionHomologyMap_comp_fibreProjectionHomologyMap F C R 0 n) (epi_connectingHom_refl F C R n m h)

variable (F) in
def mappingTorusHomologyReflIsoBiprod (n m : ℕ) (h : m + 1 = n) : mappingTorusHomology (Homeomorph.refl F) C R n ≅ fibreHomology C R (F := F) n ⊞ fibreHomology C R (F := F) m :=
  (reflSplitting F C R n m h).isoBinaryBiproduct

variable (F) in
@[simp] lemma mappingTorusHomologyReflIsoBiprod_hom (n m : ℕ) (h : m + 1 = n) :
    (mappingTorusHomologyReflIsoBiprod F C R n m h).hom = biprod.lift (fibreProjectionHomologyMap C R n) (connectingHom (Homeomorph.refl F) C R n m h) := rfl

variable (F) in
@[reassoc (attr := simp)]
lemma mappingTorusHomologyReflIsoBiprod_hom_fst (n m : ℕ) (h : m + 1 = n) : (mappingTorusHomologyReflIsoBiprod F C R n m h).hom ≫ biprod.fst = fibreProjectionHomologyMap C R n := by
  rw [mappingTorusHomologyReflIsoBiprod_hom, biprod.lift_fst]

variable (F) in
@[reassoc (attr := simp)]
lemma mappingTorusHomologyReflIsoBiprod_hom_snd (n m : ℕ) (h : m + 1 = n) :
    (mappingTorusHomologyReflIsoBiprod F C R n m h).hom ≫ biprod.snd = connectingHom (Homeomorph.refl F) C R n m h := by
  rw [mappingTorusHomologyReflIsoBiprod_hom, biprod.lift_snd]

abbrev mappingTorusReflMap : mappingTorusObj (Homeomorph.refl F) ⟶ mappingTorusObj (Homeomorph.refl F') :=
  mapOfSemiconjHom (Homeomorph.refl F) (Homeomorph.refl F') f (fun _ => rfl)

@[reassoc]
lemma fibreProjectionHomologyMap_naturality (n : ℕ) : fibreProjectionHomologyMap C R n ≫ fibreHomologyMap f C R n = singularHomologyMap C R (mappingTorusReflMap f) n ≫ fibreProjectionHomologyMap C R n := by
  rw [← singularHomologyMap_comp, ← singularHomologyMap_comp, ← TopCat.ofHom_comp, ← TopCat.ofHom_comp, fibreProjection_comp_mapOfSemiconj]

@[reassoc]
theorem mappingTorusHomologyReflIsoBiprod_naturality (n m : ℕ) (h : m + 1 = n) :
    singularHomologyMap C R (mappingTorusReflMap f) n ≫ (mappingTorusHomologyReflIsoBiprod F' C R n m h).hom =
      (mappingTorusHomologyReflIsoBiprod F C R n m h).hom ≫ biprod.map (fibreHomologyMap f C R n) (fibreHomologyMap f C R m) := by
  apply biprod.hom_ext
  · simp only [Category.assoc, mappingTorusHomologyReflIsoBiprod_hom_fst, biprod.map_fst, mappingTorusHomologyReflIsoBiprod_hom_fst_assoc]
    exact (fibreProjectionHomologyMap_naturality f C R n).symm
  · simp only [Category.assoc, mappingTorusHomologyReflIsoBiprod_hom_snd, biprod.map_snd, mappingTorusHomologyReflIsoBiprod_hom_snd_assoc]
    exact (connectingHom_semiconj _ _ f _ C R n m h).symm

variable (F) in
abbrev prodAddCircle : TopCat.{w} := TopCat.of (F × AddCircle (1 : ℝ))

variable (F) in
def singularHomologyProdAddCircleIso (n m : ℕ) (h : m + 1 = n) : singularHomology C R (prodAddCircle F) n ≅ fibreHomology C R (F := F) n ⊞ fibreHomology C R (F := F) m :=
  singularHomologyIsoOfHomeomorph C R (prodAddCircleHomeomorph F) n ≪≫ mappingTorusHomologyReflIsoBiprod F C R n m h

@[reassoc]
theorem singularHomologyProdAddCircleIso_naturality (n m : ℕ) (h : m + 1 = n) :
    singularHomologyMap C R (TopCat.ofHom (f.prodMap (ContinuousMap.id (AddCircle (1 : ℝ))))) n ≫ (singularHomologyProdAddCircleIso F' C R n m h).hom =
      (singularHomologyProdAddCircleIso F C R n m h).hom ≫ biprod.map (fibreHomologyMap f C R n) (fibreHomologyMap f C R m) := by
  simp only [singularHomologyProdAddCircleIso, Iso.trans_hom, singularHomologyIsoOfHomeomorph_hom, Category.assoc]
  rw [← singularHomologyMap_comp_assoc, ← TopCat.ofHom_comp, ← mapOfSemiconj_comp_prodAddCircleHomeomorph, TopCat.ofHom_comp,
    singularHomologyMap_comp_assoc]
  exact congrArg (singularHomologyMap C R _ n ≫ ·) (mappingTorusHomologyReflIsoBiprod_naturality f C R n m h)

end MappingTorusExactSequence

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
