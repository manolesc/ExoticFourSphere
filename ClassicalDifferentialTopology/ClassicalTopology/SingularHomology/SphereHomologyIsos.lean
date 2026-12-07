import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.OpenCoverExactSequence
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.HomotopyInvariance
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.ZerothHomologyPathComponents
import Mathlib.Analysis.Normed.Module.Connected

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

open SingularSimplex

section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def zerothHomotopyMap (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  Quotient.map f fun _ _ h => h.elim fun p => ⟨p.map f.continuous⟩

@[simp] lemma zerothHomotopyMap_mk (f : C(X, Y)) (x : X) :
    zerothHomotopyMap f (Quotient.mk (pathSetoid X) x) = Quotient.mk (pathSetoid Y) (f x) := rfl

@[simp] lemma zerothHomotopyMap_id : zerothHomotopyMap (ContinuousMap.id X) = id := by
  funext c
  induction c using Quotient.inductionOn
  rfl

lemma zerothHomotopyMap_comp (f : C(X, Y)) (g : C(Y, Z)) : zerothHomotopyMap (g.comp f) = zerothHomotopyMap g ∘ zerothHomotopyMap f := by
  funext c
  induction c using Quotient.inductionOn
  rfl

lemma zerothHomotopyMap_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) : zerothHomotopyMap f = zerothHomotopyMap g := by
  funext c
  induction c using Quotient.inductionOn with
  | h x =>
    obtain ⟨F⟩ := h
    exact Quotient.sound ⟨F.evalAt x⟩

def zerothHomotopyEquivOfHomotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) : ZerothHomotopy X ≃ ZerothHomotopy Y where
  toFun := zerothHomotopyMap e.toFun
  invFun := zerothHomotopyMap e.invFun
  left_inv c := by
    have := congrFun ((zerothHomotopyMap_comp e.toFun e.invFun).symm.trans
      ((zerothHomotopyMap_eq_of_homotopic e.left_inv).trans zerothHomotopyMap_id)) c
    exact this
  right_inv c := by
    have := congrFun ((zerothHomotopyMap_comp e.invFun e.toFun).symm.trans
      ((zerothHomotopyMap_eq_of_homotopic e.right_inv).trans zerothHomotopyMap_id)) c
    exact this

def zerothHomotopyEquivOfTotallyDisconnectedSpace [TotallyDisconnectedSpace X] : ZerothHomotopy X ≃ X where
  toFun := Quotient.lift id fun a b (h : Joined a b) => by
    obtain ⟨p⟩ := h
    have hs := (isPreconnected_range p.continuous).subsingleton
    simpa using hs ⟨0, rfl⟩ ⟨1, rfl⟩
  invFun := Quotient.mk _
  left_inv c := by
    induction c using Quotient.inductionOn
    rfl
  right_inv x := rfl

abbrev uniqueZerothHomotopy [PathConnectedSpace X] : Unique (ZerothHomotopy X) :=
  have h := pathConnectedSpace_iff_zerothHomotopy.mp ‹_›
  haveI := h.2
  uniqueOfSubsingleton h.1.some

end

section

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {X Y : TopCat.{w}} (f : X ⟶ Y)

lemma SingularSimplex.Simplex.pathComponent_map (σ : Simplex X 0) :
    Simplex.pathComponent (X := Y) ((TopCat.toSSet.map f).app (op ⦋0⦌) σ) =
      zerothHomotopyMap f.hom σ.pathComponent := rfl

@[reassoc]
lemma singularChainsMap_f_zero_augmentationPathComponents :
    (singularChainsMap C R f).f 0 ≫ augmentationPathComponents C R Y =
      augmentationPathComponents C R X ≫ Sigma.map' (zerothHomotopyMap f.hom) (fun _ => 𝟙 R) := by
  apply singularChains_hom_ext
  intro σ
  rw [simplexInclusion_singularChainsMap_f_assoc, simplexInclusion_augmentationPathComponents, simplexInclusion_augmentationPathComponents_assoc,
    SingularSimplex.Simplex.pathComponent_map, Sigma.ι_comp_map', Category.id_comp]

variable [CategoryWithHomology C]

abbrev singularChainsHomologyZeroIso (X : TopCat.{w}) :
    (singularChains C R X).homology 0 ≅ ∐ fun _ : ZerothHomotopy X => R :=
  homologyZeroIsoCoprodPathComponents C R X

omit [HasCoproducts C] in
lemma singularChainsHomologyZeroIso_hom_eq [HasCoproducts.{w} C] (X : TopCat.{w}) :
    (singularChainsHomologyZeroIso C R X).hom =
      (singularChains C R X).homologyι 0 ≫ (opcyclesZeroIsoCoprodPathComponents C R X).hom := rfl

omit [HasCoproducts C] in
@[reassoc]
lemma pOpcycles_opcyclesZeroIsoCoprodPathComponents_hom [HasCoproducts.{w} C] (X : TopCat.{w}) :
    (singularChains C R X).pOpcycles 0 ≫ (opcyclesZeroIsoCoprodPathComponents C R X).hom =
      augmentationPathComponents C R X := by
  simp [opcyclesZeroIsoCoprodPathComponents]

@[reassoc]
lemma opcyclesMap_opcyclesZeroIsoCoprodPathComponents_hom :
    HomologicalComplex.opcyclesMap (singularChainsMap C R f) 0 ≫ (opcyclesZeroIsoCoprodPathComponents C R Y).hom =
      (opcyclesZeroIsoCoprodPathComponents C R X).hom ≫ Sigma.map' (zerothHomotopyMap f.hom) (fun _ => 𝟙 R) := by
  rw [← cancel_epi ((singularChains C R X).pOpcycles 0), HomologicalComplex.p_opcyclesMap_assoc,
    pOpcycles_opcyclesZeroIsoCoprodPathComponents_hom, pOpcycles_opcyclesZeroIsoCoprodPathComponents_hom_assoc]
  exact singularChainsMap_f_zero_augmentationPathComponents C R f

@[reassoc]
lemma homologyMap_singularChainsHomologyZeroIso_hom :
    HomologicalComplex.homologyMap (singularChainsMap C R f) 0 ≫ (singularChainsHomologyZeroIso C R Y).hom =
      (singularChainsHomologyZeroIso C R X).hom ≫ Sigma.map' (zerothHomotopyMap f.hom) (fun _ => 𝟙 R) := by
  rw [singularChainsHomologyZeroIso_hom_eq, singularChainsHomologyZeroIso_hom_eq, HomologicalComplex.homologyι_naturality_assoc,
    Category.assoc, opcyclesMap_opcyclesZeroIsoCoprodPathComponents_hom]

@[reassoc]
lemma singularHomologyMap_homologyZeroIsoCoprodPathComponents_hom :
    singularHomologyMap C R f 0 ≫ (homologyZeroIsoCoprodPathComponents C R Y).hom =
      (homologyZeroIsoCoprodPathComponents C R X).hom ≫ Sigma.map' (zerothHomotopyMap f.hom) (fun _ => 𝟙 R) :=
  homologyMap_singularChainsHomologyZeroIso_hom C R f

abbrev codiagonal (J : Type w) : (∐ fun _ : J => R) ⟶ R := Sigma.desc fun _ => 𝟙 R

omit [CategoryWithHomology C] [Preadditive C] in
@[reassoc (attr := simp)]
lemma sigmaMap_codiagonal {J K : Type w} (p : J → K) :
    Sigma.map' p (fun _ => 𝟙 R) ≫ codiagonal C R K = codiagonal C R J := by
  apply Sigma.hom_ext; intro j
  rw [Sigma.ι_desc]
  exact ((Sigma.ι_comp_map'_assoc _ _ _ _).trans (by rw [Category.id_comp, Sigma.ι_desc]))

variable (X) in
def homologyZeroAugmentation : singularHomology C R X 0 ⟶ R := (homologyZeroIsoCoprodPathComponents C R X).hom ≫ codiagonal C R _

@[simp] lemma homologyZeroIsoCoprodPathComponents_hom_codiagonal (X : TopCat.{w}) :
    (homologyZeroIsoCoprodPathComponents C R X).hom ≫ codiagonal C R _ = homologyZeroAugmentation C R X := rfl

@[reassoc (attr := simp)]
lemma singularHomologyMap_homologyZeroAugmentation : singularHomologyMap C R f 0 ≫ homologyZeroAugmentation C R Y = homologyZeroAugmentation C R X := by
  rw [homologyZeroAugmentation, singularHomologyMap_homologyZeroIsoCoprodPathComponents_hom_assoc, sigmaMap_codiagonal, homologyZeroAugmentation]

variable (X) in
def homologyZeroIsoOfPathConnected [PathConnectedSpace X] : singularHomology C R X 0 ≅ R :=
  letI := uniqueZerothHomotopy (X := X)
  homologyZeroIsoCoprodPathComponents C R X ≪≫ coproductUniqueIso C R

@[simp] lemma homologyZeroIsoOfPathConnected_hom [PathConnectedSpace X] :
    (homologyZeroIsoOfPathConnected C R X).hom = homologyZeroAugmentation C R X := rfl

lemma isIso_singularHomologyMap_zero [PathConnectedSpace X] [PathConnectedSpace Y] : IsIso (singularHomologyMap C R f 0) := by
  have h : singularHomologyMap C R f 0 = (homologyZeroIsoOfPathConnected C R X).hom ≫ (homologyZeroIsoOfPathConnected C R Y).inv := by
    rw [Iso.eq_comp_inv, homologyZeroIsoOfPathConnected_hom, homologyZeroIsoOfPathConnected_hom, singularHomologyMap_homologyZeroAugmentation]
  rw [h]
  infer_instance

end

section

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [HasBinaryBiproducts C] (R : C) {J : Type w} (ε : J ≃ Bool)

def coprodIsoBiprodOfEquivBool : (∐ fun _ : J => R) ≅ R ⊞ R where
  hom := Sigma.desc fun j => bif ε j then biprod.inl else biprod.inr
  inv := biprod.desc (Sigma.ι (fun _ : J => R) (ε.symm true))
    (Sigma.ι (fun _ : J => R) (ε.symm false))
  hom_inv_id := by
    apply Sigma.hom_ext; intro j
    rw [Sigma.ι_desc_assoc, Category.comp_id]
    cases h : ε j
    · have hj : ε.symm false = j := by rw [← h, Equiv.symm_apply_apply]
      simp [hj]
    · have hj : ε.symm true = j := by rw [← h, Equiv.symm_apply_apply]
      simp [hj]
  inv_hom_id := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, Sigma.ι_desc, Equiv.apply_symm_apply, Category.comp_id]
      rfl
    · rw [biprod.inr_desc_assoc, Sigma.ι_desc, Equiv.apply_symm_apply, Category.comp_id]
      rfl

@[reassoc (attr := simp)]
lemma sigmaInclusion_coprodIsoBiprodOfEquivBool_hom (j : J) :
    Sigma.ι (fun _ : J => R) j ≫ (coprodIsoBiprodOfEquivBool C R ε).hom =
      bif ε j then biprod.inl else biprod.inr :=
  Sigma.ι_desc _ _

@[reassoc (attr := simp)]
lemma coprodIsoBiprodOfEquivBool_hom_desc :
    (coprodIsoBiprodOfEquivBool C R ε).hom ≫ biprod.desc (𝟙 R) (𝟙 R) = codiagonal C R J := by
  apply Sigma.hom_ext; intro j
  rw [sigmaInclusion_coprodIsoBiprodOfEquivBool_hom_assoc, Sigma.ι_desc]
  cases ε j <;> simp

omit [HasCoproducts C] in
@[reassoc]
lemma antidiagonal_comp_eq_zero :
    biprod.lift (𝟙 R) (-𝟙 R) ≫
      biprod.lift (biprod.desc (𝟙 R) (𝟙 R)) (-biprod.desc (𝟙 R) (𝟙 R)) = 0 := by
  ext <;> simp

omit [HasCoproducts C] in
def antidiagonalIsKernelSumNegSum :
    IsLimit (KernelFork.ofι (biprod.lift (𝟙 R) (-𝟙 R)) (antidiagonal_comp_eq_zero C R)) :=
  KernelFork.IsLimit.ofι _ _ (fun g _ => g ≫ biprod.fst)
    (fun g hg => by
      have h₁ := hg =≫ biprod.fst
      rw [Category.assoc, biprod.lift_fst, zero_comp, biprod.desc_eq, Category.comp_id,
        Category.comp_id, Preadditive.comp_add] at h₁
      have h₂ : g ≫ biprod.snd = -(g ≫ biprod.fst) := eq_neg_of_add_eq_zero_right h₁
      ext
      · simp
      · simp [h₂])
    (fun g hg m hm => by subst hm; simp)

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  (X : TopCat.{w}) (U V : Set X) [QuasiIso (smallChainsInclusion C R X (pairCover U V))]

omit [QuasiIso (smallChainsInclusion C R X (pairCover U V))] in
lemma interHomologyToBiprod_eq (n : ℕ) :
    interHomologyToBiprod C R U V n =
      biprod.lift (singularHomologyMap C R (subspaceInclusionOfSubset (Set.inter_subset_left : U ∩ V ⊆ U)) n)
        (-singularHomologyMap C R (subspaceInclusionOfSubset (Set.inter_subset_right : U ∩ V ⊆ V)) n) := rfl

omit [QuasiIso (smallChainsInclusion C R X (pairCover U V))] in
lemma interHomologyToBiprod_zero_comp_biprodMap_eq_codiagonal [PathConnectedSpace U] [PathConnectedSpace V] :
    interHomologyToBiprod C R U V 0 ≫
        biprod.map (homologyZeroIsoOfPathConnected C R (TopCat.of U)).hom (homologyZeroIsoOfPathConnected C R (TopCat.of V)).hom =
      (homologyZeroIsoCoprodPathComponents C R (TopCat.of ↥(U ∩ V))).hom ≫
        biprod.lift (codiagonal C R _) (-codiagonal C R _) := by
  rw [interHomologyToBiprod_eq]
  ext
  · simp; rfl
  · simp; rfl

omit [QuasiIso (smallChainsInclusion C R X (pairCover U V))] in
lemma interHomologyToBiprod_zero_comp_biprodMap_of_equivBool [PathConnectedSpace U] [PathConnectedSpace V]
    (ε : ZerothHomotopy ↥(U ∩ V) ≃ Bool) :
    interHomologyToBiprod C R U V 0 ≫
        biprod.map (homologyZeroIsoOfPathConnected C R (TopCat.of U)).hom (homologyZeroIsoOfPathConnected C R (TopCat.of V)).hom =
      (homologyZeroIsoCoprodPathComponents C R (TopCat.of ↥(U ∩ V)) ≪≫ coprodIsoBiprodOfEquivBool C R ε).hom ≫
        biprod.lift (biprod.desc (𝟙 R) (𝟙 R)) (-biprod.desc (𝟙 R) (𝟙 R)) := by
  rw [interHomologyToBiprod_zero_comp_biprodMap_eq_codiagonal, Iso.trans_hom, Category.assoc]
  ext <;> simp

lemma coverConnectingHom_comp_coprodIsoBiprod_comp_eq_zero [PathConnectedSpace U] [PathConnectedSpace V]
    (ε : ZerothHomotopy ↥(U ∩ V) ≃ Bool) :
    (coverConnectingHom C R X U V 1 0 rfl ≫
        (homologyZeroIsoCoprodPathComponents C R (TopCat.of ↥(U ∩ V)) ≪≫ coprodIsoBiprodOfEquivBool C R ε).hom) ≫
      biprod.lift (biprod.desc (𝟙 R) (𝟙 R)) (-biprod.desc (𝟙 R) (𝟙 R)) = 0 := by
  rw [Category.assoc, ← interHomologyToBiprod_zero_comp_biprodMap_of_equivBool, coverConnectingHom_interHomologyToBiprod_assoc, zero_comp]

def homologyOneIsoOfTwoPathComponents [PathConnectedSpace U] [PathConnectedSpace V]
    (hU : IsZero (singularHomology C R (TopCat.of U) 1)) (hV : IsZero (singularHomology C R (TopCat.of V) 1))
    (ε : ZerothHomotopy ↥(U ∩ V) ≃ Bool) : singularHomology C R X 1 ≅ R :=
  have hS : (ShortComplex.mk _ _ (coverConnectingHom_comp_coprodIsoBiprod_comp_eq_zero C R X U V ε)).Exact := by
    refine ShortComplex.exact_of_iso ?_ (homology_exact_at_inter C R X U V 1 0 rfl)
    exact ShortComplex.isoMk (Iso.refl _)
      (homologyZeroIsoCoprodPathComponents C R (TopCat.of ↥(U ∩ V)) ≪≫ coprodIsoBiprodOfEquivBool C R ε)
      (biprod.mapIso (homologyZeroIsoOfPathConnected C R (TopCat.of U)) (homologyZeroIsoOfPathConnected C R (TopCat.of V)))
      (by simp) (by simpa using (interHomologyToBiprod_zero_comp_biprodMap_of_equivBool C R X U V ε).symm)
  have : Mono (coverConnectingHom C R X U V 1 0 rfl) :=
    (homology_exact_at_space C R X U V 1 0 rfl).mono_g
      (((biprod_isZero_iff _ _).mpr ⟨hU, hV⟩).eq_of_src _ _)
  have : Mono (ShortComplex.mk _ _ (coverConnectingHom_comp_coprodIsoBiprod_comp_eq_zero C R X U V ε)).f :=
    mono_comp _ _
  IsLimit.conePointUniqueUpToIso hS.fIsKernel (antidiagonalIsKernelSumNegSum C R)

end

def SmallChainsInclusionQuasiIso.{w', v', u'} (C : Type u') [Category.{v'} C] [Preadditive C]
    [HasCoproducts.{w'} C] [CategoryWithHomology C] (R : C) : Prop :=
  ∀ (X : TopCat.{w'}) (U V : Set X), IsOpen U → IsOpen V → U ∪ V = Set.univ →
    QuasiIso (smallChainsInclusion C R X (pairCover U V))

section

open unitSphere

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

lemma one_lt_rank_realInnerProductSpace_fin_add_two (n : ℕ) :
    1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 2))) :=
  Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; omega)

instance instPathConnectedSpaceUnitSphereSucc (n : ℕ) : PathConnectedSpace (unitSphere (n + 1)) :=
  isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (one_lt_rank_realInnerProductSpace_fin_add_two n) 0 zero_le_one)

instance instPathConnectedSpaceAwayFromAntipodal (n : ℕ) (v : unitSphere (n + 2)) :
    PathConnectedSpace ↥(awayFrom v ∩ awayFrom (-v)) :=
  haveI := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank (one_lt_rank_realInnerProductSpace_fin_add_two n)
      (0 : EuclideanSpace ℝ (Fin (n + 2))))
  (awayFromAntipodalHomeomorph v).symm.surjective.pathConnectedSpace
    (awayFromAntipodalHomeomorph v).symm.continuous

abbrev sphereComplNorthPole (n : ℕ) : Set (unitSphere (n + 1)) := awayFrom (northPole (n + 1))

abbrev sphereComplSouthPole (n : ℕ) : Set (unitSphere (n + 1)) := awayFrom (-northPole (n + 1))

abbrev unitSphereTopCat (n : ℕ) : TopCat.{0} := TopCat.of (unitSphere n)

lemma quasiIso_smallChainsInclusion_sphereComplPoles (hS : SmallChainsInclusionQuasiIso.{0} C R) (n : ℕ) :
    QuasiIso (smallChainsInclusion C R (unitSphereTopCat (n + 1)) (pairCover (sphereComplNorthPole n) (sphereComplSouthPole n))) :=
  hS _ _ _ (isOpen_awayFrom _) (isOpen_awayFrom _) (awayFrom_union_awayFrom_neg _)

def singularHomologyUnitSphereSuccIso (hS : SmallChainsInclusionQuasiIso.{0} C R) (n k : ℕ) :
    singularHomology C R (unitSphereTopCat (n + 1)) (k + 2) ≅ singularHomology C R (unitSphereTopCat n) (k + 1) :=
  haveI := quasiIso_smallChainsInclusion_sphereComplPoles C R hS n
  coverConnectingIso C R (unitSphereTopCat (n + 1)) (sphereComplNorthPole n) (sphereComplSouthPole n) (k + 2) (k + 1) rfl
      (isZero_singularHomology_awayFrom C R _ (Nat.succ_ne_zero _)) (isZero_singularHomology_awayFrom C R _ (Nat.succ_ne_zero _))
      (isZero_singularHomology_awayFrom C R _ (Nat.succ_ne_zero _)) (isZero_singularHomology_awayFrom C R _ (Nat.succ_ne_zero _)) ≪≫
    singularHomologyAwayFromAntipodalIsoUnitSphere C R (northPole (n + 1)) (k + 1)

lemma isZero_singularHomology_one_unitSphere (hS : SmallChainsInclusionQuasiIso.{0} C R) (n : ℕ) :
    IsZero (singularHomology C R (unitSphereTopCat (n + 1 + 1)) 1) := by
  haveI := quasiIso_smallChainsInclusion_sphereComplPoles C R hS (n + 1)
  haveI : IsIso (singularHomologyMap C R (subspaceInclusionOfSubset (X := unitSphereTopCat (n + 1 + 1))
      (Set.inter_subset_left : sphereComplNorthPole (n + 1) ∩ sphereComplSouthPole (n + 1) ⊆ sphereComplNorthPole (n + 1))) 0) :=
    isIso_singularHomologyMap_zero C R _
  haveI : Mono (interHomologyToBiprod C R (X := unitSphereTopCat (n + 1 + 1)) (sphereComplNorthPole (n + 1)) (sphereComplSouthPole (n + 1)) 0) := by
    rw [interHomologyToBiprod_eq]
    exact mono_of_mono_fac (biprod.lift_fst _ _)
  have h0 : coverConnectingHom C R (unitSphereTopCat (n + 1 + 1)) (sphereComplNorthPole (n + 1)) (sphereComplSouthPole (n + 1)) 1 0 rfl = 0 :=
    zero_of_comp_mono _ (coverConnectingHom_interHomologyToBiprod C R _ _ _ 1 0 rfl)
  haveI : Mono (coverConnectingHom C R (unitSphereTopCat (n + 1 + 1)) (sphereComplNorthPole (n + 1)) (sphereComplSouthPole (n + 1)) 1 0 rfl) :=
    (homology_exact_at_space C R _ _ _ 1 0 rfl).mono_g (((biprod_isZero_iff _ _).mpr
      ⟨isZero_singularHomology_awayFrom C R _ one_ne_zero, isZero_singularHomology_awayFrom C R _ one_ne_zero⟩).eq_of_src _ _)
  exact IsZero.of_mono_eq_zero _ h0

def zerothHomotopyCircleComplPolesEquivBool : ZerothHomotopy ↥(sphereComplNorthPole 0 ∩ sphereComplSouthPole 0) ≃ Bool :=
  (zerothHomotopyEquivOfHomotopyEquiv (awayFromAntipodalHomotopyEquiv (northPole (0 + 1)))).trans
    (zerothHomotopyEquivOfTotallyDisconnectedSpace.trans zeroEquivBool)

def singularHomologyOneCircleIso (hS : SmallChainsInclusionQuasiIso.{0} C R) : singularHomology C R (unitSphereTopCat (0 + 1)) 1 ≅ R :=
  haveI := quasiIso_smallChainsInclusion_sphereComplPoles C R hS 0
  homologyOneIsoOfTwoPathComponents C R (unitSphereTopCat (0 + 1)) (sphereComplNorthPole 0) (sphereComplSouthPole 0)
    (isZero_singularHomology_awayFrom C R _ one_ne_zero) (isZero_singularHomology_awayFrom C R _ one_ne_zero)
    zerothHomotopyCircleComplPolesEquivBool

noncomputable def singularHomologyUnitSphereSuccTopIso (hS : SmallChainsInclusionQuasiIso.{0} C R) (n : ℕ) :
    singularHomology C R (unitSphereTopCat (n + 1)) (n + 1) ≅ R :=
  match n with
  | 0 => singularHomologyOneCircleIso C R hS
  | n + 1 => singularHomologyUnitSphereSuccIso C R hS (n + 1) n ≪≫ singularHomologyUnitSphereSuccTopIso hS n

theorem isZero_singularHomology_unitSphere_of_ne (hS : SmallChainsInclusionQuasiIso.{0} C R) (n k : ℕ) (hk : k ≠ 0)
    (hkn : k ≠ n) : IsZero (singularHomology C R (unitSphereTopCat n) k) :=
  match n, k, hk, hkn with
  | 0, _, hk, _ => isZero_singularHomology_unitSphere_zero C R hk
  | _ + 1, 0, hk, _ => absurd rfl hk
  | 0 + 1, 1, _, hkn => absurd rfl hkn
  | _ + 1 + 1, 1, _, _ => isZero_singularHomology_one_unitSphere C R hS _
  | n + 1, k + 2, _, hkn =>
    (isZero_singularHomology_unitSphere_of_ne hS n (k + 1) (Nat.succ_ne_zero _) (by omega)).of_iso
      (singularHomologyUnitSphereSuccIso C R hS n k)

theorem isZero_singularHomology_unitSphere (hS : SmallChainsInclusionQuasiIso.{0} C R) {n k : ℕ} (hk : k ≠ 0) (hkn : k ≠ n) :
    IsZero (singularHomology C R (TopCat.of (unitSphere n)) k) :=
  isZero_singularHomology_unitSphere_of_ne C R hS n k hk hkn

def singularHomologyUnitSphereSelfIso (hS : SmallChainsInclusionQuasiIso.{0} C R) (n : ℕ) (hn : n ≠ 0) :
    singularHomology C R (TopCat.of (unitSphere n)) n ≅ R :=
  match n, hn with
  | 0, h => absurd rfl h
  | n + 1, _ => singularHomologyUnitSphereSuccTopIso C R hS n

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
