import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.OpenCoverExactSequence
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.ClopenSumAdditivity
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.TorusOpenCover

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits ContinuousMap Set

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

section

variable {C : Type u} [Category.{v} C] [Abelian C] (A : C)

abbrev addNegAddEndomorphism : A ⊞ A ⟶ A ⊞ A :=
  biprod.lift (biprod.desc (𝟙 A) (𝟙 A)) (-biprod.desc (𝟙 A) (𝟙 A))

omit [Abelian C] in
lemma biprod_lift_id_neg_comp_desc_id_eq_zero [Preadditive C] [HasBinaryBiproduct A A] :
    biprod.lift (𝟙 A) (-𝟙 A) ≫ biprod.desc (𝟙 A) (𝟙 A) = 0 := by
  rw [biprod.lift_desc]; simp

def antidiagonalIsKernelCodiagonal :
    IsLimit (KernelFork.ofι (biprod.lift (𝟙 A) (-𝟙 A)) (biprod_lift_id_neg_comp_desc_id_eq_zero A)) :=
  KernelFork.IsLimit.ofι _ _ (fun s _ => s ≫ biprod.fst)
    (fun s hs => by
      have hs' : s ≫ biprod.fst + s ≫ biprod.snd = 0 := by
        simpa [biprod.desc_eq, Preadditive.comp_add] using hs
      apply biprod.hom_ext
      · simp
      · simp [eq_neg_of_add_eq_zero_right hs'])
    (fun s _ m hm => by
      try dsimp only
      erw [← hm, Category.assoc, biprod.lift_fst, Category.comp_id])

def kernelCodiagonalIso : kernel (biprod.desc (𝟙 A) (𝟙 A)) ≅ A :=
  IsLimit.conePointUniqueUpToIso (kernelIsKernel _) (antidiagonalIsKernelCodiagonal A)

@[reassoc (attr := simp)]
lemma kernelCodiagonalIso_inv_kernelInclusion :
    (kernelCodiagonalIso A).inv ≫ kernel.ι (biprod.desc (𝟙 A) (𝟙 A)) =
      biprod.lift (𝟙 A) (-𝟙 A) :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero

end

namespace TorusOpenCover

open AddCircleArcCover

def interOverLowerArc : Set ↥(complHalfProd ∩ complZeroProd) := {x | x.1.1 ∈ arcZeroHalf}

@[simp] lemma mem_interOverLowerArc {x : ↥(complHalfProd ∩ complZeroProd)} : x ∈ interOverLowerArc ↔ x.1.1 ∈ arcZeroHalf := Iff.rfl

lemma fst_mem_complHalf_inter_complZero (x : ↥(complHalfProd ∩ complZeroProd)) : x.1.1 ∈ complHalf ∩ complZero := ⟨x.2.1.1, x.2.2.1⟩

lemma fst_mem_arcZeroHalf_or_upperArc (x : ↥(complHalfProd ∩ complZeroProd)) : x.1.1 ∈ arcZeroHalf ∨ x.1.1 ∈ upperArc := by
  have h := fst_mem_complHalf_inter_complZero x
  rwa [complHalf_inter_complZero] at h

lemma not_mem_interOverLowerArc_iff (x : ↥(complHalfProd ∩ complZeroProd)) : x ∉ interOverLowerArc ↔ x.1.1 ∈ upperArc :=
  ⟨fun h => (fst_mem_arcZeroHalf_or_upperArc x).resolve_left h,
    fun hQ hP => Set.disjoint_left.mp disjoint_arcZeroHalf_upperArc hP hQ⟩

lemma inter_subset_complHalfProd : complHalfProd ∩ complZeroProd ⊆ complHalfProd := inter_subset_left
lemma inter_subset_complZeroProd : complHalfProd ∩ complZeroProd ⊆ complZeroProd := inter_subset_right

def interOverLowerArcHomeomorph : ↥interOverLowerArc ≃ₜ ↥lowerArcProd where
  toFun x := ⟨x.1.1, ⟨x.2, mem_univ _⟩⟩
  invFun y := ⟨⟨y.1, ⟨lowerArcProd_subset_complHalfProd y.2, lowerArcProd_subset_complZeroProd y.2⟩⟩, y.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def interOverUpperArcHomeomorph : ↥(interOverLowerArcᶜ) ≃ₜ ↥upperArcProd where
  toFun x := ⟨x.1.1, ⟨(not_mem_interOverLowerArc_iff x.1).mp x.2, mem_univ _⟩⟩
  invFun y := ⟨⟨y.1, ⟨upperArcProd_subset_complHalfProd y.2, upperArcProd_subset_complZeroProd y.2⟩⟩, (not_mem_interOverLowerArc_iff _).mpr y.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def interOverLowerArcSnd : C(↥interOverLowerArc, AddCircle (1 : ℝ)) :=
  ⟨fun x => x.1.1.2, continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)⟩

def interOverUpperArcSnd : C(↥(interOverLowerArcᶜ), AddCircle (1 : ℝ)) :=
  ⟨fun x => x.1.1.2, continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)⟩

def interOverLowerArcHomotopyEquiv : ↥interOverLowerArc ≃ₕ AddCircle (1 : ℝ) := interOverLowerArcHomeomorph.toHomotopyEquiv.trans lowerArcProdHomotopyEquiv

def interOverUpperArcHomotopyEquiv : ↥(interOverLowerArcᶜ) ≃ₕ AddCircle (1 : ℝ) := interOverUpperArcHomeomorph.toHomotopyEquiv.trans upperArcProdHomotopyEquiv

@[simp] lemma interOverLowerArcHomotopyEquiv_toFun : interOverLowerArcHomotopyEquiv.toFun = interOverLowerArcSnd := rfl
@[simp] lemma interOverUpperArcHomotopyEquiv_toFun : interOverUpperArcHomotopyEquiv.toFun = interOverUpperArcSnd := rfl

lemma interOverLowerArc_comp_complHalfProd_snd : subspaceInclusion (TopCat.of ↥(complHalfProd ∩ complZeroProd)) interOverLowerArc ≫ subspaceInclusionOfSubset (X := TopCat.of AddCircleSquare) inter_subset_complHalfProd ≫
    TopCat.ofHom (prodUnivSnd complHalf) = TopCat.ofHom interOverLowerArcSnd := rfl
lemma interOverLowerArc_comp_complZeroProd_snd : subspaceInclusion (TopCat.of ↥(complHalfProd ∩ complZeroProd)) interOverLowerArc ≫ subspaceInclusionOfSubset (X := TopCat.of AddCircleSquare) inter_subset_complZeroProd ≫
    TopCat.ofHom (prodUnivSnd complZero) = TopCat.ofHom interOverLowerArcSnd := rfl
lemma compl_interOverLowerArc_comp_complHalfProd_snd : subspaceInclusion (TopCat.of ↥(complHalfProd ∩ complZeroProd)) interOverLowerArcᶜ ≫ subspaceInclusionOfSubset (X := TopCat.of AddCircleSquare) inter_subset_complHalfProd ≫
    TopCat.ofHom (prodUnivSnd complHalf) = TopCat.ofHom interOverUpperArcSnd := rfl
lemma compl_interOverLowerArc_comp_complZeroProd_snd : subspaceInclusion (TopCat.of ↥(complHalfProd ∩ complZeroProd)) interOverLowerArcᶜ ≫ subspaceInclusionOfSubset (X := TopCat.of AddCircleSquare) inter_subset_complZeroProd ≫
    TopCat.ofHom (prodUnivSnd complZero) = TopCat.ofHom interOverUpperArcSnd := rfl

end TorusOpenCover

section

open TorusOpenCover AddCircleArcCover

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

abbrev circleHomology (n : ℕ) : C := singularHomology C R (TopCat.of (AddCircle (1 : ℝ))) n

def interOverLowerArcHomologyIso (n : ℕ) : singularHomology C R (TopCat.of ↥interOverLowerArc) n ≅ circleHomology C R n :=
  singularHomologyIsoOfHomotopyEquiv C R interOverLowerArcHomotopyEquiv n

def interOverUpperArcHomologyIso (n : ℕ) : singularHomology C R (TopCat.of ↥(interOverLowerArcᶜ)) n ≅ circleHomology C R n :=
  singularHomologyIsoOfHomotopyEquiv C R interOverUpperArcHomotopyEquiv n

@[simp] lemma interOverLowerArcHomologyIso_hom (n : ℕ) :
    (interOverLowerArcHomologyIso C R n).hom = singularHomologyMap C R (TopCat.ofHom interOverLowerArcSnd) n := rfl
@[simp] lemma interOverUpperArcHomologyIso_hom (n : ℕ) :
    (interOverUpperArcHomologyIso C R n).hom = singularHomologyMap C R (TopCat.ofHom interOverUpperArcSnd) n := rfl

lemma torus_biprodHomologyToHomology_two_eq_zero (h2 : IsZero (circleHomology C R 2)) : biprodHomologyToHomology C R (TopCat.of AddCircleSquare) complHalfProd complZeroProd 2 = 0 := by
  apply biprod.hom_ext'
  · rw [comp_zero]; exact (h2.of_iso (singularHomologyComplHalfProdIso C R 2)).eq_of_src _ _
  · rw [comp_zero]; exact (h2.of_iso (singularHomologyComplZeroProdIso C R 2)).eq_of_src _ _

variable [QuasiIso (smallChainsInclusion C R (TopCat.of AddCircleSquare) (pairCover complHalfProd complZeroProd))]

lemma mono_torus_coverConnectingHom (h2 : IsZero (circleHomology C R 2)) : Mono (coverConnectingHom C R (TopCat.of AddCircleSquare) complHalfProd complZeroProd 2 1 rfl) :=
  (homology_exact_at_space C R (TopCat.of AddCircleSquare) complHalfProd complZeroProd 2 1 rfl).mono_g (torus_biprodHomologyToHomology_two_eq_zero C R h2)

def torusHomologyTwoIsoKernel (h2 : IsZero (circleHomology C R 2)) :
    singularHomology C R (TopCat.of AddCircleSquare) 2 ≅ kernel (interHomologyToBiprod C R (X := TopCat.of AddCircleSquare) complHalfProd complZeroProd 1) :=
  haveI := mono_torus_coverConnectingHom C R h2
  IsLimit.conePointUniqueUpToIso (homology_exact_at_inter C R (TopCat.of AddCircleSquare) complHalfProd complZeroProd 2 1 rfl).fIsKernel
    (limit.isLimit _)

@[reassoc (attr := simp)]
lemma torusHomologyTwoIsoKernel_hom_kernel_inclusion (h2 : IsZero (circleHomology C R 2)) :
    (torusHomologyTwoIsoKernel C R h2).hom ≫ kernel.ι _ = coverConnectingHom C R (TopCat.of AddCircleSquare) complHalfProd complZeroProd 2 1 rfl :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
