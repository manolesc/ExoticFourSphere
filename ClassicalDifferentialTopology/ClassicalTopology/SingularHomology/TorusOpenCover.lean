import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.ZMultiples

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits ContinuousMap Set

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

section

def circleHomeomorphSphereComplex : Circle ≃ₜ Metric.sphere (0 : ℂ) 1 :=
  (Homeomorph.refl ℂ).subtype fun _ => Iff.rfl

def sphereComplexHomeomorphUnitSphereOne :
    Metric.sphere (0 : ℂ) 1 ≃ₜ unitSphere 1 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
    change ‖z‖ = 1 ↔ ‖Complex.orthonormalBasisOneI.repr z‖ = 1
    rw [LinearIsometryEquiv.norm_map]

def addCircleHomeomorphUnitSphereOne : AddCircle (1 : ℝ) ≃ₜ unitSphere 1 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans
    (circleHomeomorphSphereComplex.trans sphereComplexHomeomorphUnitSphereOne)

end

namespace AddCircleArcCover

abbrev projection : ℝ → AddCircle (1 : ℝ) := (↑)

lemma continuous_projection : Continuous projection := continuous_quotient_mk'

lemma projection_eq_projection_iff_of_mem_Ico {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    projection x = projection y ↔ x = y :=
  AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by simpa using hx) (by simpa using hy)

lemma exists_projection_eq (y : AddCircle (1 : ℝ)) : ∃ x ∈ Ico (0 : ℝ) 1, projection x = y := by
  obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) y
  exact ⟨x, hx, rfl⟩

def arc (a b : ℝ) : Set (AddCircle (1 : ℝ)) := projection '' Ioo a b

lemma projection_mem_arc {a b x : ℝ} (hx : x ∈ Ioo a b) : projection x ∈ arc a b := mem_image_of_mem _ hx

section

variable {a b : ℝ} (h0 : 0 ≤ a) (h1 : b ≤ 1)

include h0 h1 in
lemma mem_Ico_of_mem_Ioo (x : ℝ) (hx : x ∈ Ioo a b) : x ∈ Ico (0 : ℝ) 1 :=
  ⟨h0.trans hx.1.le, hx.2.trans_le h1⟩

include h0 h1 in
lemma equivIco_projection {x : ℝ} (hx : x ∈ Ioo a b) :
    ((AddCircle.equivIco (1 : ℝ) 0 (projection x) : Ico (0 : ℝ) (0 + 1)) : ℝ) = x := by
  rw [AddCircle.equivIco_coe_eq (by simpa using mem_Ico_of_mem_Ioo h0 h1 x hx)]

include h0 in
lemma projection_ne_projection_zero {x : ℝ} (hx : x ∈ Ioo a b) (h1 : b ≤ 1) : projection x ≠ projection 0 := by
  rw [Ne, projection_eq_projection_iff_of_mem_Ico (mem_Ico_of_mem_Ioo h0 h1 x hx) (by simp)]
  exact (h0.trans_lt hx.1).ne'

def iooHomeomorphArc : Ioo a b ≃ₜ arc a b where
  toFun x := ⟨projection x, projection_mem_arc x.2⟩
  invFun y := ⟨AddCircle.equivIco (1 : ℝ) 0 y.1, by
    obtain ⟨x, hx, hxy⟩ := y.2
    rw [← hxy, equivIco_projection h0 h1 hx]
    exact hx⟩
  left_inv x := Subtype.ext (equivIco_projection h0 h1 x.2)
  right_inv y := by
    obtain ⟨x, hx, hxy⟩ := y.2
    apply Subtype.ext
    simp only [← hxy, equivIco_projection h0 h1 hx]
  continuous_toFun := (continuous_projection.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun y => ?_) _
    obtain ⟨x, hx, hxy⟩ := y.2
    have hy : (y : AddCircle (1 : ℝ)) ≠ (↑(0 : ℝ)) := by rw [← hxy]; exact projection_ne_projection_zero h0 hx h1
    exact (continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 0 hy)).comp
      continuous_subtype_val.continuousAt

@[simp] lemma iooHomeomorphArc_apply_coe (x : Ioo a b) :
    (iooHomeomorphArc h0 h1 x : AddCircle (1 : ℝ)) = projection x := rfl

include h0 h1 in
lemma contractibleSpace_arc (hab : a < b) : ContractibleSpace (arc a b) :=
  haveI : ContractibleSpace (Ioo a b) := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.mpr hab)
  (iooHomeomorphArc h0 h1).symm.contractibleSpace

end

def complSingletonHomeomorphIoo (c : ℝ) : ↥({projection c}ᶜ : Set (AddCircle (1 : ℝ))) ≃ₜ Ioo c (c + 1) :=
  (Homeomorph.setCongr (by simp)).trans
    ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) c).symm.toHomeomorphSourceTarget.trans
      (Homeomorph.setCongr (by simp)))

instance instContractibleSpaceComplSingleton (c : ℝ) :
    ContractibleSpace ↥({projection c}ᶜ : Set (AddCircle (1 : ℝ))) :=
  haveI : ContractibleSpace (Ioo c (c + 1)) :=
    (convex_Ioo c (c + 1)).contractibleSpace (nonempty_Ioo.mpr (lt_add_one c))
  (complSingletonHomeomorphIoo c).contractibleSpace

def complHalf : Set (AddCircle (1 : ℝ)) := {projection (1 / 2)}ᶜ
def complZero : Set (AddCircle (1 : ℝ)) := {projection 0}ᶜ
def arcZeroHalf : Set (AddCircle (1 : ℝ)) := arc 0 (1 / 2)
def upperArc : Set (AddCircle (1 : ℝ)) := arc (1 / 2) 1

instance instContractibleSpaceComplHalf : ContractibleSpace complHalf :=
  instContractibleSpaceComplSingleton _
instance instContractibleSpaceComplZero : ContractibleSpace complZero :=
  instContractibleSpaceComplSingleton _
instance instContractibleSpaceLowerArc : ContractibleSpace arcZeroHalf :=
  contractibleSpace_arc le_rfl (by norm_num) (by norm_num)
instance instContractibleSpaceUpperArc : ContractibleSpace upperArc :=
  contractibleSpace_arc (by norm_num) le_rfl (by norm_num)

lemma arcZeroHalf_subset_complHalf_inter_complZero : arcZeroHalf ⊆ complHalf ∩ complZero := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, projection_ne_projection_zero le_rfl hx (by norm_num)⟩
  change projection x ≠ projection (1 / 2)
  rw [Ne, projection_eq_projection_iff_of_mem_Ico (mem_Ico_of_mem_Ioo le_rfl (by norm_num) x hx) (by norm_num)]
  exact hx.2.ne

lemma upperArc_subset_complHalf_inter_complZero : upperArc ⊆ complHalf ∩ complZero := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, projection_ne_projection_zero (by norm_num) hx le_rfl⟩
  change projection x ≠ projection (1 / 2)
  rw [Ne, projection_eq_projection_iff_of_mem_Ico (mem_Ico_of_mem_Ioo (by norm_num) le_rfl x hx) (by norm_num)]
  exact hx.1.ne'

lemma arcZeroHalf_subset_complHalf : arcZeroHalf ⊆ complHalf := fun _ h => (arcZeroHalf_subset_complHalf_inter_complZero h).1
lemma arcZeroHalf_subset_complZero : arcZeroHalf ⊆ complZero := fun _ h => (arcZeroHalf_subset_complHalf_inter_complZero h).2
lemma upperArc_subset_complHalf : upperArc ⊆ complHalf := fun _ h => (upperArc_subset_complHalf_inter_complZero h).1
lemma upperArc_subset_complZero : upperArc ⊆ complZero := fun _ h => (upperArc_subset_complHalf_inter_complZero h).2

lemma complHalf_inter_complZero : complHalf ∩ complZero = arcZeroHalf ∪ upperArc := by
  refine Subset.antisymm ?_ (union_subset arcZeroHalf_subset_complHalf_inter_complZero upperArc_subset_complHalf_inter_complZero)
  rintro y ⟨hA, hB⟩
  obtain ⟨x, hx, rfl⟩ := exists_projection_eq y
  have hx0 : x ≠ 0 := by
    rintro rfl; exact hB rfl
  have hxh : x ≠ 1 / 2 := by
    rintro rfl; exact hA rfl
  rcases lt_or_gt_of_ne hxh with h | h
  · exact Or.inl (projection_mem_arc ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), h⟩)
  · exact Or.inr (projection_mem_arc ⟨h, hx.2⟩)

lemma disjoint_arcZeroHalf_upperArc : Disjoint arcZeroHalf upperArc := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
  rw [projection_eq_projection_iff_of_mem_Ico (mem_Ico_of_mem_Ioo (by norm_num) le_rfl x' hx')
    (mem_Ico_of_mem_Ioo le_rfl (by norm_num) x hx)] at h
  subst h
  exact lt_asymm hx.2 hx'.1

end AddCircleArcCover

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def prodUnivSnd (K : Set X) : C(↥(K ×ˢ (univ : Set Y)), Y) :=
  ⟨fun x => x.1.2, continuous_snd.comp continuous_subtype_val⟩

@[simp] lemma prodUnivSnd_apply (K : Set X) (x : ↥(K ×ˢ (univ : Set Y))) : prodUnivSnd K x = x.1.2 := rfl

def subsetInclusion {Z : Type*} [TopologicalSpace Z] {s t : Set Z} (h : s ⊆ t) : C(s, t) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

@[simp] lemma subsetInclusion_apply_coe {Z : Type*} [TopologicalSpace Z] {s t : Set Z} (h : s ⊆ t) (x : s) :
    (subsetInclusion h x : Z) = x := rfl

lemma prodUnivSnd_comp_subsetInclusion {K K' : Set X} (h : K ×ˢ (univ : Set Y) ⊆ K' ×ˢ (univ : Set Y)) :
    (prodUnivSnd K').comp (subsetInclusion h) = prodUnivSnd (Y := Y) K := rfl

variable (K : Set X) [ContractibleSpace K]

def contractionCenter : K := Classical.choose (id_nullhomotopic K)

def contraction : (ContinuousMap.id K).Homotopy (ContinuousMap.const K (contractionCenter K)) :=
  (Classical.choose_spec (id_nullhomotopic K)).some

def prodUnivSection : C(Y, ↥(K ×ˢ (univ : Set Y))) :=
  ⟨fun y => ⟨((contractionCenter K : X), y), ⟨(contractionCenter K).2, mem_univ _⟩⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩

def prodUnivHomotopy :
    (ContinuousMap.id ↥(K ×ˢ (univ : Set Y))).Homotopy ((prodUnivSection K).comp (prodUnivSnd K)) where
  toFun p := ⟨((contraction K (p.1, ⟨p.2.1.1, p.2.2.1⟩) : X), p.2.1.2),
    ⟨(contraction K (p.1, ⟨p.2.1.1, p.2.2.1⟩)).2, mem_univ _⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_subtype_val.comp ((contraction K).continuous.comp
        (continuous_fst.prodMk (((continuous_fst.comp continuous_subtype_val).comp
          continuous_snd).subtype_mk _)))
    · exact (continuous_snd.comp continuous_subtype_val).comp continuous_snd
  map_zero_left x := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((contraction K).apply_zero _)
    · rfl
  map_one_left x := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((contraction K).apply_one _)
    · rfl

def prodUnivHomotopyEquiv : ↥(K ×ˢ (univ : Set Y)) ≃ₕ Y where
  toFun := prodUnivSnd K
  invFun := prodUnivSection K
  left_inv := ⟨(prodUnivHomotopy K).symm⟩
  right_inv := ContinuousMap.Homotopic.refl _

@[simp] lemma prodUnivHomotopyEquiv_toFun : (prodUnivHomotopyEquiv (Y := Y) K).toFun = prodUnivSnd K :=
  rfl

end

namespace TorusOpenCover

open AddCircleArcCover

abbrev AddCircleSquare : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

abbrev complHalfProd : Set AddCircleSquare := complHalf ×ˢ univ
abbrev complZeroProd : Set AddCircleSquare := complZero ×ˢ univ
abbrev interProd : Set AddCircleSquare := (complHalf ∩ complZero) ×ˢ univ
abbrev lowerArcProd : Set AddCircleSquare := arcZeroHalf ×ˢ univ
abbrev upperArcProd : Set AddCircleSquare := upperArc ×ˢ univ

lemma lowerArcProd_subset_complHalfProd : lowerArcProd ⊆ complHalfProd := prod_mono arcZeroHalf_subset_complHalf Subset.rfl
lemma lowerArcProd_subset_complZeroProd : lowerArcProd ⊆ complZeroProd := prod_mono arcZeroHalf_subset_complZero Subset.rfl
lemma upperArcProd_subset_complHalfProd : upperArcProd ⊆ complHalfProd := prod_mono upperArc_subset_complHalf Subset.rfl
lemma upperArcProd_subset_complZeroProd : upperArcProd ⊆ complZeroProd := prod_mono upperArc_subset_complZero Subset.rfl
lemma lowerArcProd_subset_interProd : lowerArcProd ⊆ interProd := prod_mono arcZeroHalf_subset_complHalf_inter_complZero Subset.rfl
lemma upperArcProd_subset_interProd : upperArcProd ⊆ interProd := prod_mono upperArc_subset_complHalf_inter_complZero Subset.rfl
lemma interProd_subset_complHalfProd : interProd ⊆ complHalfProd := prod_mono inter_subset_left Subset.rfl
lemma interProd_subset_complZeroProd : interProd ⊆ complZeroProd := prod_mono inter_subset_right Subset.rfl

def complHalfProdHomotopyEquiv : ↥complHalfProd ≃ₕ AddCircle (1 : ℝ) := prodUnivHomotopyEquiv complHalf
def complZeroProdHomotopyEquiv : ↥complZeroProd ≃ₕ AddCircle (1 : ℝ) := prodUnivHomotopyEquiv complZero
def lowerArcProdHomotopyEquiv : ↥lowerArcProd ≃ₕ AddCircle (1 : ℝ) := prodUnivHomotopyEquiv arcZeroHalf
def upperArcProdHomotopyEquiv : ↥upperArcProd ≃ₕ AddCircle (1 : ℝ) := prodUnivHomotopyEquiv upperArc

@[simp] lemma complHalfProdHomotopyEquiv_toFun : complHalfProdHomotopyEquiv.toFun = prodUnivSnd complHalf := rfl
@[simp] lemma complZeroProdHomotopyEquiv_toFun : complZeroProdHomotopyEquiv.toFun = prodUnivSnd complZero := rfl
@[simp] lemma lowerArcProdHomotopyEquiv_toFun : lowerArcProdHomotopyEquiv.toFun = prodUnivSnd arcZeroHalf := rfl
@[simp] lemma upperArcProdHomotopyEquiv_toFun : upperArcProdHomotopyEquiv.toFun = prodUnivSnd upperArc := rfl

lemma complHalfProdHomotopyEquiv_comp_inclusion_lowerArcProd : complHalfProdHomotopyEquiv.toFun.comp (subsetInclusion lowerArcProd_subset_complHalfProd) = lowerArcProdHomotopyEquiv.toFun := rfl
lemma complZeroProdHomotopyEquiv_comp_inclusion_lowerArcProd : complZeroProdHomotopyEquiv.toFun.comp (subsetInclusion lowerArcProd_subset_complZeroProd) = lowerArcProdHomotopyEquiv.toFun := rfl
lemma complHalfProdHomotopyEquiv_comp_inclusion_upperArcProd : complHalfProdHomotopyEquiv.toFun.comp (subsetInclusion upperArcProd_subset_complHalfProd) = upperArcProdHomotopyEquiv.toFun := rfl
lemma complZeroProdHomotopyEquiv_comp_inclusion_upperArcProd : complZeroProdHomotopyEquiv.toFun.comp (subsetInclusion upperArcProd_subset_complZeroProd) = upperArcProdHomotopyEquiv.toFun := rfl
lemma complHalfProdHomotopyEquiv_comp_inclusion_interProd : complHalfProdHomotopyEquiv.toFun.comp (subsetInclusion interProd_subset_complHalfProd) = prodUnivSnd (complHalf ∩ complZero) := rfl
lemma complZeroProdHomotopyEquiv_comp_inclusion_interProd : complZeroProdHomotopyEquiv.toFun.comp (subsetInclusion interProd_subset_complZeroProd) = prodUnivSnd (complHalf ∩ complZero) := rfl
lemma prodUnivSnd_comp_inclusion_lowerArcProd : (prodUnivSnd (complHalf ∩ complZero)).comp (subsetInclusion lowerArcProd_subset_interProd) = lowerArcProdHomotopyEquiv.toFun := rfl
lemma prodUnivSnd_comp_inclusion_upperArcProd : (prodUnivSnd (complHalf ∩ complZero)).comp (subsetInclusion upperArcProd_subset_interProd) = upperArcProdHomotopyEquiv.toFun := rfl

def interProdOverLowerArc : Set ↥interProd := {x | x.1.1 ∈ arcZeroHalf}
def interProdOverUpperArc : Set ↥interProd := {x | x.1.1 ∈ upperArc}

@[simp] lemma mem_interProdOverLowerArc {x : ↥interProd} : x ∈ interProdOverLowerArc ↔ x.1.1 ∈ arcZeroHalf := Iff.rfl
@[simp] lemma mem_interProdOverUpperArc {x : ↥interProd} : x ∈ interProdOverUpperArc ↔ x.1.1 ∈ upperArc := Iff.rfl

def interProdOverLowerArcHomeomorph : ↥interProdOverLowerArc ≃ₜ ↥lowerArcProd where
  toFun x := ⟨x.1.1, ⟨x.2, mem_univ _⟩⟩
  invFun y := ⟨⟨y.1, lowerArcProd_subset_interProd y.2⟩, y.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def interProdOverUpperArcHomeomorph : ↥interProdOverUpperArc ≃ₜ ↥upperArcProd where
  toFun x := ⟨x.1.1, ⟨x.2, mem_univ _⟩⟩
  invFun y := ⟨⟨y.1, upperArcProd_subset_interProd y.2⟩, y.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

lemma inclusion_comp_interProdOverLowerArcHomeomorph : (subsetInclusion lowerArcProd_subset_interProd).comp (interProdOverLowerArcHomeomorph : C(↥interProdOverLowerArc, ↥lowerArcProd)) =
    ⟨Subtype.val, continuous_subtype_val⟩ := rfl
lemma inclusion_comp_interProdOverUpperArcHomeomorph : (subsetInclusion upperArcProd_subset_interProd).comp (interProdOverUpperArcHomeomorph : C(↥interProdOverUpperArc, ↥upperArcProd)) =
    ⟨Subtype.val, continuous_subtype_val⟩ := rfl

end TorusOpenCover

section

open AddCircleArcCover TorusOpenCover

variable (C₀ : Type u) [Category.{v} C₀] [Preadditive C₀] [HasCoproducts.{0} C₀]
  [CategoryWithHomology C₀] (R₀ : C₀)

def singularHomologyComplHalfProdIso (k : ℕ) : singularHomology C₀ R₀ (TopCat.of ↥complHalfProd) k ≅ singularHomology C₀ R₀ (TopCat.of (AddCircle (1 : ℝ))) k :=
  singularHomologyIsoOfHomotopyEquiv C₀ R₀ complHalfProdHomotopyEquiv k
def singularHomologyComplZeroProdIso (k : ℕ) : singularHomology C₀ R₀ (TopCat.of ↥complZeroProd) k ≅ singularHomology C₀ R₀ (TopCat.of (AddCircle (1 : ℝ))) k :=
  singularHomologyIsoOfHomotopyEquiv C₀ R₀ complZeroProdHomotopyEquiv k
def singularHomologyLowerArcProdIso (k : ℕ) : singularHomology C₀ R₀ (TopCat.of ↥lowerArcProd) k ≅ singularHomology C₀ R₀ (TopCat.of (AddCircle (1 : ℝ))) k :=
  singularHomologyIsoOfHomotopyEquiv C₀ R₀ lowerArcProdHomotopyEquiv k
def singularHomologyUpperArcProdIso (k : ℕ) : singularHomology C₀ R₀ (TopCat.of ↥upperArcProd) k ≅ singularHomology C₀ R₀ (TopCat.of (AddCircle (1 : ℝ))) k :=
  singularHomologyIsoOfHomotopyEquiv C₀ R₀ upperArcProdHomotopyEquiv k

@[simp] lemma singularHomologyComplHalfProdIso_hom (k : ℕ) :
    (singularHomologyComplHalfProdIso C₀ R₀ k).hom = singularHomologyMap C₀ R₀ (TopCat.ofHom (prodUnivSnd complHalf)) k := rfl
@[simp] lemma singularHomologyComplZeroProdIso_hom (k : ℕ) :
    (singularHomologyComplZeroProdIso C₀ R₀ k).hom = singularHomologyMap C₀ R₀ (TopCat.ofHom (prodUnivSnd complZero)) k := rfl
@[simp] lemma singularHomologyLowerArcProdIso_hom (k : ℕ) :
    (singularHomologyLowerArcProdIso C₀ R₀ k).hom = singularHomologyMap C₀ R₀ (TopCat.ofHom (prodUnivSnd arcZeroHalf)) k := rfl
@[simp] lemma singularHomologyUpperArcProdIso_hom (k : ℕ) :
    (singularHomologyUpperArcProdIso C₀ R₀ k).hom = singularHomologyMap C₀ R₀ (TopCat.ofHom (prodUnivSnd upperArc)) k := rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
