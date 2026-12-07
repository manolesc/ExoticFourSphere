import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.TransverseIntersections.CriticalValues

open scoped Topology Manifold ContDiff
open Set Function Module

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.RegularValueLevelSet

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {c e : ℕ}

abbrev fiberInclusion (c e : ℕ) :
    (EuclideanSpace ℝ (Fin e)) →L[ℝ] (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e)) :=
  ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin c)) (EuclideanSpace ℝ (Fin e))

abbrev fiberProjection (c e : ℕ) :
    (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e)) →L[ℝ] (EuclideanSpace ℝ (Fin e)) :=
  ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin c)) (EuclideanSpace ℝ (Fin e))

lemma fiberProjection_fiberInclusion (v : EuclideanSpace ℝ (Fin e)) : fiberProjection c e (fiberInclusion c e v) = v := rfl

lemma finrank_ker_eq_of_surjective (hd : finrank ℝ E = c + e) {L : E →L[ℝ] EuclideanSpace ℝ (Fin c)}
    (hL : Surjective L) :
    finrank ℝ (LinearMap.ker (L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin c))) = e := by
  have h := (L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin c)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL, finrank_top, finrank_euclideanSpace_fin, hd] at h
  omega

def kernelCoordinates (hd : finrank ℝ E = c + e) (L : E →L[ℝ] EuclideanSpace ℝ (Fin c))
    (hL : Surjective L) : E →L[ℝ] EuclideanSpace ℝ (Fin e) :=
  let K := LinearMap.ker (L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin c))
  let W := Classical.choose K.exists_isCompl
  let hW : IsCompl K W := Classical.choose_spec K.exists_isCompl
  let iso : K ≃L[ℝ] EuclideanSpace ℝ (Fin e) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_ker_eq_of_surjective hd hL, finrank_euclideanSpace_fin])
  (iso : K →L[ℝ] EuclideanSpace ℝ (Fin e)).comp
    (LinearMap.toContinuousLinearMap (Submodule.projectionOnto K W hW))

lemma eq_zero_of_kernelCoordinates_eq_zero (hd : finrank ℝ E = c + e) (L : E →L[ℝ] EuclideanSpace ℝ (Fin c))
    (hL : Surjective L)
    {v : E} (hLv : L v = 0) (hPv : kernelCoordinates hd L hL v = 0) : v = 0 := by
  set K := LinearMap.ker (L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin c))
  set W := Classical.choose K.exists_isCompl
  have hW : IsCompl K W := Classical.choose_spec K.exists_isCompl
  set iso : K ≃L[ℝ] EuclideanSpace ℝ (Fin e) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_ker_eq_of_surjective hd hL, finrank_euclideanSpace_fin])
  have hvK : v ∈ K := hLv
  have h1 : Submodule.projectionOnto K W hW v = ⟨v, hvK⟩ :=
    Submodule.projectionOnto_apply_left hW ⟨v, hvK⟩
  have h2 : iso ⟨v, hvK⟩ = 0 := by
    have : kernelCoordinates hd L hL v = iso (Submodule.projectionOnto K W hW v) := rfl
    rw [this, h1] at hPv
    exact hPv
  have h3 : (⟨v, hvK⟩ : K) = 0 := iso.injective (by rw [h2, map_zero])
  simpa using congrArg Subtype.val h3

def prodEquivOfInjective (hd : finrank ℝ E = c + e)
    (A : E →L[ℝ] (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e))) (hA : Injective A) :
    E ≃L[ℝ] (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e)) :=
  LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective (A : E →ₗ[ℝ] (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e)))
      ⟨hA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hd, finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin])).mp hA⟩)

@[simp] lemma prodEquivOfInjective_coe (hd : finrank ℝ E = c + e)
    (A : E →L[ℝ] (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e)))
    (hA : Injective A) :
    (prodEquivOfInjective hd A hA : E →L[ℝ] (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e)))
      = A := by
  ext1 w; rfl

lemma injective_prod_kernelCoordinates (hd : finrank ℝ E = c + e) (L : E →L[ℝ] EuclideanSpace ℝ (Fin c))
    (hL : Surjective L) :
    Injective (L.prod (kernelCoordinates hd L hL)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
  exact eq_zero_of_kernelCoordinates_eq_zero hd L hL hv.1 hv.2

lemma range_prodEquivOfInjective_symm_comp_fiberInclusion (hd : finrank ℝ E = c + e)
    (L : E →L[ℝ] EuclideanSpace ℝ (Fin c))
    (P : E →L[ℝ] EuclideanSpace ℝ (Fin e)) (hA : Injective (L.prod P)) :
    LinearMap.range (((prodEquivOfInjective hd (L.prod P) hA).symm :
      (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e)) →L[ℝ] E).comp
      (fiberInclusion c e)).toLinearMap = LinearMap.ker (L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin c)) := by
  set Θ := prodEquivOfInjective hd (L.prod P) hA
  have hfst : ∀ w, (Θ w).1 = L w := fun w => rfl
  ext w
  simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearEquiv.coe_coe]
  constructor
  · rintro ⟨v, rfl⟩
    rw [← hfst, ContinuousLinearEquiv.apply_symm_apply]; rfl
  · intro hw
    refine ⟨(Θ w).2, ?_⟩
    have : fiberInclusion c e (Θ w).2 = Θ w := Prod.ext (by simp [hfst, hw]) rfl
    rw [this, ContinuousLinearEquiv.symm_apply_apply]

end

section

class IsSmoothRegularValue {E : outParam Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : outParam Type*}
    [TopologicalSpace H] (I : outParam (ModelWithCorners ℝ E H)) (e : outParam ℕ) {c : ℕ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] (F : X → EuclideanSpace ℝ (Fin c))
    (y : EuclideanSpace ℝ (Fin c)) : Prop where
  finrank_eq : finrank ℝ E = c + e
  contMDiff : ContMDiff I (𝓡 c) ∞ F
  isRegularValue : CriticalValue.IsRegularValue I F y

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {e c : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {F : X → EuclideanSpace ℝ (Fin c)} {y : EuclideanSpace ℝ (Fin c)}

def inExtChart (I : ModelWithCorners ℝ E H) (F : X → EuclideanSpace ℝ (Fin c)) (x : X) :
    E → EuclideanSpace ℝ (Fin c) :=
  F ∘ (extChartAt I x).symm

omit [IsManifold I ∞ X] in
lemma inExtChart_apply (x : X) (u : E) : inExtChart I F x u = F ((extChartAt I x).symm u) := rfl

lemma contDiffOn_inExtChart [hF : IsSmoothRegularValue I e F y] (x : X) :
    ContDiffOn ℝ ∞ (inExtChart I F x) (extChartAt I x).target := by
  have h := (contMDiff_iff.1 hF.contMDiff).2 x (F x)
  simpa only [inExtChart, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_source, preimage_univ, inter_univ, id_comp] using h

omit [IsManifold I ∞ X] in
lemma mfderiv_eq_fderiv_inExtChart [I.Boundaryless] [hF : IsSmoothRegularValue I e F y] (x : X) :
    mfderiv I (𝓡 c) F x = fderiv ℝ (inExtChart I F x) (extChartAt I x x) := by
  rw [((hF.contMDiff x).mdifferentiableAt (by simp)).mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp,
    ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
  rfl

omit [IsManifold I ∞ X] in
lemma surjective_fderiv_inExtChart [I.Boundaryless] [hF : IsSmoothRegularValue I e F y]
    (z : ↥(F ⁻¹' {y})) :
    Surjective (fderiv ℝ (inExtChart I F (z : X)) (extChartAt I (z : X) z)) := by
  rw [← mfderiv_eq_fderiv_inExtChart (y := y)]
  exact hF.isRegularValue z z.2

private lemma one_le_top : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

variable [FiniteDimensional ℝ E] [I.Boundaryless] [hF : IsSmoothRegularValue I e F y]

def kernelCoordinatesAt (z : ↥(F ⁻¹' {y})) : E →L[ℝ] EuclideanSpace ℝ (Fin e) :=
  kernelCoordinates hF.finrank_eq _ (surjective_fderiv_inExtChart z)

def derivEquivAtBase (z : ↥(F ⁻¹' {y})) :
    E ≃L[ℝ] (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e)) :=
  prodEquivOfInjective hF.finrank_eq _
    (injective_prod_kernelCoordinates hF.finrank_eq _ (surjective_fderiv_inExtChart z))

def derivEndomorphism (z : ↥(F ⁻¹' {y})) (u : E) : E →L[ℝ] E :=
  ((derivEquivAtBase z).symm : (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e)) →L[ℝ] E).comp
    ((fderiv ℝ (inExtChart I F (z : X)) u).prod (kernelCoordinatesAt z))

def derivInvertibleSet (z : ↥(F ⁻¹' {y})) : Set E :=
  (extChartAt I (z : X)).target ∩ (derivEndomorphism z) ⁻¹' {A | IsUnit A}

omit [IsManifold I ∞ X] in
lemma derivInvertibleSet_subset_target (z : ↥(F ⁻¹' {y})) : derivInvertibleSet z ⊆ (extChartAt I (z : X)).target :=
  inter_subset_left

lemma isOpen_derivInvertibleSet (z : ↥(F ⁻¹' {y})) : IsOpen (derivInvertibleSet z) := by
  refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_extChartAt_target (z : X)) Units.isOpen
  have hc : ContinuousOn (fun u => fderiv ℝ (inExtChart I F (z : X)) u)
      (extChartAt I (z : X)).target :=
    (contDiffOn_inExtChart (y := y) (z : X)).continuousOn_fderiv_of_isOpen
      (isOpen_extChartAt_target (z : X)) one_le_top
  have h1 : ContinuousOn (fun u => (fderiv ℝ (inExtChart I F (z : X)) u).prod (kernelCoordinatesAt z))
      (extChartAt I (z : X)).target :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn (hc.prodMk continuousOn_const)
  exact (ContinuousLinearMap.compL ℝ E
    ((EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e))) E
    ((derivEquivAtBase z).symm :
      (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e)) →L[ℝ] E)).continuous.comp_continuousOn h1

def straighteningMap (z : ↥(F ⁻¹' {y})) : E → (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e)) :=
  fun u => (inExtChart I F (z : X) u - y, kernelCoordinatesAt z u)

omit [IsManifold I ∞ X] in
@[simp] lemma straighteningMap_fst (z : ↥(F ⁻¹' {y})) (u : E) :
    (straighteningMap z u).1 = inExtChart I F (z : X) u - y := rfl

omit [IsManifold I ∞ X] in
@[simp] lemma fiberProjection_straighteningMap (z : ↥(F ⁻¹' {y})) (u : E) :
    fiberProjection c e (straighteningMap z u) = kernelCoordinatesAt z u := rfl

lemma contDiffOn_straighteningMap (z : ↥(F ⁻¹' {y})) :
    ContDiffOn ℝ ∞ (straighteningMap z) (extChartAt I (z : X)).target :=
  ((contDiffOn_inExtChart (y := y) (z : X)).sub contDiffOn_const).prodMk
    (kernelCoordinatesAt z).contDiff.contDiffOn

def straighteningDerivEquiv (z : ↥(F ⁻¹' {y})) {u : E} (hu : u ∈ derivInvertibleSet z) :
    E ≃L[ℝ] (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e)) :=
  (ContinuousLinearEquiv.unitsEquiv ℝ E hu.2.unit).trans (derivEquivAtBase z)

omit [IsManifold I ∞ X] in
lemma straighteningDerivEquiv_coe (z : ↥(F ⁻¹' {y})) {u : E} (hu : u ∈ derivInvertibleSet z) :
    (straighteningDerivEquiv z hu : E →L[ℝ] (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e))) =
      (fderiv ℝ (inExtChart I F (z : X)) u).prod (kernelCoordinatesAt z) := by
  ext1 w
  simp only [straighteningDerivEquiv, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.unitsEquiv_apply, IsUnit.unit_spec]
  simp only [derivEndomorphism, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

lemma hasFDerivAt_straighteningMap (z : ↥(F ⁻¹' {y})) {u : E} (hu : u ∈ derivInvertibleSet z) :
    HasFDerivAt (straighteningMap z)
      (straighteningDerivEquiv z hu : E →L[ℝ] (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e)))
      u := by
  have hd : DifferentiableAt ℝ (inExtChart I F (z : X)) u :=
    ((contDiffOn_inExtChart (y := y) (z : X)).differentiableOn (by simp) u hu.1).differentiableAt
      ((isOpen_extChartAt_target (z : X)).mem_nhds hu.1)
  rw [straighteningDerivEquiv_coe]
  exact (hd.hasFDerivAt.sub_const y).prodMk (kernelCoordinatesAt z).hasFDerivAt

omit [IsManifold I ∞ X] in
lemma extChartAt_mem_derivInvertibleSet (z : ↥(F ⁻¹' {y})) :
    extChartAt I (z : X) z ∈ derivInvertibleSet z := by
  refine ⟨mem_extChartAt_target (z : X), ?_⟩
  show IsUnit (derivEndomorphism z (extChartAt I (z : X) z))
  have : derivEndomorphism z (extChartAt I (z : X) z) = 1 := by
    ext1 w
    simp only [derivEndomorphism, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      one_apply_eq_self]
    exact (derivEquivAtBase z).symm_apply_apply w
  rw [this]; exact isUnit_one

def straighteningHomeomorph (z : ↥(F ⁻¹' {y})) :
    OpenPartialHomeomorph E ((EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e))) :=
  (ContDiffAt.toOpenPartialHomeomorph (straighteningMap z)
    (((contDiffOn_straighteningMap z).contDiffAt
      ((isOpen_extChartAt_target (z : X)).mem_nhds (mem_extChartAt_target (z : X)))))
    (hasFDerivAt_straighteningMap z (extChartAt_mem_derivInvertibleSet z))
    (by simp)).restrOpen (derivInvertibleSet z) (isOpen_derivInvertibleSet z)

variable {z : ↥(F ⁻¹' {y})}

@[simp] lemma coe_straighteningHomeomorph : ⇑(straighteningHomeomorph z) = straighteningMap z := rfl

lemma straighteningHomeomorph_source_subset : (straighteningHomeomorph z).source ⊆ derivInvertibleSet z := inter_subset_right

lemma mem_straighteningHomeomorph_source : extChartAt I (z : X) z ∈ (straighteningHomeomorph z).source :=
  ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, extChartAt_mem_derivInvertibleSet z⟩

lemma contDiffOn_straighteningHomeomorph_symm : ContDiffOn ℝ ∞ (straighteningHomeomorph z).symm (straighteningHomeomorph z).target := by
  intro w hw
  have hx : (straighteningHomeomorph z).symm w ∈ derivInvertibleSet z :=
    straighteningHomeomorph_source_subset ((straighteningHomeomorph z).map_target hw)
  exact ((straighteningHomeomorph z).contDiffAt_symm hw (hasFDerivAt_straighteningMap z hx)
    ((contDiffOn_straighteningMap z).contDiffAt
      ((isOpen_extChartAt_target (z : X)).mem_nhds hx.1))).contDiffWithinAt

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {e c : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {F : X → EuclideanSpace ℝ (Fin c)} {y : EuclideanSpace ℝ (Fin c)} [hF : IsSmoothRegularValue I e F y]
  {z : ↥(F ⁻¹' {y})}

omit [IsManifold I ∞ X] in
lemma straighteningMap_extChartAt {w : ↥(F ⁻¹' {y})} (hw : (w : X) ∈ (extChartAt I (z : X)).source) :
    straighteningMap z (extChartAt I (z : X) w) = fiberInclusion c e (kernelCoordinatesAt z (extChartAt I (z : X) w)) := by
  have hFw : F w = y := w.2
  refine Prod.ext ?_ rfl
  simp only [straighteningMap, inExtChart_apply, PartialEquiv.left_inv _ hw, hFw, sub_self,
    ContinuousLinearMap.inr_apply]

omit [IsManifold I ∞ X] in
lemma inExtChart_eq_of_straighteningMap_eq_fiberInclusion {u : E} {v : EuclideanSpace ℝ (Fin e)}
    (h : straighteningMap z u = fiberInclusion c e v) : inExtChart I F (z : X) u = y := by
  have h0 := congr_arg Prod.fst h
  simpa [sub_eq_zero] using h0

variable (z) in
def preimageChart : OpenPartialHomeomorph ↥(F ⁻¹' {y}) (EuclideanSpace ℝ (Fin e)) where
  toFun w := kernelCoordinatesAt z (extChartAt I (z : X) w)
  invFun v :=
    haveI := Classical.dec (fiberInclusion c e v ∈ (straighteningHomeomorph z).target)
    if h : fiberInclusion c e v ∈ (straighteningHomeomorph z).target then
      ⟨(extChartAt I (z : X)).symm ((straighteningHomeomorph z).symm (fiberInclusion c e v)),
        inExtChart_eq_of_straighteningMap_eq_fiberInclusion ((straighteningHomeomorph z).right_inv h)⟩
    else z
  source := Subtype.val ⁻¹' ((extChartAt I (z : X)).source ∩
    extChartAt I (z : X) ⁻¹' (straighteningHomeomorph z).source)
  target := fiberInclusion c e ⁻¹' (straighteningHomeomorph z).target
  map_source' w hw := by
    show fiberInclusion c e (kernelCoordinatesAt z (extChartAt I (z : X) w)) ∈ (straighteningHomeomorph z).target
    rw [← straighteningMap_extChartAt hw.1]
    exact (straighteningHomeomorph z).map_source hw.2
  map_target' v hv := by
    simp only [dif_pos (show fiberInclusion c e v ∈ (straighteningHomeomorph z).target from hv)]
    have h1 : (straighteningHomeomorph z).symm (fiberInclusion c e v) ∈ (straighteningHomeomorph z).source :=
      (straighteningHomeomorph z).map_target hv
    have h2 : (straighteningHomeomorph z).symm (fiberInclusion c e v) ∈ (extChartAt I (z : X)).target :=
      derivInvertibleSet_subset_target _ (straighteningHomeomorph_source_subset h1)
    refine ⟨(extChartAt I (z : X)).map_target h2, ?_⟩
    rw [mem_preimage, PartialEquiv.right_inv _ h2]
    exact h1
  left_inv' w hw := by
    have hmem : fiberInclusion c e (kernelCoordinatesAt z (extChartAt I (z : X) w)) ∈ (straighteningHomeomorph z).target := by
      rw [← straighteningMap_extChartAt hw.1]; exact (straighteningHomeomorph z).map_source hw.2
    simp only [dif_pos hmem]
    apply Subtype.ext
    show (extChartAt I (z : X)).symm
      ((straighteningHomeomorph z).symm (fiberInclusion c e (kernelCoordinatesAt z (extChartAt I (z : X) w)))) = w
    rw [← straighteningMap_extChartAt hw.1, ← coe_straighteningHomeomorph (z := z), (straighteningHomeomorph z).left_inv hw.2,
      PartialEquiv.left_inv _ hw.1]
  right_inv' v hv := by
    simp only [dif_pos (show fiberInclusion c e v ∈ (straighteningHomeomorph z).target from hv)]
    have h1 : (straighteningHomeomorph z).symm (fiberInclusion c e v) ∈ (straighteningHomeomorph z).source :=
      (straighteningHomeomorph z).map_target hv
    have h2 : (straighteningHomeomorph z).symm (fiberInclusion c e v) ∈ (extChartAt I (z : X)).target :=
      derivInvertibleSet_subset_target _ (straighteningHomeomorph_source_subset h1)
    rw [PartialEquiv.right_inv _ h2, ← fiberProjection_straighteningMap z, ← coe_straighteningHomeomorph (z := z),
      (straighteningHomeomorph z).right_inv hv, fiberProjection_fiberInclusion]
  open_source := (isOpen_extChartAt_preimage' (z : X) (straighteningHomeomorph z).open_source).preimage
    continuous_subtype_val
  open_target := (straighteningHomeomorph z).open_target.preimage (fiberInclusion c e).continuous
  continuousOn_toFun := (kernelCoordinatesAt z).continuous.comp_continuousOn <|
    (continuousOn_extChartAt (z : X)).comp continuous_subtype_val.continuousOn fun _ hw => hw.1
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have : ContinuousOn
        (fun v => (extChartAt I (z : X)).symm ((straighteningHomeomorph z).symm (fiberInclusion c e v)))
        (fiberInclusion c e ⁻¹' (straighteningHomeomorph z).target) :=
      (continuousOn_extChartAt_symm (z : X)).comp
        ((straighteningHomeomorph z).continuousOn_symm.comp (fiberInclusion c e).continuous.continuousOn
          fun _ hv => hv)
        fun _ hv => derivInvertibleSet_subset_target _ (straighteningHomeomorph_source_subset ((straighteningHomeomorph z).map_target hv))
    refine this.congr fun v hv => ?_
    simp only [comp_apply, dif_pos (show fiberInclusion c e v ∈ (straighteningHomeomorph z).target from hv)]

@[simp] lemma preimageChart_apply (w : ↥(F ⁻¹' {y})) :
    preimageChart z w = kernelCoordinatesAt z (extChartAt I (z : X) w) := rfl

lemma preimageChart_source : (preimageChart z).source = Subtype.val ⁻¹'
    ((extChartAt I (z : X)).source ∩ extChartAt I (z : X) ⁻¹' (straighteningHomeomorph z).source) :=
  rfl

lemma preimageChart_target :
    (preimageChart z).target = fiberInclusion c e ⁻¹' (straighteningHomeomorph z).target := rfl

lemma mem_preimageChart_source : z ∈ (preimageChart z).source :=
  ⟨mem_extChartAt_source (z : X), mem_straighteningHomeomorph_source⟩

lemma preimageChart_symm_apply {v : EuclideanSpace ℝ (Fin e)} (hv : v ∈ (preimageChart z).target) :
    ((preimageChart z).symm v : X) =
      (extChartAt I (z : X)).symm ((straighteningHomeomorph z).symm (fiberInclusion c e v)) := by
  have h : (preimageChart z).symm v =
      ⟨(extChartAt I (z : X)).symm ((straighteningHomeomorph z).symm (fiberInclusion c e v)),
        inExtChart_eq_of_straighteningMap_eq_fiberInclusion ((straighteningHomeomorph z).right_inv hv)⟩ :=
    dif_pos hv
  rw [h]

lemma straighteningHomeomorph_symm_fiberInclusion_mem {v : EuclideanSpace ℝ (Fin e)} (hv : v ∈ (preimageChart z).target) :
    (straighteningHomeomorph z).symm (fiberInclusion c e v) ∈ derivInvertibleSet z :=
  straighteningHomeomorph_source_subset ((straighteningHomeomorph z).map_target hv)

instance instChartedSpacePreimage : ChartedSpace (EuclideanSpace ℝ (Fin e)) ↥(F ⁻¹' {y}) where
  atlas := {φ | ∃ z : ↥(F ⁻¹' {y}), φ = preimageChart z}
  chartAt z := preimageChart z
  mem_chart_source _ := mem_preimageChart_source
  chart_mem_atlas z := ⟨z, rfl⟩

lemma chartAt_eq_preimageChart (z : ↥(F ⁻¹' {y})) : chartAt (EuclideanSpace ℝ (Fin e)) z = preimageChart z := rfl

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {e c : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {F : X → EuclideanSpace ℝ (Fin c)} {y : EuclideanSpace ℝ (Fin c)} [hF : IsSmoothRegularValue I e F y]

lemma extChartAt_eq_preimageChart (x : ↥(F ⁻¹' {y})) :
    extChartAt (𝓡 e) x = (preimageChart x).toPartialEquiv := by
  rw [extChartAt, chartAt_eq_preimageChart, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl]

lemma preimageChart_symm_trans_apply {z z' : ↥(F ⁻¹' {y})} {v : EuclideanSpace ℝ (Fin e)}
    (hv : v ∈ (preimageChart z).target) :
    ((preimageChart z).symm ≫ₕ preimageChart z') v =
      kernelCoordinatesAt z' ((extChartAt I (z' : X) ∘ (extChartAt I (z : X)).symm)
        ((straighteningHomeomorph z).symm (fiberInclusion c e v))) := by
  simp only [OpenPartialHomeomorph.coe_trans, comp_apply, preimageChart_apply,
    preimageChart_symm_apply hv]

instance instIsManifoldPreimage : IsManifold (𝓡 e) ∞ ↥(F ⁻¹' {y}) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨z, rfl⟩ ⟨z', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, id_comp, range_id,
    inter_univ, preimage_id_eq, id_eq]
  have hmaps : MapsTo (fun v => (straighteningHomeomorph z).symm (fiberInclusion c e v))
      ((preimageChart z).symm ≫ₕ preimageChart z').source
      (((extChartAt I (z : X)).symm ≫ extChartAt I (z' : X)).source) := by
    rintro v ⟨hv1, hv2⟩
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff, mem_preimage]
    refine ⟨derivInvertibleSet_subset_target _ (straighteningHomeomorph_symm_fiberInclusion_mem hv1), ?_⟩
    rw [← preimageChart_symm_apply hv1]
    exact hv2.1
  refine ((kernelCoordinatesAt z').contDiff.comp_contDiffOn
    ((contDiffOn_ext_coord_change (I := I) (n := ∞) (z' : X) (z : X)).comp
      (contDiffOn_straighteningHomeomorph_symm.comp (fiberInclusion c e).contDiff.contDiffOn fun v hv => hv.1)
        hmaps)).congr ?_
  rintro v ⟨hv1, -⟩
  exact preimageChart_symm_trans_apply hv1

lemma extChartAt_val_preimageChart_symm {z : ↥(F ⁻¹' {y})} (x : X) {v : EuclideanSpace ℝ (Fin e)}
    (hv : v ∈ (preimageChart z).target) :
    extChartAt I x ((preimageChart z).symm v : X) =
      (extChartAt I x ∘ (extChartAt I (z : X)).symm) ((straighteningHomeomorph z).symm (fiberInclusion c e v)) := by
  rw [comp_apply, preimageChart_symm_apply hv]

theorem contMDiff_val_preimage :
    ContMDiff (𝓡 e) I ∞ (Subtype.val : ↥(F ⁻¹' {y}) → X) := by
  rw [contMDiff_iff]
  refine ⟨continuous_subtype_val, fun x x' => ?_⟩
  rw [extChartAt_eq_preimageChart]
  simp only [OpenPartialHomeomorph.coe_toPartialEquiv_symm]
  set ψ : OpenPartialHomeomorph ↥(F ⁻¹' {y}) (EuclideanSpace ℝ (Fin e)) := preimageChart x
  have hmaps : MapsTo (fun v => (straighteningHomeomorph x).symm (fiberInclusion c e v))
      (ψ.target ∩ ψ.symm ⁻¹' (Subtype.val ⁻¹' (extChartAt I x').source))
      (((extChartAt I (x : X)).symm ≫ extChartAt I x').source) := by
    rintro v ⟨hv1, hv2⟩
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff, mem_preimage]
    refine ⟨derivInvertibleSet_subset_target _ (straighteningHomeomorph_symm_fiberInclusion_mem hv1), ?_⟩
    rw [← preimageChart_symm_apply hv1]
    exact hv2
  refine (((contDiffOn_ext_coord_change (I := I) (n := ∞) x' (x : X)).comp
      (contDiffOn_straighteningHomeomorph_symm.comp (fiberInclusion c e).contDiff.contDiffOn fun v hv => hv.1) hmaps)).congr ?_
  rintro v ⟨hv1, -⟩
  exact extChartAt_val_preimageChart_symm x' hv1

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {e c : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {F : X → EuclideanSpace ℝ (Fin c)} {y : EuclideanSpace ℝ (Fin c)} [hF : IsSmoothRegularValue I e F y]

theorem hasMFDerivAt_subtype_val (x : ↥(F ⁻¹' {y})) :
    HasMFDerivAt (𝓡 e) I (Subtype.val : ↥(F ⁻¹' {y}) → X) x
      (((derivEquivAtBase x).symm :
        (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e)) →L[ℝ] E).comp (fiberInclusion c e)) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  simp only [modelWithCornersSelf_coe, range_id]
  refine HasFDerivAt.hasFDerivWithinAt ?_
  set ψ : OpenPartialHomeomorph ↥(F ⁻¹' {y}) (EuclideanSpace ℝ (Fin e)) := preimageChart x with hψ
  set θ := straighteningHomeomorph x with hθ
  set χ := extChartAt I (x : X) with hχ
  have hψx : fiberInclusion c e (ψ x) ∈ θ.target := ψ.map_source mem_preimageChart_source
  have hsymm : θ.symm (fiberInclusion c e (ψ x)) = χ x := by
    rw [hψ, preimageChart_apply, ← straighteningMap_extChartAt (mem_extChartAt_source (x : X)),
      ← coe_straighteningHomeomorph (z := x), θ.left_inv mem_straighteningHomeomorph_source]
  have hgood := extChartAt_mem_derivInvertibleSet x
  have hderiv : (straighteningDerivEquiv x hgood :
        E →L[ℝ] (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e))) =
      (derivEquivAtBase x : E →L[ℝ] (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e))) := by
    rw [straighteningDerivEquiv_coe, derivEquivAtBase, prodEquivOfInjective_coe]; rfl
  have hθ' : HasFDerivAt θ
      ((derivEquivAtBase x : E ≃L[ℝ] (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e))) :
        E →L[ℝ] _)
      (θ.symm (fiberInclusion c e (ψ x))) := by
    rw [hsymm, ← hderiv]
    exact hasFDerivAt_straighteningMap x hgood
  have key := (θ.hasFDerivAt_symm hψx hθ').comp (ψ x) (fiberInclusion c e).hasFDerivAt
  have hpt : extChartAt (𝓡 e) x x = ψ x := by rw [extChartAt_eq_preimageChart]; rfl
  rw [hpt]
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [ψ.open_target.mem_nhds (ψ.map_source mem_preimageChart_source)] with v hv
  rw [writtenInExtChartAt, extChartAt_eq_preimageChart, comp_apply, comp_apply,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, ← hχ, extChartAt_val_preimageChart_symm (x : X) hv,
    comp_apply, ← hχ, χ.right_inv (derivInvertibleSet_subset_target _ (straighteningHomeomorph_symm_fiberInclusion_mem hv))]
  all_goals simp only [comp_apply, hθ]

theorem mfderiv_subtype_val (x : ↥(F ⁻¹' {y})) :
    mfderiv (𝓡 e) I (Subtype.val : ↥(F ⁻¹' {y}) → X) x =
      ((derivEquivAtBase x).symm :
        (EuclideanSpace ℝ (Fin c)) × (EuclideanSpace ℝ (Fin e)) →L[ℝ] E).comp (fiberInclusion c e) :=
  (hasMFDerivAt_subtype_val x).mfderiv

theorem range_mfderiv_subtype_val_eq_ker_mfderiv (x : ↥(F ⁻¹' {y})) :
    LinearMap.range (mfderiv (𝓡 e) I (Subtype.val : ↥(F ⁻¹' {y}) → X) x).toLinearMap =
      LinearMap.ker (mfderiv I (𝓡 c) F (x : X)).toLinearMap := by
  rw [mfderiv_subtype_val, mfderiv_eq_fderiv_inExtChart (y := y)]
  exact range_prodEquivOfInjective_symm_comp_fiberInclusion hF.finrank_eq _ _ _

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {e c : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {F : X → EuclideanSpace ℝ (Fin c)} {y : EuclideanSpace ℝ (Fin c)} [hF : IsSmoothRegularValue I e F y]
  {z : ↥(F ⁻¹' {y})}

variable (z) in
def normalizedStraightening : OpenPartialHomeomorph E E :=
  (straighteningHomeomorph z).transHomeomorph (derivEquivAtBase z).symm.toHomeomorph

@[simp] lemma normalizedStraightening_apply (u : E) :
    normalizedStraightening z u = (derivEquivAtBase z).symm (straighteningMap z u) := rfl

lemma normalizedStraightening_source : (normalizedStraightening z).source = (straighteningHomeomorph z).source := rfl

lemma normalizedStraightening_symm_apply (u : E) :
    (normalizedStraightening z).symm u = (straighteningHomeomorph z).symm (derivEquivAtBase z u) := rfl

variable (z) in
def normalizedStraighteningModelSpace : OpenPartialHomeomorph H H :=
  (I.toHomeomorph.transOpenPartialHomeomorph (normalizedStraightening z)).transHomeomorph I.toHomeomorph.symm

@[simp] lemma normalizedStraighteningModelSpace_apply (h : H) : normalizedStraighteningModelSpace z h = I.symm (normalizedStraightening z (I h)) := rfl

lemma normalizedStraighteningModelSpace_symm_apply (h : H) :
    (normalizedStraighteningModelSpace z).symm h = I.symm ((normalizedStraightening z).symm (I h)) := rfl

lemma normalizedStraighteningModelSpace_source : (normalizedStraighteningModelSpace z).source = I ⁻¹' (straighteningHomeomorph z).source := rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.RegularValueLevelSet
