import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.SmoothEmbedding
set_option backward.isDefEq.respectTransparency false

open scoped Topology Manifold ContDiff
open Set Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.RegularValuePreimage

section
variable (n : ℕ)

def consEquiv : (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp p.2))
      invFun := fun y => (y 0, WithLp.toLp 2 fun j => y j.succ)
      map_add' := fun p q => by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c p => by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      left_inv := fun p => by
        ext i <;> simp
      right_inv := fun y => by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }

@[simp] lemma consEquiv_apply_zero (p : ℝ × EuclideanSpace ℝ (Fin n)) : consEquiv n p 0 = p.1 := rfl

@[simp] lemma consEquiv_apply_succ (p : ℝ × EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    consEquiv n p j.succ = p.2 j := by simp [consEquiv]

@[simp] lemma consEquiv_symm_apply_snd (y : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    ((consEquiv n).symm y).2 j = y j.succ := rfl

@[simp] lemma consEquiv_symm_apply_fst (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ((consEquiv n).symm y).1 = y 0 := rfl

def dropCoord (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 fun j => y (i.succAbove j)
      map_add' := fun y y' => by ext j; simp
      map_smul' := fun c y => by ext j; simp }

@[simp] lemma dropCoord_apply (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    dropCoord n i y j = y (i.succAbove j) := rfl

lemma eq_smul_single_of_dropCoord_eq_zero {i : Fin (n + 1)} {y : EuclideanSpace ℝ (Fin (n + 1))}
    (h : dropCoord n i y = 0) : y = y i • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  by_cases hk : k = i
  · subst hk; simp
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    have := congr_arg (fun z => z j) h
    simp only [dropCoord_apply, PiLp.zero_apply] at this
    simp [this, Fin.succAbove_ne]

def straightenEquiv (i : Fin (n + 1)) (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (hL : L (EuclideanSpace.single i 1) ≠ 0) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := by
  let A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (consEquiv n : _ →L[ℝ] _).comp (L.prod (dropCoord n i))
  have hinj : Injective A := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw' : (L w, dropCoord n i w) = 0 := by
      simpa [A] using hw
    have h2 : dropCoord n i w = 0 := congr_arg Prod.snd hw'
    have h1 : L w = 0 := congr_arg Prod.fst hw'
    have hw_eq := eq_smul_single_of_dropCoord_eq_zero n h2
    rw [hw_eq, map_smul, smul_eq_mul, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · rw [hw_eq, h1, zero_smul]
    · exact absurd h1 hL
  exact LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective A.toLinearMap
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩)

@[simp] lemma straightenEquiv_coe (i : Fin (n + 1)) (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (hL : L (EuclideanSpace.single i 1) ≠ 0) :
    (straightenEquiv n i L hL : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      = (consEquiv n : _ →L[ℝ] _).comp (L.prod (dropCoord n i)) := by
  ext1 w; rfl

lemma straightenEquiv_apply_zero (i : Fin (n + 1)) (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (hL : L (EuclideanSpace.single i 1) ≠ 0) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    straightenEquiv n i L hL w 0 = L w := rfl

lemma exists_apply_single_ne_zero (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ i, L (EuclideanSpace.single i 1) ≠ 0 := by
  by_contra h
  push Not at h
  apply hL
  apply ContinuousLinearMap.coe_injective
  classical
  refine (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.ext fun i => ?_
  simp [h]

def consZero : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (consEquiv n : _ →L[ℝ] _).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))

def tail : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp ((consEquiv n).symm : _ →L[ℝ] _)

lemma consZero_apply (v : EuclideanSpace ℝ (Fin n)) : consZero n v = consEquiv n (0, v) := rfl

@[simp] lemma consZero_apply_zero (v : EuclideanSpace ℝ (Fin n)) : consZero n v 0 = 0 := rfl

@[simp] lemma tail_consEquiv (p : ℝ × EuclideanSpace ℝ (Fin n)) : tail n (consEquiv n p) = p.2 := by
  simp [tail]

@[simp] lemma tail_consZero (v : EuclideanSpace ℝ (Fin n)) : tail n (consZero n v) = v := by
  rw [consZero_apply, tail_consEquiv]

lemma consZero_tail {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y 0 = 0) : consZero n (tail n y) = y := by
  apply (consEquiv n).symm.injective
  rw [consZero_apply, ContinuousLinearEquiv.symm_apply_apply]
  ext
  · rw [consEquiv_symm_apply_fst, hy]
  · rfl

lemma consZero_injective : Injective (consZero n) :=
  fun v w h => by simpa using congr_arg (tail n) h

@[simp] lemma tail_straightenEquiv (i : Fin (n + 1)) (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (hL : L (EuclideanSpace.single i 1) ≠ 0) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    tail n (straightenEquiv n i L hL w) = dropCoord n i w := by
  change tail n ((consEquiv n : _ →L[ℝ] _).comp (L.prod (dropCoord n i)) w) = _
  simp

lemma range_straightenEquiv_symm_comp_consZero (i : Fin (n + 1))
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) (hL : L (EuclideanSpace.single i 1) ≠ 0) :
    (((straightenEquiv n i L hL).symm :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).comp (consZero n)).range =
      L.ker := by
  ext w
  simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_comp', comp_apply, ContinuousLinearEquiv.coe_coe]
  constructor
  · rintro ⟨v, rfl⟩
    rw [← straightenEquiv_apply_zero n i L hL, ContinuousLinearEquiv.apply_symm_apply,
      consZero_apply_zero]
  · intro hw
    exact ⟨tail n (straightenEquiv n i L hL w), by
      rw [consZero_tail n (by rw [straightenEquiv_apply_zero]; exact hw),
        ContinuousLinearEquiv.symm_apply_apply]⟩

end

section

class IsRegularValue (n : outParam ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] (F : M → ℝ) (b : ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ F
  mfderiv_ne_zero : ∀ x, F x = b → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) F x ≠ 0

variable (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M]

def inChart (F : M → ℝ) (x : M) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
  F ∘ (extChartAt (𝓡 (n + 1)) x).symm

variable {n} {F : M → ℝ} {b : ℝ}

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
lemma inChart_apply (x : M) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    inChart n F x u = F ((extChartAt (𝓡 (n + 1)) x).symm u) := rfl

lemma contDiffOn_inChart [hF : IsRegularValue n F b] (x : M) :
    ContDiffOn ℝ ∞ (inChart n F x) (extChartAt (𝓡 (n + 1)) x).target := by
  have h := (contMDiff_iff.1 hF.contMDiff).2 x (F x)
  simpa only [inChart, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_source, preimage_univ, inter_univ, id_comp] using h

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
lemma mfderiv_eq_fderiv_inChart [hF : IsRegularValue n F b] (x : M) :
    mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) F x = fderiv ℝ (inChart n F x) (extChartAt (𝓡 (n + 1)) x x) := by
  rw [((hF.contMDiff x).mdifferentiableAt (by simp)).mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp,
    modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
lemma fderiv_inChart_ne_zero [hF : IsRegularValue n F b] (z : ↥(F ⁻¹' {b})) :
    fderiv ℝ (inChart n F (z : M)) (extChartAt (𝓡 (n + 1)) (z : M) z) ≠ 0 := by
  rw [← mfderiv_eq_fderiv_inChart (b := b)]
  exact hF.mfderiv_ne_zero z z.2

private lemma one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

def transverseSet (F : M → ℝ) (x : M) (i : Fin (n + 1)) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  (extChartAt (𝓡 (n + 1)) x).target ∩
    (fun u => fderiv ℝ (inChart n F x) u (EuclideanSpace.single i 1)) ⁻¹' {0}ᶜ

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
lemma transverseSet_subset_target (x : M) (i : Fin (n + 1)) :
    transverseSet F x i ⊆ (extChartAt (𝓡 (n + 1)) x).target :=
  inter_subset_left

lemma isOpen_transverseSet [IsRegularValue n F b] (x : M) (i : Fin (n + 1)) : IsOpen (transverseSet F x i) := by
  refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_extChartAt_target x) isOpen_compl_singleton
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous
    |>.comp_continuousOn ((contDiffOn_inChart (b := b) x).continuousOn_fderiv_of_isOpen
      (isOpen_extChartAt_target x) one_le_infty)

def straighten (F : M → ℝ) (b : ℝ) (x : M) (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
  fun u => consEquiv n (inChart n F x u - b, dropCoord n i u)

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
@[simp] lemma straighten_apply_zero (x : M) (i : Fin (n + 1)) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    straighten F b x i u 0 = inChart n F x u - b := rfl

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
@[simp] lemma tail_straighten (x : M) (i : Fin (n + 1)) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    tail n (straighten F b x i u) = dropCoord n i u :=
  tail_consEquiv n _

lemma contDiffOn_straighten [IsRegularValue n F b] (x : M) (i : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (straighten F b x i) (extChartAt (𝓡 (n + 1)) x).target :=
  (consEquiv n).contDiff.comp_contDiffOn
    (((contDiffOn_inChart (b := b) x).sub contDiffOn_const).prodMk
      (dropCoord n i).contDiff.contDiffOn)

lemma hasFDerivAt_straighten [IsRegularValue n F b] (x : M) (i : Fin (n + 1))
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ transverseSet F x i) :
    HasFDerivAt (straighten F b x i)
      (straightenEquiv n i (fderiv ℝ (inChart n F x) u) hu.2 : _ →L[ℝ] _) u := by
  have hd : DifferentiableAt ℝ (inChart n F x) u :=
    ((contDiffOn_inChart (b := b) x).differentiableOn (by simp) u hu.1).differentiableAt
      ((isOpen_extChartAt_target x).mem_nhds hu.1)
  exact ((consEquiv n).hasFDerivAt.comp u
    ((hd.hasFDerivAt.sub_const b).prodMk (dropCoord n i).hasFDerivAt)).congr_fderiv
    (straightenEquiv_coe n i (fderiv ℝ (inChart n F x) u) hu.2).symm

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
def PartialDerivNeZero (z : ↥(F ⁻¹' {b})) (i : Fin (n + 1)) : Prop :=
  fderiv ℝ (inChart n F (z : M)) (extChartAt (𝓡 (n + 1)) (z : M) z) (EuclideanSpace.single i 1) ≠ 0

variable [IsRegularValue n F b]

def straightenPartialHomeomorph (z : ↥(F ⁻¹' {b})) (i : Fin (n + 1)) (hi : PartialDerivNeZero z i) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))) :=
  (ContDiffAt.toOpenPartialHomeomorph (straighten F b (z : M) i)
    (((contDiffOn_straighten (b := b) (z : M) i).contDiffAt
      ((isOpen_extChartAt_target (z : M)).mem_nhds (mem_extChartAt_target (z : M)))))
    (hasFDerivAt_straighten (b := b) (z : M) i ⟨mem_extChartAt_target (z : M), hi⟩)
    (by simp)).restrOpen (transverseSet F (z : M) i) (isOpen_transverseSet (b := b) (z : M) i)

variable {z : ↥(F ⁻¹' {b})} {i : Fin (n + 1)} {hi : PartialDerivNeZero z i}

@[simp] lemma straightenPartialHomeomorph_coe : ⇑(straightenPartialHomeomorph z i hi) = straighten F b (z : M) i := rfl

lemma straightenPartialHomeomorph_source_subset : (straightenPartialHomeomorph z i hi).source ⊆ transverseSet F (z : M) i := inter_subset_right

lemma mem_straightenPartialHomeomorph_source : extChartAt (𝓡 (n + 1)) (z : M) z ∈ (straightenPartialHomeomorph z i hi).source :=
  ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, mem_extChartAt_target (z : M), hi⟩

lemma contDiffOn_straightenPartialHomeomorph_symm : ContDiffOn ℝ ∞ (straightenPartialHomeomorph z i hi).symm (straightenPartialHomeomorph z i hi).target := by
  intro y hy
  have hx : (straightenPartialHomeomorph z i hi).symm y ∈ transverseSet F (z : M) i :=
    straightenPartialHomeomorph_source_subset ((straightenPartialHomeomorph z i hi).map_target hy)
  exact ((straightenPartialHomeomorph z i hi).contDiffAt_symm hy (hasFDerivAt_straighten (b := b) (z : M) i hx)
    ((contDiffOn_straighten (b := b) (z : M) i).contDiffAt
      ((isOpen_extChartAt_target (z : M)).mem_nhds hx.1))).contDiffWithinAt

end

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] {F : M → ℝ} {b : ℝ} [IsRegularValue n F b]

variable {z : ↥(F ⁻¹' {b})} {i : Fin (n + 1)} {hi : PartialDerivNeZero z i}

omit [IsManifold (𝓡 (n + 1)) ∞ M] [IsRegularValue n F b] in
lemma straighten_extChartAt {w : ↥(F ⁻¹' {b})}
    (hw : (w : M) ∈ (extChartAt (𝓡 (n + 1)) (z : M)).source) :
    straighten F b (z : M) i (extChartAt (𝓡 (n + 1)) (z : M) w) =
      consZero n (dropCoord n i (extChartAt (𝓡 (n + 1)) (z : M) w)) := by
  have hFw : F w = b := w.2
  simp only [straighten, consZero_apply, inChart_apply, PartialEquiv.left_inv _ hw, hFw, sub_self]

omit [IsManifold (𝓡 (n + 1)) ∞ M] [IsRegularValue n F b] in
lemma inChart_eq_of_straighten_eq_consZero {u : EuclideanSpace ℝ (Fin (n + 1))}
    {v : EuclideanSpace ℝ (Fin n)}
    (h : straighten F b (z : M) i u = consZero n v) : inChart n F (z : M) u = b := by
  have h0 := congr_arg (fun y => y 0) h
  simpa [sub_eq_zero] using h0

variable (z i hi) in
def levelChart : OpenPartialHomeomorph ↥(F ⁻¹' {b}) (EuclideanSpace ℝ (Fin n)) where
  toFun w := dropCoord n i (extChartAt (𝓡 (n + 1)) (z : M) w)
  invFun v :=
    haveI := Classical.dec (consZero n v ∈ (straightenPartialHomeomorph z i hi).target)
    if h : consZero n v ∈ (straightenPartialHomeomorph z i hi).target then
      ⟨(extChartAt (𝓡 (n + 1)) (z : M)).symm ((straightenPartialHomeomorph z i hi).symm (consZero n v)),
        inChart_eq_of_straighten_eq_consZero (i := i) ((straightenPartialHomeomorph z i hi).right_inv h)⟩
    else z
  source := Subtype.val ⁻¹' ((extChartAt (𝓡 (n + 1)) (z : M)).source ∩
    extChartAt (𝓡 (n + 1)) (z : M) ⁻¹' (straightenPartialHomeomorph z i hi).source)
  target := consZero n ⁻¹' (straightenPartialHomeomorph z i hi).target
  map_source' w hw := by
    show consZero n (dropCoord n i (extChartAt (𝓡 (n + 1)) (z : M) w)) ∈ (straightenPartialHomeomorph z i hi).target
    rw [← straighten_extChartAt hw.1]
    exact (straightenPartialHomeomorph z i hi).map_source hw.2
  map_target' v hv := by
    simp only [dif_pos (show consZero n v ∈ (straightenPartialHomeomorph z i hi).target from hv)]
    have h1 : (straightenPartialHomeomorph z i hi).symm (consZero n v) ∈ (straightenPartialHomeomorph z i hi).source :=
      (straightenPartialHomeomorph z i hi).map_target hv
    have h2 : (straightenPartialHomeomorph z i hi).symm (consZero n v) ∈ (extChartAt (𝓡 (n + 1)) (z : M)).target :=
      transverseSet_subset_target _ _ (straightenPartialHomeomorph_source_subset h1)
    refine ⟨(extChartAt (𝓡 (n + 1)) (z : M)).map_target h2, ?_⟩
    rw [mem_preimage, PartialEquiv.right_inv _ h2]
    exact h1
  left_inv' w hw := by
    have hmem : consZero n (dropCoord n i (extChartAt (𝓡 (n + 1)) (z : M) w)) ∈
        (straightenPartialHomeomorph z i hi).target := by
      rw [← straighten_extChartAt hw.1]; exact (straightenPartialHomeomorph z i hi).map_source hw.2
    simp only [dif_pos hmem]
    apply Subtype.ext
    show (extChartAt (𝓡 (n + 1)) (z : M)).symm
      ((straightenPartialHomeomorph z i hi).symm (consZero n (dropCoord n i (extChartAt (𝓡 (n + 1)) (z : M) w)))) = w
    rw [← straighten_extChartAt hw.1, ← straightenPartialHomeomorph_coe (hi := hi), (straightenPartialHomeomorph z i hi).left_inv hw.2,
      PartialEquiv.left_inv _ hw.1]
  right_inv' v hv := by
    simp only [dif_pos (show consZero n v ∈ (straightenPartialHomeomorph z i hi).target from hv)]
    have h1 : (straightenPartialHomeomorph z i hi).symm (consZero n v) ∈ (straightenPartialHomeomorph z i hi).source :=
      (straightenPartialHomeomorph z i hi).map_target hv
    have h2 : (straightenPartialHomeomorph z i hi).symm (consZero n v) ∈ (extChartAt (𝓡 (n + 1)) (z : M)).target :=
      transverseSet_subset_target _ _ (straightenPartialHomeomorph_source_subset h1)
    rw [PartialEquiv.right_inv _ h2, ← tail_straighten (F := F) (b := b) (z : M) i,
      ← straightenPartialHomeomorph_coe (hi := hi), (straightenPartialHomeomorph z i hi).right_inv hv, tail_consZero]
  open_source := (isOpen_extChartAt_preimage' (z : M) (straightenPartialHomeomorph z i hi).open_source).preimage
    continuous_subtype_val
  open_target := (straightenPartialHomeomorph z i hi).open_target.preimage (consZero n).continuous
  continuousOn_toFun := (dropCoord n i).continuous.comp_continuousOn <|
    (continuousOn_extChartAt (z : M)).comp continuous_subtype_val.continuousOn fun _ hw => hw.1
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have : ContinuousOn
        (fun v => (extChartAt (𝓡 (n + 1)) (z : M)).symm ((straightenPartialHomeomorph z i hi).symm (consZero n v)))
        (consZero n ⁻¹' (straightenPartialHomeomorph z i hi).target) :=
      (continuousOn_extChartAt_symm (z : M)).comp
        ((straightenPartialHomeomorph z i hi).continuousOn_symm.comp (consZero n).continuous.continuousOn fun _ hv => hv)
        fun _ hv => transverseSet_subset_target _ _ (straightenPartialHomeomorph_source_subset ((straightenPartialHomeomorph z i hi).map_target hv))
    refine this.congr fun v hv => ?_
    simp only [comp_apply, dif_pos (show consZero n v ∈ (straightenPartialHomeomorph z i hi).target from hv)]

@[simp] lemma levelChart_apply (w : ↥(F ⁻¹' {b})) :
    levelChart z i hi w = dropCoord n i (extChartAt (𝓡 (n + 1)) (z : M) w) := rfl

lemma levelChart_source : (levelChart z i hi).source = Subtype.val ⁻¹'
    ((extChartAt (𝓡 (n + 1)) (z : M)).source ∩
      extChartAt (𝓡 (n + 1)) (z : M) ⁻¹' (straightenPartialHomeomorph z i hi).source) :=
  rfl

lemma levelChart_target : (levelChart z i hi).target = consZero n ⁻¹' (straightenPartialHomeomorph z i hi).target := rfl

lemma mem_levelChart_source : z ∈ (levelChart z i hi).source :=
  ⟨mem_extChartAt_source (z : M), mem_straightenPartialHomeomorph_source (hi := hi)⟩

lemma levelChart_symm_apply {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ (levelChart z i hi).target) :
    ((levelChart z i hi).symm v : M) =
      (extChartAt (𝓡 (n + 1)) (z : M)).symm ((straightenPartialHomeomorph z i hi).symm (consZero n v)) := by
  have h : (levelChart z i hi).symm v =
      ⟨(extChartAt (𝓡 (n + 1)) (z : M)).symm ((straightenPartialHomeomorph z i hi).symm (consZero n v)),
        inChart_eq_of_straighten_eq_consZero (i := i) ((straightenPartialHomeomorph z i hi).right_inv hv)⟩ :=
    dif_pos hv
  rw [h]

lemma straightenPartialHomeomorph_symm_consZero_mem {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ (levelChart z i hi).target) :
    (straightenPartialHomeomorph z i hi).symm (consZero n v) ∈ transverseSet F (z : M) i :=
  straightenPartialHomeomorph_source_subset ((straightenPartialHomeomorph z i hi).map_target hv)

def transverseIndex (z : ↥(F ⁻¹' {b})) : Fin (n + 1) :=
  Classical.choose (exists_apply_single_ne_zero n _ (fderiv_inChart_ne_zero (b := b) z))

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
lemma transverse_transverseIndex (z : ↥(F ⁻¹' {b})) : PartialDerivNeZero z (transverseIndex z) :=
  Classical.choose_spec (exists_apply_single_ne_zero n _ (fderiv_inChart_ne_zero (b := b) z))

instance instChartedSpacePreimage : ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥(F ⁻¹' {b}) where
  atlas := {φ | ∃ (z : ↥(F ⁻¹' {b})) (i : Fin (n + 1)) (hi : PartialDerivNeZero z i), φ = levelChart z i hi}
  chartAt z := levelChart z (transverseIndex z) (transverse_transverseIndex z)
  mem_chart_source _ := mem_levelChart_source
  chart_mem_atlas z := ⟨z, transverseIndex z, transverse_transverseIndex z, rfl⟩

lemma chartAt_eq_levelChart (z : ↥(F ⁻¹' {b})) :
    chartAt (EuclideanSpace ℝ (Fin n)) z = levelChart z (transverseIndex z) (transverse_transverseIndex z) := rfl

end

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] {F : M → ℝ} {b : ℝ} [IsRegularValue n F b]

lemma extChartAt_eq_levelChart (x : ↥(F ⁻¹' {b})) :
    extChartAt (𝓡 n) x = (levelChart x (transverseIndex x) (transverse_transverseIndex x)).toPartialEquiv := by
  rw [extChartAt, chartAt_eq_levelChart, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl]

lemma levelChart_symm_trans_apply {z z' : ↥(F ⁻¹' {b})} {i i' : Fin (n + 1)} {hi : PartialDerivNeZero z i}
    {hi' : PartialDerivNeZero z' i'}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ (levelChart z i hi).target) :
    ((levelChart z i hi).symm ≫ₕ levelChart z' i' hi') v =
      dropCoord n i' ((extChartAt (𝓡 (n + 1)) (z' : M) ∘ (extChartAt (𝓡 (n + 1)) (z : M)).symm)
        ((straightenPartialHomeomorph z i hi).symm (consZero n v))) := by
  simp only [OpenPartialHomeomorph.coe_trans, comp_apply, levelChart_apply,
    levelChart_symm_apply hv]

instance instIsManifoldPreimage : IsManifold (𝓡 n) ∞ ↥(F ⁻¹' {b}) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨z, i, hi, rfl⟩ ⟨z', i', hi', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, id_comp, range_id,
    inter_univ, preimage_id_eq, id_eq]
  have hmaps : MapsTo (fun v => (straightenPartialHomeomorph z i hi).symm (consZero n v))
      ((levelChart z i hi).symm ≫ₕ levelChart z' i' hi').source
      (((extChartAt (𝓡 (n + 1)) (z : M)).symm ≫ extChartAt (𝓡 (n + 1)) (z' : M)).source) := by
    rintro v ⟨hv1, hv2⟩
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff, mem_preimage]
    refine ⟨transverseSet_subset_target _ _ (straightenPartialHomeomorph_symm_consZero_mem hv1), ?_⟩
    rw [← levelChart_symm_apply hv1]
    exact hv2.1
  refine ((dropCoord n i').contDiff.comp_contDiffOn
    ((contDiffOn_ext_coord_change (I := 𝓡 (n + 1)) (n := ∞) (z' : M) (z : M)).comp
      (contDiffOn_straightenPartialHomeomorph_symm.comp (consZero n).contDiff.contDiffOn fun v hv => hv.1) hmaps)).congr ?_
  rintro v ⟨hv1, -⟩
  exact levelChart_symm_trans_apply hv1

lemma extChartAt_val_levelChart_symm {z : ↥(F ⁻¹' {b})} {i : Fin (n + 1)} {hi : PartialDerivNeZero z i}
    (y : M) {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ (levelChart z i hi).target) :
    extChartAt (𝓡 (n + 1)) y ((levelChart z i hi).symm v : M) =
      (extChartAt (𝓡 (n + 1)) y ∘ (extChartAt (𝓡 (n + 1)) (z : M)).symm)
        ((straightenPartialHomeomorph z i hi).symm (consZero n v)) := by
  rw [comp_apply, levelChart_symm_apply hv]

theorem contMDiff_levelSet_inclusion :
    ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (Subtype.val : ↥(F ⁻¹' {b}) → M) := by
  rw [contMDiff_iff]
  refine ⟨continuous_subtype_val, fun x y => ?_⟩
  rw [extChartAt_eq_levelChart]
  simp only [OpenPartialHomeomorph.coe_coe_symm]
  set ψ : OpenPartialHomeomorph ↥(F ⁻¹' {b}) (EuclideanSpace ℝ (Fin n)) :=
    levelChart x (transverseIndex x) (transverse_transverseIndex x)
  have hmaps : MapsTo (fun v => (straightenPartialHomeomorph x (transverseIndex x) (transverse_transverseIndex x)).symm (consZero n v))
      (ψ.target ∩ ψ.symm ⁻¹' (Subtype.val ⁻¹' (extChartAt (𝓡 (n + 1)) y).source))
      (((extChartAt (𝓡 (n + 1)) (x : M)).symm ≫ extChartAt (𝓡 (n + 1)) y).source) := by
    rintro v ⟨hv1, hv2⟩
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff, mem_preimage]
    refine ⟨transverseSet_subset_target _ _ (straightenPartialHomeomorph_symm_consZero_mem hv1), ?_⟩
    rw [← levelChart_symm_apply hv1]
    exact hv2
  refine (((contDiffOn_ext_coord_change (I := 𝓡 (n + 1)) (n := ∞) y (x : M)).comp
      (contDiffOn_straightenPartialHomeomorph_symm.comp (consZero n).contDiff.contDiffOn fun v hv => hv.1) hmaps)).congr ?_
  rintro v ⟨hv1, -⟩
  exact extChartAt_val_levelChart_symm y hv1

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

theorem ContMDiffWithinAt.of_comp_subtype_val {k : WithTop ℕ∞} {g : N → ↥(F ⁻¹' {b})} {s : Set N}
    {y : N} (h : ContMDiffWithinAt J (𝓡 (n + 1)) k (Subtype.val ∘ g) s y) :
    ContMDiffWithinAt J (𝓡 n) k g s y := by
  rw [contMDiffWithinAt_iff] at h ⊢
  refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 h.1, ?_⟩
  have heq : (extChartAt (𝓡 n) (g y)) ∘ g ∘ (extChartAt J y).symm =
      dropCoord n (transverseIndex (g y)) ∘
        ((extChartAt (𝓡 (n + 1)) ((Subtype.val ∘ g) y)) ∘ (Subtype.val ∘ g) ∘
          (extChartAt J y).symm) := by
    funext e
    simp only [comp_apply, extChartAt_eq_levelChart, OpenPartialHomeomorph.coe_coe, levelChart_apply]
  rw [heq]
  exact (dropCoord n (transverseIndex (g y))).contDiff.contDiffAt.comp_contDiffWithinAt _ h.2

theorem contMDiffWithinAt_iff_comp_subtype_val {k : WithTop ℕ∞} (hk : k ≤ ∞) {g : N → ↥(F ⁻¹' {b})}
    {s : Set N} {y : N} :
    ContMDiffWithinAt J (𝓡 n) k g s y ↔ ContMDiffWithinAt J (𝓡 (n + 1)) k (Subtype.val ∘ g) s y :=
  ⟨fun h => ((contMDiff_levelSet_inclusion (F := F) (b := b)).of_le hk).contMDiffAt
      |>.comp_contMDiffWithinAt y h,
    ContMDiffWithinAt.of_comp_subtype_val⟩

theorem contMDiffAt_iff_comp_subtype_val {k : WithTop ℕ∞} (hk : k ≤ ∞) {g : N → ↥(F ⁻¹' {b})}
    {y : N} :
    ContMDiffAt J (𝓡 n) k g y ↔ ContMDiffAt J (𝓡 (n + 1)) k (Subtype.val ∘ g) y :=
  contMDiffWithinAt_iff_comp_subtype_val hk

theorem contMDiff_iff_comp_subtype_val {k : WithTop ℕ∞} (hk : k ≤ ∞) {g : N → ↥(F ⁻¹' {b})} :
    ContMDiff J (𝓡 n) k g ↔ ContMDiff J (𝓡 (n + 1)) k (Subtype.val ∘ g) :=
  ⟨fun h y => (contMDiffAt_iff_comp_subtype_val hk).1 (h y),
    fun h y => (contMDiffAt_iff_comp_subtype_val hk).2 (h y)⟩

theorem ContMDiff.codRestrict_preimage {k : WithTop ℕ∞} {g : N → M}
    (hg : ContMDiff J (𝓡 (n + 1)) k g) (hgb : ∀ y, F (g y) = b) :
    ContMDiff J (𝓡 n) k (fun y => (⟨g y, hgb y⟩ : ↥(F ⁻¹' {b}))) :=
  fun y => ContMDiffWithinAt.of_comp_subtype_val (hg y)

end

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] {F : M → ℝ} {b : ℝ} [IsRegularValue n F b]

def straightenDerivEquiv (x : ↥(F ⁻¹' {b})) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  straightenEquiv n (transverseIndex x) (fderiv ℝ (inChart n F (x : M)) (extChartAt (𝓡 (n + 1)) (x : M) x))
    (transverse_transverseIndex x)

theorem hasMFDerivAt_subtype_val (x : ↥(F ⁻¹' {b})) :
    HasMFDerivAt (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(F ⁻¹' {b}) → M) x
      (((straightenDerivEquiv x).symm :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).comp (consZero n)) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ]
  set ψ : OpenPartialHomeomorph ↥(F ⁻¹' {b}) (EuclideanSpace ℝ (Fin n)) :=
    levelChart x (transverseIndex x) (transverse_transverseIndex x) with hψ
  set θ := straightenPartialHomeomorph x (transverseIndex x) (transverse_transverseIndex x) with hθ
  set c := extChartAt (𝓡 (n + 1)) (x : M) with hc
  have hψx : consZero n (ψ x) ∈ θ.target := ψ.map_source mem_levelChart_source
  have hsymm : θ.symm (consZero n (ψ x)) = c x := by
    rw [hψ, levelChart_apply,
      ← straighten_extChartAt (i := transverseIndex x) (mem_extChartAt_source (x : M)),
      ← straightenPartialHomeomorph_coe (hi := transverse_transverseIndex x), θ.left_inv mem_straightenPartialHomeomorph_source]
  have hθ' : HasFDerivAt θ
      (straightenDerivEquiv x : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (θ.symm (consZero n (ψ x))) := by
    rw [hsymm]
    exact hasFDerivAt_straighten (b := b) (x : M) (transverseIndex x) ⟨mem_extChartAt_target _, transverse_transverseIndex x⟩
  have key := (θ.hasFDerivAt_symm hψx hθ').comp (ψ x) (consZero n).hasFDerivAt
  have hpt : extChartAt (𝓡 n) x x = ψ x := by rw [extChartAt_eq_levelChart]; rfl
  rw [hpt]
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [ψ.open_target.mem_nhds (ψ.map_source mem_levelChart_source)] with v hv
  rw [writtenInExtChartAt, extChartAt_eq_levelChart, comp_apply, comp_apply,
    OpenPartialHomeomorph.coe_coe_symm, comp_apply, ← hc, extChartAt_val_levelChart_symm (x : M) hv,
    comp_apply, ← hc, c.right_inv (transverseSet_subset_target _ _ (straightenPartialHomeomorph_symm_consZero_mem hv))]

theorem mfderiv_subtype_val (x : ↥(F ⁻¹' {b})) :
    mfderiv (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(F ⁻¹' {b}) → M) x =
      ((straightenDerivEquiv x).symm :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).comp (consZero n) :=
  (hasMFDerivAt_subtype_val x).mfderiv

theorem mfderiv_subtype_val_injective (x : ↥(F ⁻¹' {b})) :
    Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(F ⁻¹' {b}) → M) x) := by
  rw [mfderiv_subtype_val]
  exact (straightenDerivEquiv x).symm.injective.comp (consZero_injective n)

theorem range_mfderiv_subtype_val (x : ↥(F ⁻¹' {b})) :
    (mfderiv (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(F ⁻¹' {b}) → M) x).range =
      (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) F (x : M)).ker := by
  rw [mfderiv_subtype_val, mfderiv_eq_fderiv_inChart (b := b)]
  exact range_straightenEquiv_symm_comp_consZero n (transverseIndex x) _ (transverse_transverseIndex x)

end

section

variable (n : ℕ) in
def prodCommConsEquiv : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (ContinuousLinearEquiv.prodComm ℝ _ _).trans (consEquiv n)

lemma prodCommConsEquiv_apply_zero {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    prodCommConsEquiv n (v, 0) = consZero n v := rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.RegularValuePreimage
