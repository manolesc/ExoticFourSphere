import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.InwardVectorField
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

open scoped Topology Manifold ContDiff Bundle
open Set Function Bundle

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W]

def firstCoordProj (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0

@[simp] lemma firstCoordProj_apply (y : EuclideanSpace ℝ (Fin (n + 1))) : firstCoordProj n y = y 0 := rfl

variable (n) in
def chartNormalCoord (p : W) (x : W) : ℝ := (extChartAt (𝓡∂ (n + 1)) p x) 0

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
lemma chartNormalCoord_nonneg (p x : W) : 0 ≤ chartNormalCoord n p x := extChartAt_apply_zero_nonneg p x

lemma chartNormalCoord_eq_zero_iff {p x : W} (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) p).source) :
    chartNormalCoord n p x = 0 ↔ x ∈ (𝓡∂ (n + 1)).boundary W :=
  extChartAt_apply_zero_eq_zero_iff hx

lemma chartNormalCoord_pos_iff {p x : W} (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) p).source) :
    0 < chartNormalCoord n p x ↔ x ∉ (𝓡∂ (n + 1)).boundary W := by
  rw [← chartNormalCoord_eq_zero_iff hx]
  exact ⟨fun h h0 => h.ne' h0, fun h => lt_of_le_of_ne (chartNormalCoord_nonneg p x) (Ne.symm h)⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
lemma chartNormalCoord_eq_comp (p : W) : chartNormalCoord n p = firstCoordProj n ∘ extChartAt (𝓡∂ (n + 1)) p := rfl

lemma contMDiffAt_chartNormalCoord {p x : W} (hx : x ∈ (chartAt (EuclideanHalfSpace (n + 1)) p).source) :
    ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (chartNormalCoord n p) x := by
  rw [chartNormalCoord_eq_comp]
  exact (firstCoordProj n).contDiff.contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' hx)

lemma hasMFDerivAt_chartNormalCoord {p x : W} (hx : x ∈ (chartAt (EuclideanHalfSpace (n + 1)) p).source) :
    HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (chartNormalCoord n p) x
      ((firstCoordProj n).comp (tangentCoordChange (𝓡∂ (n + 1)) x p x)) := by
  refine ⟨(contMDiffAt_chartNormalCoord hx).continuousAt, ?_⟩
  have hx' : x ∈ (extChartAt (𝓡∂ (n + 1)) x).source ∩ (extChartAt (𝓡∂ (n + 1)) p).source :=
    ⟨mem_extChartAt_source x, by rwa [extChartAt_source]⟩
  exact (firstCoordProj n).hasFDerivAt.comp_hasFDerivWithinAt _ (hasFDerivWithinAt_tangentCoordChange hx')

def directionalDeriv (β : W → ℝ) (z : W) (v : TangentSpace (𝓡∂ (n + 1)) z) : ℝ :=
  mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) β z v

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
lemma hasMFDerivAt_finset_sum {ι : Type*} (I : Finset ι) {g : ι → W → ℝ} {x : W}
    {g' : ι → (TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] ℝ)}
    (h : ∀ i ∈ I, HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (g i) x (g' i)) :
    HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (fun y => ∑ i ∈ I, g i y) x (∑ i ∈ I, g' i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ((hasMFDerivAt_const (I := 𝓡∂ (n + 1)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) x).congr_mfderiv
      Finset.sum_empty.symm).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => Finset.sum_empty)
  | insert a s ha ih =>
    exact (((h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).congr_mfderiv
      (Finset.sum_insert ha).symm).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => Finset.sum_insert ha)

variable [T2Space W] [SigmaCompactSpace W]

theorem exists_boundaryDefiningFunction :
    ∃ β : W → ℝ, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ β ∧ (∀ x, 0 ≤ β x) ∧
      (∀ x, β x = 0 ↔ x ∈ (𝓡∂ (n + 1)).boundary W) ∧
      ∀ z ∈ (𝓡∂ (n + 1)).boundary W, ∀ v : TangentSpace (𝓡∂ (n + 1)) z, 0 < normalCoord v →
        0 < directionalDeriv β z v := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡∂ (n + 1)) W
  let β : W → ℝ := fun x => ∑ᶠ i, ρ i x • chartNormalCoord n i x
  have hsupp : ∀ i x, ρ i x ≠ 0 → x ∈ (chartAt (EuclideanHalfSpace (n + 1)) i).source :=
    fun i x hx => hρ i (subset_tsupport _ hx)
  have hβ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ β :=
    ρ.contMDiff_finsum_smul fun i x hx => contMDiffAt_chartNormalCoord (hρ i hx)
  have hβ0 : ∀ x, 0 ≤ β x := fun x =>
    finsum_nonneg fun i => smul_nonneg (ρ.nonneg i x) (chartNormalCoord_nonneg i x)
  refine ⟨β, hβ, hβ0, fun x => ⟨fun h => ?_, fun h => ?_⟩, fun z hz v hv => ?_⟩
  · by_contra hxb
    have hfin : (support fun i => ρ i x • chartNormalCoord n i x).Finite :=
      (ρ.locallyFinite.point_finite x).subset fun i hi => by
        simp only [mem_setOf_eq, support, ne_eq, smul_eq_mul, mul_eq_zero, not_or] at hi ⊢
        exact hi.1
    obtain ⟨i, hi⟩ : ∃ i, ρ i x ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 := ρ.sum_eq_one (mem_univ x)
      rw [finsum_eq_zero_of_forall_eq_zero hall] at h1
      exact zero_ne_one h1
    have hpos : 0 < ρ i x • chartNormalCoord n i x :=
      smul_pos (lt_of_le_of_ne (ρ.nonneg i x) (Ne.symm hi))
        ((chartNormalCoord_pos_iff (by rw [extChartAt_source]; exact hsupp i x hi)).2 hxb)
    have hle : ρ i x • chartNormalCoord n i x ≤ β x :=
      single_le_finsum i hfin fun j => smul_nonneg (ρ.nonneg j x) (chartNormalCoord_nonneg j x)
    linarith
  · refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
    by_cases hi : ρ i x = 0
    · rw [hi, zero_smul]
    · rw [(chartNormalCoord_eq_zero_iff (by rw [extChartAt_source]; exact hsupp i x hi)).2 h, smul_zero]
  · obtain ⟨I, hI⟩ := ρ.toPartitionOfUnity.exists_finset_nhds z
    have hβI : β =ᶠ[𝓝 z] fun y => ∑ i ∈ I, ρ i y • chartNormalCoord n i y := by
      filter_upwards [hI] with y hy
      exact finsum_eq_sum_of_support_subset _ fun i hi => hy.2 (by
        simp only [support, ne_eq, mem_setOf_eq, smul_eq_mul, mul_eq_zero, not_or] at hi ⊢
        exact hi.1)
    classical
    let dB : W → (TangentSpace (𝓡∂ (n + 1)) z →L[ℝ] ℝ) := fun i =>
      (firstCoordProj n).comp (tangentCoordChange (𝓡∂ (n + 1)) z i z)
    let dρ : W → (TangentSpace (𝓡∂ (n + 1)) z →L[ℝ] ℝ) := fun i =>
      mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (ρ i) z
    let d : W → (TangentSpace (𝓡∂ (n + 1)) z →L[ℝ] ℝ) := fun i =>
      if z ∈ tsupport (ρ i) then ρ i z • dB i + chartNormalCoord n i z • dρ i else 0
    have hd : ∀ i ∈ I, HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (fun y => ρ i y • chartNormalCoord n i y) z (d i) := by
      intro i _
      by_cases hzi : z ∈ tsupport (ρ i)
      · simp only [d, if_pos hzi]
        have h1 : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (ρ i) z (dρ i) :=
          ((ρ i).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
        exact h1.mul (hasMFDerivAt_chartNormalCoord (hρ i hzi))
      · simp only [d, if_neg hzi]
        have h0 : (fun y => ρ i y • chartNormalCoord n i y) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds hzi] with y hy
          rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
        exact (hasMFDerivAt_const (I := 𝓡∂ (n + 1)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) z).congr_of_eventuallyEq h0
    set Dsum : TangentSpace (𝓡∂ (n + 1)) z →L[ℝ] ℝ := ∑ i ∈ I, d i with hDsum
    have hsum : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) β z Dsum :=
      (hasMFDerivAt_finset_sum I hd).congr_of_eventuallyEq hβI
    have hval : directionalDeriv β z v = ∑ i ∈ I, d i v := by
      unfold directionalDeriv
      rw [hsum.mfderiv]
      change Dsum v = _
      rw [hDsum, ContinuousLinearMap.sum_apply]
    rw [hval]
    have hdv : ∀ i ∈ I, d i v = ρ i z * (tangentCoordChange (𝓡∂ (n + 1)) z i z v) 0 := by
      intro i _
      by_cases hzi : z ∈ tsupport (ρ i)
      · have hz0 : chartNormalCoord n i z = 0 :=
          (chartNormalCoord_eq_zero_iff (by rw [extChartAt_source]; exact hρ i hzi)).2 hz
        simp only [d, dB, if_pos hzi, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.comp_apply, hz0, zero_smul, add_zero, smul_eq_mul, firstCoordProj_apply]
        rfl
      · simp only [d, if_neg hzi, ContinuousLinearMap.zero_apply,
          image_eq_zero_of_notMem_tsupport hzi, zero_mul]
    rw [Finset.sum_congr rfl hdv]
    have hnn : ∀ i ∈ I, 0 ≤ ρ i z * (tangentCoordChange (𝓡∂ (n + 1)) z i z v) 0 := by
      intro i _
      by_cases hi : ρ i z = 0
      · rw [hi, zero_mul]
      · exact mul_nonneg (ρ.nonneg i z) (tangentCoordChange_apply_zero_nonneg
          ⟨mem_extChartAt_source z, by rw [extChartAt_source]; exact hsupp i z hi⟩ hz hv.le)
    obtain ⟨i, hiI, hi⟩ : ∃ i ∈ I, ρ i z ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 : ∑ i ∈ I, ρ i z = 1 := (hI.self_of_nhds).1
      rw [Finset.sum_eq_zero hall] at h1
      exact zero_ne_one h1
    refine Finset.sum_pos' hnn ⟨i, hiI, mul_pos (lt_of_le_of_ne (ρ.nonneg i z) (Ne.symm hi)) ?_⟩
    exact tangentCoordChange_apply_zero_pos
      ⟨mem_extChartAt_source z, by rw [extChartAt_source]; exact hsupp i z hi⟩ hz hv

variable (n) in
def boundaryDefiningFunction : W → ℝ := (exists_boundaryDefiningFunction (n := n) (W := W)).choose

lemma contMDiff_boundaryDefiningFunction : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (boundaryDefiningFunction n (W := W)) :=
  (exists_boundaryDefiningFunction (n := n) (W := W)).choose_spec.1

lemma boundaryDefiningFunction_nonneg (x : W) : 0 ≤ boundaryDefiningFunction n x :=
  (exists_boundaryDefiningFunction (n := n) (W := W)).choose_spec.2.1 x

lemma boundaryDefiningFunction_eq_zero_iff (x : W) :
    boundaryDefiningFunction n x = 0 ↔ x ∈ (𝓡∂ (n + 1)).boundary W :=
  (exists_boundaryDefiningFunction (n := n) (W := W)).choose_spec.2.2.1 x

lemma boundaryDefiningFunction_pos_iff (x : W) : 0 < boundaryDefiningFunction n x ↔ x ∉ (𝓡∂ (n + 1)).boundary W := by
  rw [← boundaryDefiningFunction_eq_zero_iff x]
  exact ⟨fun h h0 => h.ne' h0, fun h => lt_of_le_of_ne (boundaryDefiningFunction_nonneg x) (Ne.symm h)⟩

theorem boundaryDefiningFunction_deriv_pos_of_normalCoord_pos {z : W} (hz : z ∈ (𝓡∂ (n + 1)).boundary W)
    {v : TangentSpace (𝓡∂ (n + 1)) z} (hv : 0 < normalCoord v) :
    0 < directionalDeriv (boundaryDefiningFunction n) z v :=
  (exists_boundaryDefiningFunction (n := n) (W := W)).choose_spec.2.2.2 z hz v hv

theorem boundaryDefiningFunction_deriv_inwardVectorField_pos {z : W} (hz : z ∈ (𝓡∂ (n + 1)).boundary W) :
    0 < directionalDeriv (boundaryDefiningFunction n) z (inwardVectorField n z) :=
  boundaryDefiningFunction_deriv_pos_of_normalCoord_pos hz (normalCoord_inwardVectorField_pos hz)

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar
