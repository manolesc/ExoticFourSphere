import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.DistinctCriticalValues
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.SmoothSection
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff Bundle
open Set Filter Function Bundle

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {f : M → ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem exists_local_vectorField_mfderiv_eq_one (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x₀ : M}
    (hx₀ : ¬ IsCriticalPoint I f x₀) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ Y : (x : M) → TangentSpace I x,
      CMDiff[U] ∞ (T% Y) ∧ ∀ x ∈ U, mfderiv I 𝓘(ℝ, ℝ) f x (Y x) = (1 : ℝ) := by
  set e := trivializationAt E (TangentSpace I) x₀
  have hx₀e : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : E, mfderiv I 𝓘(ℝ, ℝ) f x₀ (e.symm x₀ v₀) ≠ 0 := by
    by_contra h
    push Not at h
    apply hx₀
    ext w
    rw [← e.symm_apply_apply_mk hx₀e w]
    exact h _
  let Y : (x : M) → TangentSpace I x := fun x => e.symm x v₀
  have hY : CMDiff[e.baseSet] ∞ (T% Y) := by
    rw [e.contMDiffOn_section_baseSet_iff]
    refine (contMDiffOn_const (c := v₀)).congr fun x hx => ?_
    simp only [Y, e.apply_mk_symm hx v₀]
  let ψ : M → ℝ := fun x => mfderiv I 𝓘(ℝ, ℝ) f x (Y x)
  have hψ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ψ e.baseSet :=
    ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp
      (hf.contMDiff_tangentMap le_rfl)).comp_contMDiffOn hY
  refine ⟨e.baseSet ∩ ψ ⁻¹' {r | r ≠ 0},
    hψ.continuousOn.isOpen_inter_preimage e.open_baseSet isOpen_ne, ⟨hx₀e, hv₀⟩,
    fun x => (ψ x)⁻¹ • Y x, ?_, fun x hx => ?_⟩
  · exact ((hψ.mono inter_subset_left).inv₀ fun x hx => hx.2).smul_section
      (hY.mono inter_subset_left)
  · rw [map_smul]
    exact inv_mul_cancel₀ hx.2

omit [I.Boundaryless] in
theorem exists_vectorField_mfderiv_eq (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) (hcrit : ∀ x ∈ tsupport ρ, ¬ IsCriticalPoint I f x) :
    ∃ X : (x : M) → TangentSpace I x,
      CMDiff ∞ (T% X) ∧ (∀ x, mfderiv I 𝓘(ℝ, ℝ) f x (X x) = ρ x) ∧
        ∀ x ∉ tsupport ρ, X x = 0 := by
  let t : (x : M) → Set (TangentSpace I x) :=
    fun x => {v | mfderiv I 𝓘(ℝ, ℝ) f x v = ρ x ∧ (x ∉ tsupport ρ → v = 0)}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x v hv w hw a b ha hb hab
    refine ⟨?_, fun hx => ?_⟩
    · change mfderiv I 𝓘(ℝ, ℝ) f x (a • v + b • w) = ρ x
      rw [map_add, map_smul, map_smul, hv.1, hw.1]
      change a * ρ x + b * ρ x = ρ x
      rw [← add_mul, hab, one_mul]
    · rw [hv.2 hx, hw.2 hx, smul_zero, smul_zero, add_zero]
  have Hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s : (x : M) → TangentSpace I x,
      CMDiff[U] ∞ (T% s) ∧ ∀ y ∈ U, s y ∈ t y := by
    intro x₀
    by_cases hx₀ : x₀ ∈ tsupport ρ
    · obtain ⟨U, hU, hx₀U, Y, hY, hY1⟩ := exists_local_vectorField_mfderiv_eq_one hf (hcrit x₀ hx₀)
      refine ⟨U, hU.mem_nhds hx₀U, fun x => ρ x • Y x, hρ.contMDiffOn.smul_section hY,
        fun y hy => ⟨?_, fun hy' => ?_⟩⟩
      · change mfderiv I 𝓘(ℝ, ℝ) f y (ρ y • Y y) = ρ y
        rw [map_smul, hY1 y hy]
        exact mul_one (ρ y)
      · change ρ y • Y y = 0
        rw [image_eq_zero_of_notMem_tsupport hy', zero_smul]
    · refine ⟨(tsupport ρ)ᶜ, (isClosed_tsupport ρ).isOpen_compl.mem_nhds hx₀, fun _ => 0,
        (contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn, fun y hy => ⟨?_, fun _ => rfl⟩⟩
      change mfderiv I 𝓘(ℝ, ℝ) f y 0 = ρ y
      rw [map_zero, image_eq_zero_of_notMem_tsupport hy]
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (TangentSpace I)
    (F_fiber := E) (n := (⊤ : ℕ∞)) t ht Hloc
  exact ⟨s, s.contMDiff, fun x => (hs x).1, fun x hx => (hs x).2 hx⟩

theorem exists_vectorField_mfderiv_eq_one (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hcrit : ∀ x ∈ K, ¬ IsCriticalPoint I f x) :
    ∃ X : (x : M) → TangentSpace I x,
      CMDiff ∞ (T% X) ∧ (∀ᶠ x in 𝓝ˢ K, mfderiv I 𝓘(ℝ, ℝ) f x (X x) = (1 : ℝ)) ∧
        (∀ x, (mfderiv I 𝓘(ℝ, ℝ) f x (X x) : ℝ) ∈ Icc (0 : ℝ) 1) ∧
        ∃ K' : Set M, IsCompact K' ∧ K' ⊆ U ∧ ∀ x ∉ K', X x = 0 := by
  haveI : LocallyCompactSpace H := I.locallyCompactSpace
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hC : IsClosed {x : M | IsCriticalPoint I f x} :=
    isClosed_setOf_isCriticalPoint (hf.of_le (by norm_cast))
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK
    (hU.inter hC.isOpen_compl) (subset_inter hKU fun x hx => hcrit x hx)
  obtain ⟨ρ, hρ0, hρ1, hρ01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := (⊤ : ℕ∞))
    hV.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.mpr hKV)
  have hsupp : tsupport ρ ⊆ closure V := by
    refine closure_mono fun x hx => ?_
    by_contra hxV
    exact hx (hρ0.self_of_nhdsSet x hxV)
  obtain ⟨X, hX, hXρ, hX0⟩ := exists_vectorField_mfderiv_eq hf ρ.contMDiff
    fun x hx => ((hVU (hsupp hx)).2 : _)
  refine ⟨X, hX, ?_, fun x => ?_, tsupport ρ, hVc.of_isClosed_subset (isClosed_tsupport ρ) hsupp,
    hsupp.trans (hVU.trans inter_subset_left), hX0⟩
  · filter_upwards [hρ1] with x hx
    rw [hXρ, hx]
  · rw [hXρ x]
    exact hρ01 x

end ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow
