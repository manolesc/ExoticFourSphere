import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped Manifold ContDiff Topology
open Set Function MeasureTheory Module

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.CriticalValue

section

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
  (I : ModelWithCorners ℝ E₀ H₀) {Z : Type*} [TopologicalSpace Z] [ChartedSpace H₀ Z]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def criticalSet (f : Z → F) : Set Z := {z | ¬ Surjective (mfderiv I 𝓘(ℝ, F) f z)}

def IsRegularValue (f : Z → F) (y : F) : Prop :=
  ∀ z, f z = y → Surjective (mfderiv I 𝓘(ℝ, F) f z)

variable {I}

lemma mem_criticalSet_iff {f : Z → F} {z : Z} :
    z ∈ criticalSet I f ↔ ¬ Surjective (mfderiv I 𝓘(ℝ, F) f z) := Iff.rfl

end

variable {a : ℕ} {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin a)) Z]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section

variable [FiniteDimensional ℝ F]

section

variable [IsManifold (𝓡 a) 1 Z] {f : Z → F}

omit [FiniteDimensional ℝ F] in
lemma mfderiv_eq_fderiv_comp_chart (hf : ContMDiff (𝓡 a) 𝓘(ℝ, F) 1 f) (z₀ : Z) {z : Z}
    (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin a)) z₀).source) :
    mfderiv (𝓡 a) 𝓘(ℝ, F) f z =
      (fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin a)) z₀).symm)
          (chartAt (EuclideanSpace ℝ (Fin a)) z₀ z)).comp
        (mfderiv (𝓡 a) (𝓡 a) (chartAt (EuclideanSpace ℝ (Fin a)) z₀) z) := by
  set c := chartAt (EuclideanSpace ℝ (Fin a)) z₀ with hc
  set g : EuclideanSpace ℝ (Fin a) → F := f ∘ c.symm with hg
  have hcd : c.MDifferentiable (𝓡 a) (𝓡 a) := mdifferentiable_chart z₀
  have hgs : ContMDiffOn (𝓡 a) 𝓘(ℝ, F) 1 g c.target :=
    hf.comp_contMDiffOn contMDiffOn_chart_symm
  have hgd : MDifferentiableAt (𝓡 a) 𝓘(ℝ, F) g (c z) :=
    (hgs.mdifferentiableOn (by simp) _ (c.map_source hz)).mdifferentiableAt
      (c.open_target.mem_nhds (c.map_source hz))
  have heq : f =ᶠ[𝓝 z] g ∘ c :=
    Filter.eventuallyEq_of_mem (c.open_source.mem_nhds hz) fun x hx => by
      simp only [hg, comp_apply, c.left_inv hx]
  rw [heq.mfderiv_eq, mfderiv_comp z hgd (hcd.mdifferentiableAt hz), mfderiv_eq_fderiv]
  try rfl

omit [FiniteDimensional ℝ F] in
lemma mem_criticalSet_iff_chart (hf : ContMDiff (𝓡 a) 𝓘(ℝ, F) 1 f) (z₀ : Z) {z : Z}
    (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin a)) z₀).source) :
    z ∈ criticalSet (𝓡 a) f ↔ ¬ Surjective (fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin a)) z₀).symm)
      (chartAt (EuclideanSpace ℝ (Fin a)) z₀ z)) := by
  rw [mem_criticalSet_iff, mfderiv_eq_fderiv_comp_chart hf z₀ hz]
  set A := fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin a)) z₀).symm)
    (chartAt (EuclideanSpace ℝ (Fin a)) z₀ z)
  set B := mfderiv (𝓡 a) (𝓡 a) (chartAt (EuclideanSpace ℝ (Fin a)) z₀) z
  have he : Surjective B := ((mdifferentiable_chart (I := 𝓡 a) z₀).mfderiv hz).surjective
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · have h' : Surjective (⇑A ∘ ⇑B) := h
    exact h'.of_comp
  · show Surjective (⇑A ∘ ⇑B)
    exact h.comp he

end

lemma exists_surjective_continuousLinearMap_of_le_finrank (haN : a ≤ finrank ℝ F) :
    ∃ π : F →L[ℝ] EuclideanSpace ℝ (Fin a), Surjective π := by
  set N := finrank ℝ F
  let e : F ≃L[ℝ] (Fin N → ℝ) := ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ).symm
  let p : (Fin N → ℝ) →ₗ[ℝ] (Fin a → ℝ) := LinearMap.funLeft ℝ ℝ (Fin.castLE haN)
  have hp : Surjective p :=
    LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.castLE_injective haN)
  refine ⟨((EuclideanSpace.equiv (Fin a) ℝ).symm : (Fin a → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin a)).comp
    ((LinearMap.toContinuousLinearMap p).comp (e : F →L[ℝ] (Fin N → ℝ))), ?_⟩
  exact (EuclideanSpace.equiv (Fin a) ℝ).symm.surjective.comp (hp.comp e.surjective)

lemma det_eq_zero_of_not_surjective {A : F →L[ℝ] F} (hA : ¬ Surjective A) : A.det = 0 := by
  by_contra h
  apply hA
  have hu : IsUnit (A : F →ₗ[ℝ] F) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  exact LinearMap.range_eq_top.mp ((LinearMap.isUnit_iff_range_eq_top _).mp hu)

section

variable [MeasurableSpace F] [BorelSpace F]

theorem measure_image_eq_zero_of_fderiv_not_surjective (μ : Measure F) [μ.IsAddHaarMeasure]
    (haN : a ≤ finrank ℝ F) {g : EuclideanSpace ℝ (Fin a) → F} {S : Set (EuclideanSpace ℝ (Fin a))}
    (hg : ∀ x ∈ S, DifferentiableAt ℝ g x) (hS : ∀ x ∈ S, ¬ Surjective (fderiv ℝ g x)) :
    μ (g '' S) = 0 := by
  obtain ⟨π, hπ⟩ := exists_surjective_continuousLinearMap_of_le_finrank (F := F) haN
  have himage : g '' S = (g ∘ π) '' (π ⁻¹' S) := by
    rw [image_comp, image_preimage_eq S hπ]
  rw [himage]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := μ)
    (f' := fun x => (fderiv ℝ g (π x)).comp π) (fun x hx => ?_) (fun x hx => ?_)
  · exact ((hg _ hx).hasFDerivAt.comp x π.hasFDerivAt).hasFDerivWithinAt
  · refine det_eq_zero_of_not_surjective fun h => hS _ hx ?_
    exact Surjective.of_comp (g := π) (by simpa [ContinuousLinearMap.coe_comp] using h)

variable [IsManifold (𝓡 a) 1 Z] [SecondCountableTopology Z]

theorem measure_image_criticalSet_eq_zero (μ : Measure F) [μ.IsAddHaarMeasure] {f : Z → F}
    (hf : ContMDiff (𝓡 a) 𝓘(ℝ, F) 1 f) (haN : a ≤ finrank ℝ F) : μ (f '' criticalSet (𝓡 a) f) = 0 := by
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun z : Z => (chartAt (EuclideanSpace ℝ (Fin a)) z).source)
    (fun z => (chartAt _ z).open_source.mem_nhds (mem_chart_source _ z))
  let c : Z → OpenPartialHomeomorph Z (EuclideanSpace ℝ (Fin a)) := fun z₀ => chartAt _ z₀
  let g : Z → EuclideanSpace ℝ (Fin a) → F := fun z₀ => f ∘ (c z₀).symm
  let S : Z → Set (EuclideanSpace ℝ (Fin a)) :=
    fun z₀ => {x | x ∈ (c z₀).target ∧ ¬ Surjective (fderiv ℝ (g z₀) x)}
  have hcover : f '' criticalSet (𝓡 a) f ⊆ ⋃ z₀ ∈ T, g z₀ '' S z₀ := by
    rintro _ ⟨z, hz, rfl⟩
    have hzU : z ∈ ⋃ z₀ ∈ T, (c z₀).source := by rw [hTU]; exact mem_univ z
    obtain ⟨z₀, hz₀, hzs⟩ := mem_iUnion₂.mp hzU
    refine mem_iUnion₂.mpr ⟨z₀, hz₀, (c z₀) z, ⟨(c z₀).map_source hzs, ?_⟩, ?_⟩
    · exact (mem_criticalSet_iff_chart hf z₀ hzs).mp hz
    · simp only [g, comp_apply, (c z₀).left_inv hzs]
  refine measure_mono_null hcover ((measure_biUnion_null_iff hTc).mpr fun z₀ _ => ?_)
  have hgs : ContDiffOn ℝ 1 (g z₀) (c z₀).target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn contMDiffOn_chart_symm)
  exact measure_image_eq_zero_of_fderiv_not_surjective μ haN
    (fun x hx => (hgs.differentiableOn (by simp) x hx.1).differentiableAt
      ((c z₀).open_target.mem_nhds hx.1))
    (fun x hx => hx.2)

end

end

section

variable {N : ℕ} [IsManifold (𝓡 a) 1 Z] [SecondCountableTopology Z]
  {f : Z → EuclideanSpace ℝ (Fin N)}

theorem volume_image_criticalSet_eq_zero (hf : ContMDiff (𝓡 a) (𝓡 N) 1 f) (haN : a ≤ N) :
    volume (f '' criticalSet (𝓡 a) f) = 0 :=
  measure_image_criticalSet_eq_zero volume hf (by rwa [finrank_euclideanSpace_fin])

end

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.CriticalValue
