import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.LinearizingChart
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.TransitMap
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.ModelVectorField

open scoped Manifold Topology ContDiff
open Set Function Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology RegularValuePreimage

section

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [CompleteSpace F'] in
theorem exists_hasStrictFDerivAt_extChartAt_comp_of_isInvertible_mfderiv {f : F' → M} {x₀ : F'}
    (hf : ContMDiffAt 𝓘(ℝ, F') I ∞ f x₀) (h : (mfderiv 𝓘(ℝ, F') I f x₀).IsInvertible) :
    ∃ L : F' ≃L[ℝ] E, ContDiffAt ℝ ∞ (extChartAt I (f x₀) ∘ f) x₀ ∧
      HasStrictFDerivAt (extChartAt I (f x₀) ∘ f) (L : F' →L[ℝ] E) x₀ := by
  set χ := extChartAt I (f x₀) with hχ
  set g : F' → E := χ ∘ f with hg_def
  have hg : ContDiffAt ℝ ∞ g x₀ := (contMDiffAt_iff_target.1 hf).2.contDiffAt
  have hχd : MDifferentiableAt I 𝓘(ℝ, E) χ (f x₀) := mdifferentiableAt_extChartAt (mem_chart_source H (f x₀))
  have h1 : mfderiv 𝓘(ℝ, F') 𝓘(ℝ, E) g x₀ = (mfderiv I 𝓘(ℝ, E) χ (f x₀)).comp (mfderiv 𝓘(ℝ, F') I f x₀) :=
    mfderiv_comp x₀ hχd (hf.mdifferentiableAt (by simp))
  have h2 : (mfderiv 𝓘(ℝ, F') 𝓘(ℝ, E) g x₀).IsInvertible := by
    rw [h1]; exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (f x₀))).comp h
  rw [mfderiv_eq_fderiv] at h2
  obtain ⟨L, hL⟩ := h2
  let L' : F' ≃L[ℝ] E := L
  have hL' : (L' : F' →L[ℝ] E) = fderiv ℝ g x₀ := hL
  refine ⟨L', hg, ?_⟩
  rw [hL']; exact hg.hasStrictFDerivAt (by simp)

theorem exists_nhds_injOn_of_isInvertible_mfderiv {f : F' → M} {x₀ : F'}
    (hf : ContMDiffAt 𝓘(ℝ, F') I ∞ f x₀) (h : (mfderiv 𝓘(ℝ, F') I f x₀).IsInvertible) :
    ∃ U ∈ 𝓝 x₀, InjOn f U := by
  obtain ⟨L, -, hs⟩ := exists_hasStrictFDerivAt_extChartAt_comp_of_isInvertible_mfderiv hf h
  refine ⟨_, (hs.toOpenPartialHomeomorph _).open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source,
    fun a ha b hb hab => ?_⟩
  have hi := (hs.toOpenPartialHomeomorph _).injOn
  rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe] at hi
  exact hi ha hb (by simp only [Function.comp_apply, hab])

variable [I.Boundaryless]

theorem map_nhds_eq_of_isInvertible_mfderiv {f : F' → M} {x₀ : F'}
    (hf : ContMDiffAt 𝓘(ℝ, F') I ∞ f x₀) (h : (mfderiv 𝓘(ℝ, F') I f x₀).IsInvertible) :
    map f (𝓝 x₀) = 𝓝 (f x₀) := by
  obtain ⟨L, -, hs⟩ := exists_hasStrictFDerivAt_extChartAt_comp_of_isInvertible_mfderiv hf h
  set χ := extChartAt I (f x₀) with hχ
  have hsrc : ∀ᶠ x in 𝓝 x₀, f x ∈ χ.source := hf.continuousAt.eventually (extChartAt_source_mem_nhds (I := I) (f x₀))
  have h1 : map f (𝓝 x₀) = map (χ.symm ∘ (χ ∘ f)) (𝓝 x₀) :=
    Filter.map_congr (hsrc.mono fun x hx => (χ.left_inv hx).symm)
  rw [h1, ← Filter.map_map, hs.map_nhds_eq_of_equiv]
  have h2 := map_extChartAt_symm_nhdsWithin_range (I := I) (f x₀)
  rwa [ModelWithCorners.Boundaryless.range_eq_univ, nhdsWithin_univ] at h2

theorem isOpen_image_of_isInvertible_mfderiv {f : F' → M} {U : Set F'} (hU : IsOpen U)
    (hf : ∀ x ∈ U, ContMDiffAt 𝓘(ℝ, F') I ∞ f x) (hd : ∀ x ∈ U, (mfderiv 𝓘(ℝ, F') I f x).IsInvertible) :
    IsOpen (f '' U) :=
  isOpen_image_of_map_nhds_eq hU fun x hx => map_nhds_eq_of_isInvertible_mfderiv (hf x hx) (hd x hx)

end

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] {S : GradientSlabData (𝓡 (n + 1)) M} {b : ℝ} {p q : M}

namespace GradientSlabData.IsolatedCriticalPair.NormalFormData

variable {T : S.IsolatedCriticalPair p q b} {lam k : ℕ} {Fr : T.NormalFormData lam k}

def tripleCoordinatesCLM (Fr : T.NormalFormData lam k) :
    (EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) →L[ℝ]
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :=
  (tripleConcatEquiv Fr.index_succ_add_eq_finrank : ((Fin lam → ℝ) × ℝ × (Fin k → ℝ)) →L[ℝ]
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)).comp
    ((unstablePiLpToPi : EuclideanSpace ℝ (Fin lam) →L[ℝ] (Fin lam → ℝ)).prodMap ((ContinuousLinearMap.id ℝ ℝ).prodMap
      (stablePiLpToPi : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin k → ℝ))))

lemma tripleCoordinatesCLM_apply (Fr : T.NormalFormData lam k) (m : EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) :
    Fr.tripleCoordinatesCLM m = Fr.toChartCoord m := rfl

lemma coe_tripleCoordinatesCLM (Fr : T.NormalFormData lam k) :
    (Fr.tripleCoordinatesCLM : (EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) →
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) = Fr.toChartCoord := rfl

namespace LinearizationData

variable (L : Fr.LinearizationData) [SigmaCompactSpace M]

lemma lowerPiece_def (m : EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) :
    L.lowerPiece m = Fr.lowerChart.chart.symm (Fr.toChartCoord (lowerShear (lowerGrowthFactor Fr.sliceParameter L.modelSpeed) Fr.lowerShearLinearMap m)) := rfl

lemma upperPiece_eq (m : EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) :
    L.upperPiece m = Fr.upperChart.chart.symm (Fr.toChartCoord (L.upperModelMap m)) := rfl

def normalFormMapDeriv (c d : ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    (EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) →L[ℝ]
      (EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) :=
  ((Real.exp L.modelTransitTime • (Fr.blockComplementEquiv : EuclideanSpace ℝ (Fin lam) →L[ℝ] EuclideanSpace ℝ (Fin lam)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin lam)) (ℝ × EuclideanSpace ℝ (Fin k)))) +
      Real.exp (-L.modelTransitTime) • ((c • Fr.derivBlockStableToUnstable.comp ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin k))).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin lam)) (ℝ × EuclideanSpace ℝ (Fin k))))) +
        (d • (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin k))).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin lam)) (ℝ × EuclideanSpace ℝ (Fin k)))).smulRight
            (Fr.derivBlockStableToUnstable z))).prod
    (((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin k))).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin lam)) (ℝ × EuclideanSpace ℝ (Fin k)))).prod
      (Real.exp (-L.modelTransitTime) • Fr.derivBlockStableToStable.comp ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin k))).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin lam)) (ℝ × EuclideanSpace ℝ (Fin k))))))

omit [SigmaCompactSpace M] in
lemma normalFormMapDeriv_apply_mk (c d : ℝ) (z₀ : EuclideanSpace ℝ (Fin k)) (δy : EuclideanSpace ℝ (Fin lam)) (δu : ℝ)
    (δz : EuclideanSpace ℝ (Fin k)) :
    L.normalFormMapDeriv c d z₀ (δy, δu, δz) = (Real.exp L.modelTransitTime • Fr.blockComplementEquiv δy + Real.exp (-L.modelTransitTime) • (c • Fr.derivBlockStableToUnstable δz + (d * δu) • Fr.derivBlockStableToUnstable z₀),
      δu, Real.exp (-L.modelTransitTime) • Fr.derivBlockStableToStable δz) := rfl

end LinearizationData

end GradientSlabData.IsolatedCriticalPair.NormalFormData

end

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] {S : GradientSlabData (𝓡 (n + 1)) M} {b : ℝ} {p q : M}

namespace GradientSlabData.IsolatedCriticalPair.NormalFormData

variable {T : S.IsolatedCriticalPair p q b} {lam k : ℕ} {Fr : T.NormalFormData lam k}

def shearCLM (Fr : T.NormalFormData lam k) :
    (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
      (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin lam)) (EuclideanSpace ℝ (Fin k))).prod
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin lam)) (EuclideanSpace ℝ (Fin k)) -
      Fr.lowerShearLinearMap.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin lam)) (EuclideanSpace ℝ (Fin k))))

lemma shearCLM_apply (Fr : T.NormalFormData lam k) (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    Fr.shearCLM v = Fr.lowerSliceShear v := rfl

lemma coe_shearCLM (Fr : T.NormalFormData lam k) :
    (Fr.shearCLM : (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) →
      (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))) = Fr.lowerSliceShear := rfl

def projUnstable : (EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) →L[ℝ] EuclideanSpace ℝ (Fin lam) :=
  ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin lam)) (ℝ × EuclideanSpace ℝ (Fin k))

def projAxis : (EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin k))).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin lam)) (ℝ × EuclideanSpace ℝ (Fin k)))

def projStable : (EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin k))).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin lam)) (ℝ × EuclideanSpace ℝ (Fin k)))

def axisScalingMapDeriv (c d : ℝ) (y : EuclideanSpace ℝ (Fin lam)) (z : EuclideanSpace ℝ (Fin k)) :
    (EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) →L[ℝ]
      (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :=
  (c • (projUnstable : (EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) →L[ℝ] EuclideanSpace ℝ (Fin lam)) +
      (d • (projAxis : (EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) →L[ℝ] ℝ)).smulRight y).prod
    (c⁻¹ • (projStable : (EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) →L[ℝ] EuclideanSpace ℝ (Fin k)) +
      ((-d / c ^ 2) • (projAxis : (EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) →L[ℝ] ℝ)).smulRight z)

omit [T2Space M] in
lemma axisScalingMapDeriv_apply (c d : ℝ) (y δy : EuclideanSpace ℝ (Fin lam)) (δu : ℝ) (z δz : EuclideanSpace ℝ (Fin k)) :
    axisScalingMapDeriv c d y z (δy, δu, δz) = (c • δy + (d * δu) • y, c⁻¹ • δz + (-d / c ^ 2 * δu) • z) := rfl

namespace LinearizationData

variable (L : Fr.LinearizationData) [SigmaCompactSpace M]

lemma middlePiece_eq (m : EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) :
    L.middlePiece m = L.alteredGradientSlabData.cutoffFlow (L.middlePieceTime m) (Fr.lowerSliceEmbedding (Fr.lowerSliceShear (L.modelFirstIntegrals m))) := rfl

end LinearizationData

end GradientSlabData.IsolatedCriticalPair.NormalFormData

end

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] {S : GradientSlabData (𝓡 (n + 1)) M} {b : ℝ} {p q : M}

namespace GradientSlabData.IsolatedCriticalPair.NormalFormData

variable {T : S.IsolatedCriticalPair p q b} {lam k : ℕ}

omit [T2Space M] in
def axisPoint (u : ℝ) : EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k) :=
  ((0 : EuclideanSpace ℝ (Fin lam)), u, (0 : EuclideanSpace ℝ (Fin k)))

omit [T2Space M] in
@[simp] lemma axisPoint_snd_fst (u : ℝ) : (axisPoint (lam := lam) (k := k) u).2.1 = u := rfl

end GradientSlabData.IsolatedCriticalPair.NormalFormData

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
