import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
import MonopoleEquations.WeightedAnalysis.ExponentialCommutesWithLinearMaps
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace PlanarGaugeGroupExponential

variable {D : CouplingPath} {𝒮 : D.GaugeSliceSystem}

theorem mem_gaugeGroup_of_mem_closure_image (hM : D.IsConcreteRealization 𝒮) (m : ℕ) (E : ℂ → 𝒮.algebraScale.CompletedLevel m →L[ℝ] ModelFibreAlgebra) (c : 𝒮.algebraScale.CompletedLevel m →L[ℝ] ℝ)
    (hev : ∀ g, c (𝒮.algebraScale.toCompletedLevel m g) = scalarPart g ∧ ∀ z ∈ originComplement, E z (𝒮.algebraScale.toCompletedLevel m g) = fibreAlgebraFunction g z)
    (hmkg : ∀ g a p q, (FibreAlgebra.mk g a p q : ModelFibreAlgebra).gaugePart = g)
    (hcpt : IsCompact (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra '' (unitary (GaugeAmbientAlgebra 2 2) : Set (GaugeAmbientAlgebra 2 2))))
    (g : D.FibreAlgebraSectionSpace) (hg : 𝒮.algebraScale.toCompletedLevel m g ∈ closure (𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup)) : g ∈ 𝒮.gaugeGroup := by
  have tup_g : ∀ h, (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra h : ModelFibreAlgebra).gaugePart = h := fun h => hmkg _ _ _ _
  have h1 : IsClosed {y : 𝒮.algebraScale.CompletedLevel m | c y = 1} := isClosed_eq c.continuous continuous_const
  have h2 : IsClosed {y : 𝒮.algebraScale.CompletedLevel m | ∀ z ∈ originComplement, E z y ∈ bifundamentalDoubletFirstRep.gaugeToFibreAlgebra '' (unitary (GaugeAmbientAlgebra 2 2) : Set (GaugeAmbientAlgebra 2 2))} := by
    have : {y : 𝒮.algebraScale.CompletedLevel m | ∀ z ∈ originComplement, E z y ∈ bifundamentalDoubletFirstRep.gaugeToFibreAlgebra '' (unitary (GaugeAmbientAlgebra 2 2) : Set (GaugeAmbientAlgebra 2 2))} =
        ⋂ z ∈ originComplement, (E z) ⁻¹' (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra '' (unitary (GaugeAmbientAlgebra 2 2) : Set (GaugeAmbientAlgebra 2 2))) := by
      ext y; simp
    rw [this]
    exact isClosed_biInter fun z _ => hcpt.isClosed.preimage (E z).continuous
  have hS := h1.inter h2
  have hsub : 𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup ⊆ {y : 𝒮.algebraScale.CompletedLevel m | c y = 1} ∩
      {y : 𝒮.algebraScale.CompletedLevel m | ∀ z ∈ originComplement, E z y ∈ bifundamentalDoubletFirstRep.gaugeToFibreAlgebra '' (unitary (GaugeAmbientAlgebra 2 2) : Set (GaugeAmbientAlgebra 2 2))} := by
    rintro _ ⟨h, hh, rfl⟩
    have hc := (hM.mem_gaugeGroup_iff h).1 hh
    refine ⟨(hev h).1.trans hc.1, fun z hz => ?_⟩
    rw [(hev h).2 z hz, (hc.2 z hz).2]
    exact ⟨_, (hc.2 z hz).1, rfl⟩
  have hcl := (hS.closure_subset_iff.2 hsub) hg
  refine (hM.mem_gaugeGroup_iff g).2 ⟨(hev g).1.symm.trans hcl.1, fun z hz => ?_⟩
  obtain ⟨u, hu, he⟩ := hcl.2 z hz
  rw [(hev g).2 z hz] at he
  have hG : gaugeTransformation g z = u := by unfold gaugeTransformation; rw [← he, tup_g]
  rw [hG, ← he]
  exact ⟨hu, rfl⟩

theorem bilinearExtension_toCompletedLevel (hE : ContinuousExtensionProperties) (k : ℕ) (hb : 𝒮.algebraScale.IsBoundedBilinear 𝒮.algebraScale 𝒮.algebraScale k k k 𝒮.mul) (a u : D.FibreAlgebraSectionSpace) :
    𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale k k k 𝒮.mul (𝒮.algebraScale.toCompletedLevel k a) (𝒮.algebraScale.toCompletedLevel k u) = 𝒮.algebraScale.toCompletedLevel k (𝒮.mul a u) :=
  ((hE _ 𝒮.algebraScale _ 𝒮.algebraScale k k).2.2.2.2.2.2.2.2.2.2.2 _ 𝒮.algebraScale k).2.1 _ hb a u

theorem inclusion_toCompletedLevel (hE : ContinuousExtensionProperties) (k m : ℕ) (hk : m ≤ k) (u : D.FibreAlgebraSectionSpace) :
    𝒮.algebraScale.inclusion k m (𝒮.algebraScale.toCompletedLevel k u) = 𝒮.algebraScale.toCompletedLevel m u :=
  ((hE _ 𝒮.algebraScale _ 𝒮.algebraScale k m).2.2.2.2.2.1 hk).1 u

theorem inclusion_bilinearExtension_toCompletedLevel_comm (hE : ContinuousExtensionProperties) (k m : ℕ) (hk : m ≤ k) (a : D.FibreAlgebraSectionSpace) (hb : 𝒮.algebraScale.IsBoundedBilinear 𝒮.algebraScale 𝒮.algebraScale k k k 𝒮.mul)
    (hb' : 𝒮.algebraScale.IsBoundedBilinear 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul) (u : D.FibreAlgebraSectionSpace) :
    (𝒮.algebraScale.inclusion k m ∘L 𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale k k k 𝒮.mul (𝒮.algebraScale.toCompletedLevel k a)) (𝒮.algebraScale.toCompletedLevel k u) =
      (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul (𝒮.algebraScale.toCompletedLevel m a) ∘L 𝒮.algebraScale.inclusion k m) (𝒮.algebraScale.toCompletedLevel k u) :=
  (congrArg (𝒮.algebraScale.inclusion k m) (bilinearExtension_toCompletedLevel hE k hb a u)).trans ((inclusion_toCompletedLevel hE k m hk _).trans
    ((bilinearExtension_toCompletedLevel hE m hb' a u).symm.trans (congrArg (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul (𝒮.algebraScale.toCompletedLevel m a))
      (inclusion_toCompletedLevel hE k m hk u).symm)))

theorem inclusion_expCompletedLevel_toCompletedLevel (hE : ContinuousExtensionProperties) (hA : 𝒮.algebraScale.IsTameBilinear 𝒮.algebraScale 𝒮.algebraScale 𝒮.mul) (k m : ℕ) (hm : 7 ≤ m) (hk : m ≤ k)
    (a : D.FibreAlgebraSectionSpace) : 𝒮.algebraScale.inclusion k m (𝒮.expCompletedLevel k (𝒮.algebraScale.toCompletedLevel k a)) = 𝒮.expCompletedLevel m (𝒮.algebraScale.toCompletedLevel m a) := by
  have hbk := (hA k k (hm.trans hk) le_rfl).1
  have hbm := (hA m m hm le_rfl).1
  have h := continuousLinearMap_ext_of_denseRange (𝒮.algebraScale.toCompletedLevel k) ((hE _ 𝒮.algebraScale _ 𝒮.algebraScale k k).2.2.1)
    (𝒮.algebraScale.inclusion k m ∘L 𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale k k k 𝒮.mul (𝒮.algebraScale.toCompletedLevel k a))
    (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul (𝒮.algebraScale.toCompletedLevel m a) ∘L 𝒮.algebraScale.inclusion k m) (inclusion_bilinearExtension_toCompletedLevel_comm hE k m hk a hbk hbm)
  have key : ∀ y, 𝒮.algebraScale.inclusion k m (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale k k k 𝒮.mul (𝒮.algebraScale.toCompletedLevel k a) y) =
      𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul (𝒮.algebraScale.toCompletedLevel m a) (𝒮.algebraScale.inclusion k m y) :=
    fun y => congrArg (fun T : 𝒮.algebraScale.CompletedLevel k →L[ℝ] 𝒮.algebraScale.CompletedLevel m => T y) h
  exact (apply_exp_apply_eq_exp_apply _ _ _ key _).trans
    (congrArg (fun y => NormedSpace.exp (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul (𝒮.algebraScale.toCompletedLevel m a)) y)
      (inclusion_toCompletedLevel hE k m hk 𝒮.one))

end PlanarGaugeGroupExponential
end MonopoleEquations
