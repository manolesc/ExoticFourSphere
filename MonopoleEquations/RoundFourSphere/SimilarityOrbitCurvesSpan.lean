import MonopoleEquations.RoundFourSphere.SimilarityOrbitSmoothCurves
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SimilarityOrbitCurves

theorem eq_top_of_smul_single_mem_prod (K : Submodule ℝ (RealFourSpace × ℝ))
    (h1 : ∀ i : Fin 4, ∃ a : ℝ, a ≠ 0 ∧ (a • EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) ∈ K)
    (h2 : ∃ b : ℝ, b ≠ 0 ∧ ((0 : RealFourSpace), b) ∈ K) : K = ⊤ := by
  have he : ∀ i : Fin 4, (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) ∈ K := by
    intro i
    obtain ⟨a, ha, h⟩ := h1 i
    have := K.smul_mem a⁻¹ h
    simpa [smul_smul, ha] using this
  have h0 : ((0 : RealFourSpace), (1 : ℝ)) ∈ K := by
    obtain ⟨b, hb, h⟩ := h2
    have := K.smul_mem b⁻¹ h
    simpa [hb] using this
  rw [eq_top_iff]
  rintro ⟨x, t⟩ -
  have : (x, t) = ∑ i, x i • (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) + t • ((0 : RealFourSpace), (1 : ℝ)) := by
    ext j
    · simp [Prod.fst_sum, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [this]
  exact K.add_mem (K.sum_mem fun i _ => K.smul_mem _ (he i)) (K.smul_mem _ h0)

theorem eq_top_of_smul_single_mem_prod_prod (K : Submodule ℝ ((RealFourSpace × ℝ) × ℝ))
    (h1 : ∀ i : Fin 4, ∃ a d : ℝ, a ≠ 0 ∧ ((a • EuclideanSpace.single i (1 : ℝ), (0 : ℝ)), d) ∈ K)
    (h2 : ∃ b d : ℝ, b ≠ 0 ∧ (((0 : RealFourSpace), b), d) ∈ K)
    (h3 : ∃ D : ℝ, D ≠ 0 ∧ (((0 : RealFourSpace), (0 : ℝ)), D) ∈ K) : K = ⊤ := by
  have h0 : (((0 : RealFourSpace), (0 : ℝ)), (1 : ℝ)) ∈ K := by
    obtain ⟨D, hD, h⟩ := h3
    have := K.smul_mem D⁻¹ h
    simpa [hD] using this
  have hK : K.comap (LinearMap.inl ℝ (RealFourSpace × ℝ) ℝ) = ⊤ := by
    apply eq_top_of_smul_single_mem_prod
    · intro i
      obtain ⟨a, d, ha, h⟩ := h1 i
      refine ⟨a, ha, ?_⟩
      have := K.sub_mem h (K.smul_mem d h0)
      simpa using this
    · obtain ⟨b, d, hb, h⟩ := h2
      refine ⟨b, hb, ?_⟩
      have := K.sub_mem h (K.smul_mem d h0)
      simpa using this
  rw [eq_top_iff]
  rintro ⟨y, t⟩ -
  have hy : y ∈ K.comap (LinearMap.inl ℝ (RealFourSpace × ℝ) ℝ) := hK ▸ Submodule.mem_top
  have : (y, t) = LinearMap.inl ℝ (RealFourSpace × ℝ) ℝ y + t • (((0 : RealFourSpace), (0 : ℝ)), (1 : ℝ)) := by
    ext <;> simp
  rw [this]
  exact K.add_mem hy (K.smul_mem _ h0)

end SimilarityOrbitCurves
end MonopoleEquations

namespace MonopoleEquations
open SimilarityOrbitCurves

theorem centreFieldStrengthCurvesSpan_holds [Fact SimilarityPullbackCurves] [Fact EnergyDensityProperties] [Fact FramingAtInfinityProperties] [Fact SimilarityPullbackLaws] : CentreFieldStrengthCurvesSpan := by
  intro r s v hv hm hc
  have hm0 : v.energy ≠ 0 := hm.ne'
  refine ⟨?_, ?_⟩
  · apply eq_top_of_smul_single_mem_prod
    · intro i
      obtain ⟨δ, hδ, w, hw, hd, -⟩ := exists_isSmoothCurve_translation hv hc i
      exact ⟨-v.energy * δ, by simp [hm0, hδ], Submodule.subset_span ⟨w, hw, hd⟩⟩
    · obtain ⟨δ, hδ, w, hw, hd, -⟩ := exists_isSmoothCurve_dilation hv hc
      exact ⟨-2 * v.energy * δ, by simp [hm0, hδ], Submodule.subset_span ⟨w, hw, hd⟩⟩
  · intro ρ a α hρ hrot
    have hp : (EuclideanSpace.single 0 (ρ : ℝ) : RealFourSpace) ≠ 0 := by
      intro h
      have := congrArg (fun x : RealFourSpace => x 0) h
      simp at this
      exact hρ.ne' (by exact_mod_cast this)
    apply eq_top_of_smul_single_mem_prod_prod
    · intro i
      obtain ⟨δ, hδ, w, hw, hd, hf⟩ := exists_isSmoothCurve_translation hv hc i
      exact ⟨-v.energy * δ, deriv (fun t => (w t).framedAntiSelfDualFieldStrength (EuclideanSpace.single 0 (ρ : ℝ)) a α) 0,
        by simp [hm0, hδ], Submodule.subset_span ⟨w, hw, hd.prodMk (hf _ hp a α).hasDerivAt⟩⟩
    · obtain ⟨δ, hδ, w, hw, hd, hf⟩ := exists_isSmoothCurve_dilation hv hc
      exact ⟨-2 * v.energy * δ, deriv (fun t => (w t).framedAntiSelfDualFieldStrength (EuclideanSpace.single 0 (ρ : ℝ)) a α) 0,
        by simp [hm0, hδ], Submodule.subset_span ⟨w, hw, hd.prodMk (hf _ hp a α).hasDerivAt⟩⟩
    · obtain ⟨b, hb⟩ := hrot
      obtain ⟨η, hη, w, hw, hd, hf⟩ := exists_isSmoothCurve_rotation hv hc b
      set g : ℝ → ℝ := fun σ => v.framedAntiSelfDualFieldStrength (leftRightMulCLM (NormedSpace.exp (σ • imaginaryUnits b)) 1
        (EuclideanSpace.single 0 (ρ : ℝ))) a α with hg
      have hg0 : HasDerivAt g (deriv g 0) (η * Real.sin 0) := by
        simpa using (differentiableAt_of_deriv_ne_zero hb).hasDerivAt
      have hs : HasDerivAt (fun t => η * Real.sin t) (η * Real.cos 0) 0 :=
        (Real.hasDerivAt_sin 0).const_mul η
      have he : (fun t => (w t).framedAntiSelfDualFieldStrength (EuclideanSpace.single 0 (ρ : ℝ)) a α) =
          g ∘ fun t => η * Real.sin t := by
        funext t
        simp only [Function.comp, hg, hf _ hp a t]
      have hF : HasDerivAt (fun t => (w t).framedAntiSelfDualFieldStrength (EuclideanSpace.single 0 (ρ : ℝ)) a α)
          (deriv g 0 * (η * Real.cos 0)) 0 := by
        rw [he]; exact hg0.comp 0 hs
      exact ⟨deriv g 0 * (η * Real.cos 0), by simp [hη, hb],
        Submodule.subset_span ⟨w, hw, hd.prodMk hF⟩⟩

instance instFactCentreFieldStrengthCurvesSpan [Fact SimilarityPullbackCurves] [Fact EnergyDensityProperties] [Fact FramingAtInfinityProperties]
    [Fact SimilarityPullbackLaws] : Fact CentreFieldStrengthCurvesSpan := ⟨centreFieldStrengthCurvesSpan_holds⟩

end MonopoleEquations
