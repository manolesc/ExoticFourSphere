import MonopoleEquations.BubblingCompactness.DeformationConnectionSplitting
open scoped ContDiff Topology RealInnerProductSpace Quaternion
noncomputable section
namespace MonopoleEquations
namespace InfinitesimalUnitaryAction
variable {r s : ℕ}

theorem toGaugeAlgebra_mem_skewAdjoint (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ ∈ skewAdjoint (GaugeAmbientAlgebra r s) := by
  rw [skewAdjoint.mem_iff]
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra, imaginaryQuaternion]
  · apply Complex.ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra]

theorem exp_mem_unitary_of_mem_skewAdjoint (X : GaugeAmbientAlgebra r s) (h : X ∈ skewAdjoint (GaugeAmbientAlgebra r s)) :
    NormedSpace.exp X ∈ unitary (GaugeAmbientAlgebra r s) := by
  let _ : NormedAlgebra ℚ (GaugeAmbientAlgebra r s) := NormedAlgebra.restrictScalars ℚ ℝ (GaugeAmbientAlgebra r s)
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint h

theorem exists_unitary_curve_hasDerivAt_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : ∃ c : ℝ → GaugeAmbientAlgebra r s, (∀ t, c t ∈ unitary (GaugeAmbientAlgebra r s)) ∧ c 0 = 1 ∧
    HasDerivAt c (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) 0 := by
  refine ⟨fun t => NormedSpace.exp (t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ), fun t => exp_mem_unitary_of_mem_skewAdjoint _ ?_, by simp, ?_⟩
  · rw [← map_smul]; exact toGaugeAlgebra_mem_skewAdjoint _
  · have := hasDerivAt_exp_smul_const (𝕂 := ℝ) (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) (0 : ℝ)
    simpa using this

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem exists_curve_in_unitary_image_hasDerivAt (G : GaugeAmbientAlgebra r s → W →L[ℝ] W) (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (hs : ContDiff ℝ ∞ G)
    (h1 : G 1 = 1) (hd : ∀ ξ, fderiv ℝ G 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ρ ξ) (ξ : InfinitesimalGaugeAlgebra r s) :
    ∃ γ : ℝ → W →L[ℝ] W, (∀ t, ∃ g ∈ unitary (GaugeAmbientAlgebra r s), γ t = G g) ∧ γ 0 = 1 ∧
      HasDerivAt γ (ρ ξ) 0 := by
  obtain ⟨c, hc, hc0, hcd⟩ := exists_unitary_curve_hasDerivAt_toGaugeAlgebra ξ
  refine ⟨fun t => G (c t), fun t => ⟨c t, hc t, rfl⟩, by simp [hc0, h1], ?_⟩
  have hG : HasFDerivAt G (fderiv ℝ G 1) (c 0) := by
    rw [hc0]; exact (hs.differentiable (by simp)).differentiableAt.hasFDerivAt
  have := hG.comp_hasDerivAt (0 : ℝ) hcd
  rw [hd ξ] at this
  exact this

theorem comm_infinitesimal_of_comm_unitary (G : GaugeAmbientAlgebra r s → W →L[ℝ] W) (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (hs : ContDiff ℝ ∞ G)
    (h1 : G 1 = 1) (hd : ∀ ξ, fderiv ℝ G 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ρ ξ) (T : W →L[ℝ] W)
    (hT : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ u, T (G g u) = G g (T u)) (ξ : InfinitesimalGaugeAlgebra r s) (u : W) :
    T (ρ ξ u) = ρ ξ (T u) := by
  obtain ⟨γ, hγ, hγ0, hγd⟩ := exists_curve_in_unitary_image_hasDerivAt G ρ hs h1 hd ξ
  have e : (fun t => T (γ t u)) = fun t => γ t (T u) := by
    funext t; obtain ⟨g, hg, h⟩ := hγ t; rw [h]; exact hT g hg u
  have d1 : HasDerivAt (fun t => T (γ t u)) (T (ρ ξ u)) 0 := by
    have := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hγd.clm_apply (hasDerivAt_const (0 : ℝ) u))
    simpa [Function.comp_def] using this
  have d2 : HasDerivAt (fun t => γ t (T u)) (ρ ξ (T u)) 0 := by
    have := hγd.clm_apply (hasDerivAt_const (0 : ℝ) (T u))
    simpa using this
  rw [e] at d1
  exact d1.unique d2

theorem infinitesimal_apply_eq_zero_of_unitary_fixed (G : GaugeAmbientAlgebra r s → W →L[ℝ] W) (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (hs : ContDiff ℝ ∞ G)
    (h1 : G 1 = 1) (hd : ∀ ξ, fderiv ℝ G 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ρ ξ) (c : W)
    (hc : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), G g c = c) (ξ : InfinitesimalGaugeAlgebra r s) : ρ ξ c = 0 := by
  obtain ⟨γ, hγ, hγ0, hγd⟩ := exists_curve_in_unitary_image_hasDerivAt G ρ hs h1 hd ξ
  have e : (fun t => γ t c) = fun _ => c := by
    funext t; obtain ⟨g, hg, h⟩ := hγ t; rw [h]; exact hc g hg
  have d2 : HasDerivAt (fun t => γ t c) (ρ ξ c) 0 := by
    have := hγd.clm_apply (hasDerivAt_const (0 : ℝ) c)
    simpa using this
  rw [e] at d2
  exact d2.unique (hasDerivAt_const _ _)

theorem infinitesimal_bilinear_eq_add_of_equivariant (G : GaugeAmbientAlgebra r s → W →L[ℝ] W) (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (hs : ContDiff ℝ ∞ G)
    (h1 : G 1 = 1) (hd : ∀ ξ, fderiv ℝ G 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ρ ξ) (Q : W →L[ℝ] W →L[ℝ] W)
    (hQ : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ u v, Q (G g u) (G g v) = G g (Q u v)) (ξ : InfinitesimalGaugeAlgebra r s) (u v : W) :
    ρ ξ (Q u v) = Q (ρ ξ u) v + Q u (ρ ξ v) := by
  obtain ⟨γ, hγ, hγ0, hγd⟩ := exists_curve_in_unitary_image_hasDerivAt G ρ hs h1 hd ξ
  have e : (fun t => Q (γ t u) (γ t v)) = fun t => γ t (Q u v) := by
    funext t; obtain ⟨g, hg, h⟩ := hγ t; rw [h]; exact hQ g hg u v
  have du := hγd.clm_apply (hasDerivAt_const (0 : ℝ) u)
  have dv := hγd.clm_apply (hasDerivAt_const (0 : ℝ) v)
  have d1 := (Q.hasFDerivAt.comp_hasDerivAt (0 : ℝ) du).clm_apply dv
  have d2 := hγd.clm_apply (hasDerivAt_const (0 : ℝ) (Q u v))
  simp only [map_zero, add_zero] at d1 d2
  rw [Function.comp_def, e] at d1
  rw [d2.unique d1]
  simp [hγ0]

end InfinitesimalUnitaryAction
end MonopoleEquations
