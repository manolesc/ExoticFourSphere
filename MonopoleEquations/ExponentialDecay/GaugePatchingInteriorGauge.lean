import MonopoleEquations.ExponentialDecay.GaugePatchingRadialCutoff
open scoped Quaternion Topology ContDiff
open Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusGaugePatching
open PlanarFieldEquations

theorem mem_puncturedPlane_iff {z : ℂ} : z ∈ puncturedPlane ↔ z ≠ 0 := Set.mem_compl_singleton_iff

theorem IsEquivariantGaugeOn.mono {U V : Set ℂ} {g : ℂ → GaugeAmbientAlgebra 2 2} (h : IsNegationEquivariantOn U g) (hVU : V ⊆ U) : IsNegationEquivariantOn V g :=
  fun z hz => h z (hVU hz)

def starLinearMap : GaugeAmbientAlgebra 2 2 →ₗ[ℝ] GaugeAmbientAlgebra 2 2 where
  toFun := star
  map_add' := star_add
  map_smul' c x := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp
    · simp

theorem contDiffOn_star {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f : E → GaugeAmbientAlgebra 2 2}
    (h : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun z => star (f z)) s :=
  (LinearMap.toContinuousLinearMap starLinearMap).contDiff.comp_contDiffOn h

theorem exists_interior_gauge_eq_one_near_zero_and_transition [Fact GaugeExtensionByCutoff] (R : ℝ) (hR : 1 ≤ R) (gi go : ℂ → GaugeAmbientAlgebra 2 2)
    (hgi : IsSmoothUnitaryGauge (puncturedPlane ∩ ball 0 (R + 2)) gi) (hgie : IsNegationEquivariantOn (puncturedPlane ∩ ball 0 (R + 2)) gi)
    (hgit : Tendsto gi (𝓝[≠] 0) (𝓝 1)) (hgo : IsSmoothUnitaryGauge (openExterior R) go) (hgoe : IsNegationEquivariantOn (openExterior R) go)
    (hgot : Tendsto go (cocompact ℂ) (𝓝 1)) :
    ∃ ρ > 0, ρ < 1 / 2 ∧ ∃ kN : ℂ → GaugeAmbientAlgebra 2 2, IsSmoothUnitaryGauge (ball 0 (R + 2)) kN ∧ IsNegationEquivariantOn (ball 0 (R + 2)) kN ∧
      (∀ z : ℂ, ‖z‖ ≤ ρ → kN z = 1) ∧ ∀ z ∈ closedExterior (R + 1 / 2) ∩ ball 0 (R + 2), kN z = go z * star (gi z) := by
  obtain ⟨Go, hGo, hGoe, hGo1, hGo2⟩ := (Fact.out : GaugeExtensionByCutoff).1 R go (by linarith) hgo hgoe hgot
  have hsub : puncturedPlane ∩ ball 0 1 ⊆ puncturedPlane ∩ ball 0 (R + 2) := inter_subset_inter_right _ (ball_subset_ball (by linarith))
  obtain ⟨ρ, hρ, Gi, hρ1, hGi, hGie, hGi1, hGi2⟩ :=
    (Fact.out : GaugeExtensionByCutoff).2 1 gi one_pos (IsGaugeTransformOn.mono hgi hsub) (IsEquivariantGaugeOn.mono hgie hsub) hgit
  have hρ2 : ρ < 1 / 2 := by linarith
  let kN : ℂ → GaugeAmbientAlgebra 2 2 := fun z => if ‖z‖ ≤ ρ then 1 else Go z * Gi z * star (gi z)
  have hform : ∀ z ∈ puncturedPlane ∩ ball 0 (R + 2), kN z = Go z * Gi z * star (gi z) := by
    intro z hz
    by_cases hzr : ‖z‖ ≤ ρ
    · simp only [kN, if_pos hzr]
      rw [hGo2 z (by linarith), one_mul, hGi1 z hz.1 hzr, Unitary.mul_star_self_of_mem (hgi.mem_unitary z hz)]
    · simp only [kN, if_neg hzr]
  refine ⟨ρ, hρ, hρ2, kN, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro x hx
    by_cases hx0 : x = 0
    · refine ⟨ball 0 ρ, isOpen_ball, by simp [hx0, hρ], ?_⟩
      refine (contDiffOn_const (c := (1 : GaugeAmbientAlgebra 2 2))).congr fun z hz => ?_
      have : ‖z‖ ≤ ρ := by have := hz.2; rw [mem_ball, dist_zero_right] at this; linarith
      simp only [kN, if_pos this]
    · refine ⟨puncturedPlane, isOpen_compl_singleton, mem_puncturedPlane_iff.2 hx0, ?_⟩
      have hgs : ContDiffOn ℝ ∞ gi (ball 0 (R + 2) ∩ puncturedPlane) := hgi.contDiffOn.mono (fun z hz => ⟨hz.2, hz.1⟩)
      have hs : ContDiffOn ℝ ∞ (fun z => Go z * Gi z * star (gi z)) (ball 0 (R + 2) ∩ puncturedPlane) :=
        ((hGo.contDiffOn.mono (subset_univ _)).mul (hGi.contDiffOn.mono inter_subset_right)).mul (contDiffOn_star hgs)
      exact hs.congr fun z hz => hform z ⟨hz.2, hz.1⟩
  · intro z hz
    by_cases hz0 : z = 0
    · have : ‖z‖ ≤ ρ := by rw [hz0, norm_zero]; exact hρ.le
      simp only [kN, if_pos this]; exact one_mem _
    · have hzO : z ∈ puncturedPlane ∩ ball 0 (R + 2) := ⟨mem_puncturedPlane_iff.2 hz0, hz⟩
      rw [hform z hzO]
      exact mul_mem (mul_mem (hGo.mem_unitary z (mem_univ _)) (hGi.mem_unitary z hzO.1)) (Unitary.star_mem (hgi.mem_unitary z hzO))
  · intro z hz
    have hz' : -z ∈ ball 0 (R + 2) := by simpa using hz
    by_cases hzr : ‖z‖ ≤ ρ
    · have hzr' : ‖-z‖ ≤ ρ := by rwa [norm_neg]
      simp only [kN, if_pos hzr, if_pos hzr', one_mul, mul_one]
    · have hz0 : z ≠ 0 := by rintro rfl; simp at hzr; linarith
      have hzO : z ∈ puncturedPlane ∩ ball 0 (R + 2) := ⟨mem_puncturedPlane_iff.2 hz0, hz⟩
      have hzO' : -z ∈ puncturedPlane ∩ ball 0 (R + 2) := ⟨mem_puncturedPlane_iff.2 (neg_ne_zero.2 hz0), hz'⟩
      rw [hform z hzO, hform (-z) hzO']
      exact mul_mul_imaginaryUnitGauge_eq (mul_mul_imaginaryUnitGauge_eq (hGoe z (mem_univ _)) (hGie z hzO.1))
        (star_mul_imaginaryUnitGauge_eq (hgi.mem_unitary z hzO) (hgi.mem_unitary (-z) hzO') (hgie z hzO))
  · intro z hz; simp only [kN, if_pos hz]
  · intro z hz
    have hzr : ¬ ‖z‖ ≤ ρ := by have := hz.1.out; push Not; linarith
    simp only [kN, if_neg hzr]
    rw [hGi2 z (show 2 * ρ ≤ ‖z‖ by have := hz.1.out; linarith), mul_one, hGo1 z hz.1]

end AnnulusGaugePatching
end MonopoleEquations
