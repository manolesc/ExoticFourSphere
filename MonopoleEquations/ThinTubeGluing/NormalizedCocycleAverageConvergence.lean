import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.BubblingCompactness.FactorwiseNormalization
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
import MonopoleEquations.BubblingCompactness.UltrafilterSmoothLimit
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundComp
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ThinTubeGluing.ScrewCocycleTripleProduct
open scoped ContDiff Topology Quaternion
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace ScrewMotionCocycle

section
variable [Fact CoverCoordinateDeckProperties] [Fact FactorwiseNormalizeIsSmoothRetraction]

theorem complexCoord_add_single_one (x : RealFourSpace) (s : ℝ) : planeComplexCoord (x + EuclideanSpace.single 1 s) = planeComplexCoord x := by
  apply Complex.ext <;> simp [planeComplexCoord, EuclideanSpace.single_apply]

theorem apply_screwMotion_eq_apply_add_screwShift {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {c : RealFourSpace → FieldSpace} {G a : RealFourSpace → GaugeAmbientAlgebra 2 2}
    (hN : IsPeriodicNormalForm L ρ h c G a) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    a (L.screwMotion x) = a (x + EuclideanSpace.single 1 L.screwShift) := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have hxv : x + EuclideanSpace.single 1 L.screwShift ∈ tube ρ := by
    show threeHalvesRadius _ < ρ
    simp only [threeHalvesRadius, complexCoord_add_single_one]; exact hx
  rw [hN.transition_eq_ofCoords_zero (L.screwMotion x) (deckTransform_mem_tube L 1 0 hx), hN.transition_eq_ofCoords_zero _ hxv]
  congr 1
  simp only [DeckLattice.screwMotion, DeckLattice.deckTransform, (h7 _ _ _).2.1, (h7 _ _ _).2.2]
  simp [EuclideanSpace.single_apply]

theorem tendstoSmoothLocally_normalizedCocycleAverage_one {ι : Type} {l : Ultrafilter ι} {L : ι → DeckLattice} {ρ : ι → ℝ} {hh : ι → GaugeAmbientAlgebra 2 2}
    {c : ι → RealFourSpace → FieldSpace} {G a : ι → RealFourSpace → GaugeAmbientAlgebra 2 2} {k : ℂ → GaugeAmbientAlgebra 2 2} {h' b0 : GaugeAmbientAlgebra 2 2} {J : ℝ}
    (hk : IsSmoothUnitaryGauge univ k) (hb0u : b0 ∈ unitary (GaugeAmbientAlgebra 2 2)) (hb : ∀ u, star (k u) * h' * k (cubeRootOfUnity * u) = b0)
    (ha : TendstoSmoothLocally (l : Filter ι) univ a fun _ => h')
    (hmesh : ∀ θ > 0, ∀ᶠ n in (l : Filter ι), (L n).mesh ≤ θ)
    (hE : ∀ᶠ n in (l : Filter ι), IsPeriodicNormalForm (L n) (ρ n) (hh n) (c n) (G n) (a n) ∧ J ≤ ρ n) :
    TendstoSmoothLocally (l : Filter ι) (tube J) (fun n => normalizedCocycleAverage k b0 (L n) (a n)) (fun _ => 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hTT, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  obtain ⟨-, -, hnbo, hnrm, -, -, -⟩ := (Fact.out : FactorwiseNormalizeIsSmoothRetraction) 2 2
  have hnu := (((Fact.out : FactorwiseNormalizeIsSmoothRetraction) 2 2).2.1 1 (one_mem _)).2.1
  have hTo : IsOpen (tube J) := (hTT J).1
  have hv : Tendsto (fun n => EuclideanSpace.single (1 : Fin 4) (L n).screwShift) (l : Filter ι) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hmesh (ε / 2) (by positivity)] with n hn
    rw [dist_zero_right, EuclideanSpace.norm_single, Real.norm_eq_abs]
    exact lt_of_le_of_lt ((le_max_left _ _).trans hn) (by linarith)
  have hsh := tendstoSmoothLocally_comp_add_of_tendsto_zero ha hv
  have hF1 := tendstoSmoothLocally_const (l := l) isOpen_univ (starCLM.contDiff.comp (contDiff_comp_complexCoord hk)).contDiffOn
  have hF2 := tendstoSmoothLocally_const (l := l) isOpen_univ (contDiff_comp_cubeRootOfUnity_mul_complexCoord hk).contDiffOn
  have hF3 := tendstoSmoothLocally_const (l := l) isOpen_univ (starCLM.contDiff.comp (contDiff_comp_cubeRootOfUnity_mul_complexCoord hk)).contDiffOn
  have hk4 : ContDiff ℝ ∞ (fun x : RealFourSpace => k (cubeRootOfUnity * (cubeRootOfUnity * planeComplexCoord x))) :=
    (contDiff_of_isSmoothUnitaryGauge hk).comp (contDiff_const.mul (contDiff_const.mul contDiff_complexCoord))
  have hF4 := tendstoSmoothLocally_const (l := l) isOpen_univ hk4.contDiffOn
  have hA1 : TendstoSmoothLocally (l : Filter ι) univ (fun n x => screwCocycle k (a n) x) (fun _ => b0) :=
    ((hF1.bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)) ha).bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)) hF2).congr_of_forall_eq
      (fun n x => by simp [screwCocycle, starA_eq_star]) (fun x => by simp [starA_eq_star, hb])
  have hQ : TendstoSmoothLocally (l : Filter ι) univ
      (fun n x => star (k (cubeRootOfUnity * planeComplexCoord x)) * a n (x + EuclideanSpace.single 1 (L n).screwShift) * k (cubeRootOfUnity * (cubeRootOfUnity * planeComplexCoord x)))
      (fun _ => b0) :=
    ((hF3.bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)) hsh).bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)) hF4).congr_of_forall_eq
      (fun n x => by simp [starA_eq_star]) (fun x => by simp [starA_eq_star, hb])
  have hA1' := tendstoSmoothLocally_mono hA1 (subset_univ _) hTo
  have hQ' := tendstoSmoothLocally_mono hQ (subset_univ _) hTo
  have hs1 := (TendstoSmoothLocally.const (l := l) hTo (1 : GaugeAmbientAlgebra 2 2)).add
    (hA1'.bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)) (TendstoSmoothLocally.const hTo (star b0)))
  have hs2 := hs1.add ((hA1'.bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)) hQ').bilinear
    (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)) (TendstoSmoothLocally.const hTo (star b0 * star b0)))
  have hR := hs2.continuousLinearMap ((3 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (GaugeAmbientAlgebra 2 2))
  have hKt : TendstoSmoothLocally (l : Filter ι) (tube J) (fun n => cocycleAverage k b0 (L n) (a n)) (fun _ => 1) := by
    refine tendstoSmoothLocally_congr hR ?_ ?_
    · filter_upwards [hE] with n hn x hx
      have hxρ : x ∈ tube (ρ n) := tube_mono hn.2 hx
      simp only [cocycleAverage, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.mul_apply']
      rw [← apply_screwMotion_eq_apply_add_screwShift hn.1 hxρ]
      congr 4
      simp only [screwCocycle, complexCoord_screwMotion]
    · intro x _
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.mul_apply']
      have hbs : b0 * star b0 = 1 := Unitary.mul_star_self_of_mem hb0u
      rw [hbs, show b0 * b0 * (star b0 * star b0) = 1 by
        rw [mul_assoc, ← mul_assoc b0 (star b0), hbs, one_mul, hbs]]
      module
  have hN := hKt.comp_contDiffOn (hnbo 1) hnrm (fun _ _ => ⟨1, one_mem _, by simp⟩)
  exact hN.congr_of_forall_eq (fun n x => rfl) (fun x => hnu)
end

end ScrewMotionCocycle
end MonopoleEquations
