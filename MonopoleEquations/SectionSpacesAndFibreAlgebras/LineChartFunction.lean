import MonopoleEquations.SectionSpacesAndFibreAlgebras.DifferenceQuotientConvergence
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreMapFamilyDerivatives

open scoped Topology ContDiff RealInnerProductSpace Manifold
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace SuperpositionOperatorSmoothness

theorem jetNorm_congr_of_eqOn {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {K U : Set RealFourSpace} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (k : ℕ) {f g : RealFourSpace → Z} (h : ∀ x ∈ U, f x = g x) :
    integralJetNormSq K k f = integralJetNormSq K k g := by
  unfold integralJetNormSq
  refine MeasureTheory.setIntegral_congr_fun hK.isClosed.measurableSet fun x hx => ?_
  unfold jetNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  have hev : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (hU.mem_nhds (hKU hx)) fun y hy => h y hy
  rw [(hev.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {n : ℝ → 𝒜.LocalFamily (W → W')}

def lineChartFunction (n : ℝ → 𝒜.LocalFamily (W → W')) (a : Fin 𝒜.numCharts) (t τ : ℝ) (u v : 𝒜.LocalFamily W) (p : ℝ × RealFourSpace) : W' :=
  n (t + p.1 * τ) a p.2 (u a p.2 + p.1 • v a p.2)

theorem contDiffOn_lineChartFunction (hn : κ.IsSmoothFibreMapFamily κ' n) (a : Fin 𝒜.numCharts) (t τ : ℝ) (u v : 𝒜.LocalFamily W)
    (hu : ContDiffOn ℝ ∞ (u a) (𝒜.chartTarget a)) (hv : ContDiffOn ℝ ∞ (v a) (𝒜.chartTarget a)) :
    ContDiffOn ℝ ∞ (lineChartFunction n a t τ u v) (univ ×ˢ 𝒜.chartTarget a) := by
  have hm : MapsTo (fun p : ℝ × RealFourSpace => p.2) (univ ×ˢ 𝒜.chartTarget a) (𝒜.chartTarget a) := fun p hp => hp.2
  have hγ : ContDiffOn ℝ ∞ (fun p : ℝ × RealFourSpace => (t + p.1 * τ, p.2, u a p.2 + p.1 • v a p.2))
      (univ ×ˢ 𝒜.chartTarget a) :=
    (contDiffOn_const.add (contDiffOn_fst.mul contDiffOn_const)).prodMk
      (contDiffOn_snd.prodMk ((hu.comp contDiffOn_snd hm).add
        (contDiffOn_fst.smul (hv.comp contDiffOn_snd hm))))
  exact (hn.contDiffOn a).comp hγ fun p hp => ⟨mem_univ _, hp.2, mem_univ _⟩

theorem partialDeriv_lineChartFunction_zero (hn : κ.IsSmoothFibreMapFamily κ' n) (a : Fin 𝒜.numCharts) (t τ : ℝ) (u v : 𝒜.LocalFamily W)
    (hu : ContDiffOn ℝ ∞ (u a) (𝒜.chartTarget a)) (hv : ContDiffOn ℝ ∞ (v a) (𝒜.chartTarget a)) {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget a) :
    partialDerivTime (lineChartFunction n a t τ u v) (0, x) = τ • timeDerivFamily n t a x (u a x) + fderiv ℝ (n t a x) (u a x) (v a x) := by
  have h1 := hasDerivAt_timeDeriv (𝒜.chart a).open_target (contDiffOn_lineChartFunction hn a t τ u v hu hv) hx 0
  have hγ : HasDerivAt (fun r : ℝ => (t + r * τ, x, u a x + r • v a x)) (τ, (0 : RealFourSpace), v a x) 0 := by
    have e1 : HasDerivAt (fun r : ℝ => t + r * τ) τ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const τ).const_add t
    have e2 : HasDerivAt (fun r : ℝ => u a x + r • v a x) (v a x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v a x)).const_add (u a x)
    exact e1.prodMk ((hasDerivAt_const (0 : ℝ) x).prodMk e2)
  have h2 := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (t + r * τ, x, u a x + r • v a x)) (0 : ℝ)
    (hasFDerivAt_uncurriedFibreMap hn (z := (t + (0 : ℝ) * τ, x, u a x + (0 : ℝ) • v a x)) hx) hγ
  have h3 := h1.unique h2
  rw [h3, fderiv_uncurriedFibreMap_apply_eq_timeDeriv_add hn hx]
  simp

end SuperpositionOperatorSmoothness
end MonopoleEquations
