import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.BubblingCompactness.FactorwiseNormalization
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
import MonopoleEquations.BubblingCompactness.UltrafilterSmoothLimit
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundComp
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped ContDiff Topology Quaternion
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace ScrewMotionCocycle

def starCLM : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c x => by
      refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
      · ext <;> simp
      · apply Complex.ext <;> simp }

theorem starA_eq_star (a : GaugeAmbientAlgebra 2 2) : starCLM a = star a := rfl

variable {ι : Type} {l : Ultrafilter ι}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem tendstoSmoothLocally_const {U : Set RealFourSpace} (hU : IsOpen U) {φ : RealFourSpace → W} (hφ : ContDiffOn ℝ ∞ φ U) :
    TendstoSmoothLocally (l : Filter ι) U (fun _ => φ) φ := by
  refine SmoothLocalConvergenceGaugeFields.tendstoSmoothLocally_of_tendsto hU (fun x hx k => ?_) (fun x _ => tendsto_const_nhds)
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  refine ⟨r / 2, by positivity, ?_⟩
  exact ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace W W (l : Filter ι) (fun _ => ball x (r / 2)) k (fun _ => φ)).2.2 U
    (closedBall x (r / 2)) φ hU (isCompact_closedBall x _)
    ((closedBall_subset_ball (by linarith)).trans hrU) hφ
    (Eventually.of_forall fun _ => ⟨isOpen_ball, ball_subset_closedBall⟩)

theorem tendstoSmoothLocally_mono {U U' : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally (l : Filter ι) U f g)
    (hU' : U' ⊆ U) (ho : IsOpen U') : TendstoSmoothLocally (l : Filter ι) U' f g :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f g).1 l h).2.2.2.2 U' hU' ho

theorem tendstoSmoothLocally_congr {U : Set RealFourSpace} {f f' : ι → RealFourSpace → W} {g g' : RealFourSpace → W} (h : TendstoSmoothLocally (l : Filter ι) U f g)
    (hf : ∀ᶠ n in (l : Filter ι), EqOn (f n) (f' n) U) (hg : EqOn g g' U) :
    TendstoSmoothLocally (l : Filter ι) U f' g' := by
  refine ⟨h.isOpen, h.contDiffOn.congr (fun x hx => (hg hx).symm), fun x hx k => ?_⟩
  obtain ⟨ρ, hρ, hc⟩ := h.tendsto_iteratedFDeriv x hx k
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 h.isOpen x hx
  refine ⟨min ρ r, lt_min hρ hr, fun ε hε => ?_⟩
  filter_upwards [hc ε hε, hf] with n hn he
  have hsub : ball x (min ρ r) ⊆ ball x ρ := ball_subset_ball (min_le_left _ _)
  have hsubU : ball x (min ρ r) ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hrU
  refine ⟨(hn.1.mono hsub).congr (fun y hy => (he (hsubU hy)).symm), fun j hj y hy => ?_⟩
  have e1 : iteratedFDeriv ℝ j (f' n) y = iteratedFDeriv ℝ j (f n) y := by
    have : f' n =ᶠ[𝓝 y] f n := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)
      (fun z hz => (he (hsubU hz)).symm)
    exact (this.iteratedFDeriv ℝ j).eq_of_nhds
  have e2 : iteratedFDeriv ℝ j g' y = iteratedFDeriv ℝ j g y := by
    have : g' =ᶠ[𝓝 y] g := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)
      (fun z hz => (hg (hsubU hz)).symm)
    exact (this.iteratedFDeriv ℝ j).eq_of_nhds
  rw [e1, e2]; exact hn.2 j hj y (hsub hy)

theorem tendstoSmoothLocally_comp_add_of_tendsto_zero {f : ι → RealFourSpace → W} {c : W} (h : TendstoSmoothLocally (l : Filter ι) univ f (fun _ => c))
    {v : ι → RealFourSpace} (hv : Tendsto v (l : Filter ι) (𝓝 0)) :
    TendstoSmoothLocally (l : Filter ι) univ (fun n x => f n (x + v n)) (fun _ => c) := by
  refine ⟨isOpen_univ, contDiffOn_const, fun x _ k => ?_⟩
  obtain ⟨ρ, hρ, hc⟩ := h.tendsto_iteratedFDeriv x (mem_univ x) k
  refine ⟨ρ / 2, by positivity, fun ε hε => ?_⟩
  have hv' : ∀ᶠ n in (l : Filter ι), ‖v n‖ < ρ / 2 := by
    have := (Metric.tendsto_nhds.1 hv) (ρ / 2) (by positivity)
    simpa [dist_eq_norm] using this
  filter_upwards [hc ε hε, hv'] with n hn hvn
  have hmap : ∀ y ∈ ball x (ρ / 2), y + v n ∈ ball x ρ := fun y hy => by
    rw [mem_ball, dist_eq_norm] at *
    calc ‖y + v n - x‖ = ‖(y - x) + v n‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖v n‖ := norm_add_le _ _
      _ < ρ := by linarith
  refine ⟨?_, fun j hj y hy => ?_⟩
  · exact hn.1.comp ((contDiff_id.add contDiff_const).contDiffOn) (fun y hy => hmap y hy)
  · rw [iteratedFDeriv_comp_add_right]
    have e : iteratedFDeriv ℝ j (fun _ : RealFourSpace => c) y = iteratedFDeriv ℝ j (fun _ : RealFourSpace => c) (y + v n) :=
      iteratedFDeriv_comp_add_right (f := fun _ : RealFourSpace => c) j (v n) y
    rw [e]; exact hn.2 j hj (y + v n) (hmap y hy)

theorem eventually_jetLe_sub_of_tendstoSmoothLocally {U K : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally (l : Filter ι) U f g)
    (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ n in (l : Filter ι), JetNormLeOn K k θ (f n - g) := by
  have hx' : ∀ x ∈ K, ∃ ρ > 0, ball x ρ ⊆ U ∧ ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (f n) (ball x ρ) ∧
      ∀ j ≤ k, ∀ y ∈ ball x ρ, ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ θ := by
    intro x hx
    obtain ⟨ρ, hρ, hc⟩ := h.tendsto_iteratedFDeriv x (hKU hx) k
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 h.isOpen x (hKU hx)
    refine ⟨min ρ r, lt_min hρ hr, (ball_subset_ball (min_le_right _ _)).trans hrU, ?_⟩
    filter_upwards [hc θ hθ] with n hn
    exact ⟨hn.1.mono (ball_subset_ball (min_le_left _ _)),
      fun j hj y hy => hn.2 j hj y (ball_subset_ball (min_le_left _ _) hy)⟩
  choose! ρ hρ hρU hev using hx'
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x => ball x (ρ x))
    (fun x hx => ball_mem_nhds x (hρ x hx))
  have hall : ∀ᶠ n in (l : Filter ι), ∀ x ∈ t, ContDiffOn ℝ ∞ (f n) (ball x (ρ x)) ∧
      ∀ j ≤ k, ∀ y ∈ ball x (ρ x), ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ θ :=
    (Filter.eventually_all_finset t).2 fun x hx => hev x (htK x hx)
  filter_upwards [hall] with n hn
  intro y hy j hj
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcov hy)
  have hU : ball x (ρ x) ⊆ U := hρU x (htK x hxt)
  have c1 : ContDiffAt ℝ j (f n) y :=
    ((hn x hxt).1.contDiffAt (isOpen_ball.mem_nhds hyx)).of_le (by exact_mod_cast le_top)
  have c2 : ContDiffAt ℝ j g y :=
    (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (hU hyx))).of_le (by exact_mod_cast le_top)
  rw [iteratedFDeriv_sub_apply c1 c2]
  exact (hn x hxt).2 j hj y hyx

end ScrewMotionCocycle
end MonopoleEquations
