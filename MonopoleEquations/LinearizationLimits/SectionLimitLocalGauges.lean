import MonopoleEquations.LinearizationLimits.GaugeActionConvergence
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SectionLimitModGauge

section
variable {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem iteratedFDeriv_eq_of_eqOn {f f' : RealFourSpace → W} {V : Set RealFourSpace} (hV : IsOpen V) (h : EqOn f f' V) {y : RealFourSpace} (hy : y ∈ V)
    (j : ℕ) : iteratedFDeriv ℝ j f y = iteratedFDeriv ℝ j f' y :=
  ((Filter.eventuallyEq_of_mem (hV.mem_nhds hy) h).iteratedFDeriv ℝ j).eq_of_nhds

theorem tendstoSmoothLocally_of_local {l : Filter ι} {U : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U)
    (h : ∀ x ∈ U, ∃ V : Set RealFourSpace, IsOpen V ∧ x ∈ V ∧ ∃ (f' : ι → RealFourSpace → W) (g' : RealFourSpace → W), TendstoSmoothLocally l V f' g' ∧
      EqOn g g' V ∧ ∀ᶠ n in l, EqOn (f n) (f' n) V) : TendstoSmoothLocally l U f g := by
  refine ⟨hU, hg, fun x hx k => ?_⟩
  obtain ⟨V, hV, hxV, f', g', hc, hgg, hff⟩ := h x hx
  obtain ⟨ρ, hρ, H⟩ := hc.tendsto_iteratedFDeriv x hxV k
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV x hxV
  refine ⟨min ρ δ, lt_min hρ hδ, fun ε hε => ?_⟩
  have hbρ : ball x (min ρ δ) ⊆ ball x ρ := ball_subset_ball (min_le_left _ _)
  have hbV : ball x (min ρ δ) ⊆ V := (ball_subset_ball (min_le_right _ _)).trans hδV
  filter_upwards [H ε hε, hff] with n hn hfn
  refine ⟨(hn.1.mono hbρ).congr fun y hy => hfn (hbV hy), fun j hj y hy => ?_⟩
  rw [iteratedFDeriv_eq_of_eqOn hV hfn (hbV hy), iteratedFDeriv_eq_of_eqOn hV hgg (hbV hy)]
  exact hn.2 j hj y (hbρ hy)

theorem tendstoSmoothLocally_const {l : Filter ι} {V : Set RealFourSpace} {h : RealFourSpace → W} (hV : IsOpen V) (hh : ContDiffOn ℝ ∞ h V) :
    TendstoSmoothLocally l V (fun _ => h) h := by
  refine ⟨hV, hh, fun x hx k => ?_⟩
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV x hx
  exact ⟨δ, hδ, fun ε hε => Eventually.of_forall fun n => ⟨hh.mono hδV, fun j _ y _ => by simp [hε.le]⟩⟩

theorem eqOn_of_eq_off_finite {Y : Type} [TopologicalSpace Y] [T2Space Y] {U F : Set RealFourSpace} {f g : RealFourSpace → Y}
    (hU : IsOpen U) (hF : F.Finite) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : ∀ x ∈ U, x ∉ F → f x = g x) : EqOn f g U := by
  intro x hx
  have hfx : Tendsto f (𝓝[≠] x) (𝓝 (f x)) :=
    (hf.continuousAt (hU.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
  have hgx : Tendsto g (𝓝[≠] x) (𝓝 (g x)) :=
    (hg.continuousAt (hU.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
  have hev : f =ᶠ[𝓝[≠] x] g := by
    have h1 : U ∩ (F \ {x})ᶜ ∈ 𝓝 x :=
      inter_mem (hU.mem_nhds hx) ((hF.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp))
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y hy hyx
    exact h y hy.1 fun hyF => hy.2 ⟨hyF, hyx⟩
  exact tendsto_nhds_unique (hfx.congr' hev) hgx
end

variable {r s : ℕ}

theorem eventually_exists_isSmoothUnitaryOn_of_isCompact {ι : Type} {l : Filter ι} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {U K : Set RealFourSpace} (hg : EventuallyUnitaryLocally l g U)
    (hKU : K ⊆ U) (hK : IsCompact K) : ∀ᶠ n in l, ∃ O, IsOpen O ∧ K ⊆ O ∧ IsSmoothUnitaryOn (g n) O := by
  obtain ⟨t, ρ, ht, hcov⟩ := IteratedFDerivLocalBounds.exists_finset_ball_cover_of_isCompact hK (fun x ρ => ∀ᶠ n in l, IsSmoothUnitaryOn (g n) (ball x ρ))
    (fun x hx => hg x (hKU hx))
  have : ∀ᶠ n in l, ∀ x ∈ t, IsSmoothUnitaryOn (g n) (ball x (ρ x)) :=
    (Filter.eventually_all_finset t).2 fun x hx => (ht x hx).2
  filter_upwards [this] with n hn
  refine ⟨⋃ x ∈ t, ball x (ρ x), isOpen_biUnion fun _ _ => isOpen_ball, hcov,
    ⟨IteratedFDerivLocalBounds.contDiffOn_biUnion_ball fun x hx => (hn x hx).contDiffOn, fun y hy => ?_⟩⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
  exact (hn x hx).mem_unitary y hyx

theorem mk_one_one_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) : ((1, 1, g) : SpinGaugeMonoid r s) ∈ unitary (SpinGaugeMonoid r s) := by
  rw [Unitary.mem_iff]
  constructor
  · refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    exact Unitary.star_mul_self_of_mem hg
  · refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    exact Unitary.mul_star_self_of_mem hg

theorem star_smul_quaternion (c : ℝ) (q : ℍ) : star (c • q) = c • star q := by
  ext <;> simp

def starLinearMap : GaugeAmbientAlgebra r s →ₗ[ℝ] GaugeAmbientAlgebra r s where
  toFun g := star g
  map_add' g h := star_add g h
  map_smul' c g := Prod.ext (funext fun i => star_smul_quaternion c (g.1 i)) (funext fun j => by
    show star (c • g.2 j) = c • star (g.2 j)
    rw [star_smul, star_trivial])

theorem contDiff_star : ContDiff ℝ ∞ (fun g : GaugeAmbientAlgebra r s => star g) :=
  (LinearMap.toContinuousLinearMap (starLinearMap (r := r) (s := s))).contDiff

end SectionLimitModGauge
end MonopoleEquations
