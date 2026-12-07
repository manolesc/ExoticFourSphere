import MonopoleEquations.NeckSplicingLimits.SmoothLocalConvergenceLinear
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RootSplicingLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

section
variable {ι W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] {l : Filter ι} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem tendstoSectionsModGauge_clm_comp {ρ : SpinGaugeMonoid r s → W →L[ℝ] W} {ρ' : SpinGaugeMonoid r s → W' →L[ℝ] W'} (L : W →L[ℝ] W')
    (hc : ∀ (h : GaugeAmbientAlgebra r s) w, ρ' (1, 1, h) (L w) = L (ρ (1, 1, h) w)) {u : ι → 𝒜.LocalFamily W}
    {u' : 𝒜.LocalFamily W} (hu : TendstoSectionsModGauge l S g (gaugeAction ρ) u u') :
    TendstoSectionsModGauge l S g (gaugeAction ρ') (fun n a x => L (u n a x)) (fun a x => L (u' a x)) := by
  intro a
  refine tendstoSmoothLocally_congr (tendstoSmoothLocally_clm_comp (hu a) L) ?_ rfl
  funext n x
  simp only [gaugeAction, hc]

theorem tendstoSectionsModGauge_add {ρ : SpinGaugeMonoid r s → W →L[ℝ] W} {u v : ι → 𝒜.LocalFamily W} {u' v' : 𝒜.LocalFamily W}
    (hu : TendstoSectionsModGauge l S g (gaugeAction ρ) u u') (hv : TendstoSectionsModGauge l S g (gaugeAction ρ) v v') :
    TendstoSectionsModGauge l S g (gaugeAction ρ) (fun n => u n + v n) (u' + v') := by
  intro a
  refine tendstoSmoothLocally_congr (tendstoSmoothLocally_add (hu a) (hv a)) ?_ rfl
  funext n x
  simp only [gaugeAction, Pi.add_apply, map_add]

theorem tendstoSectionsModGauge_smul {ρ : SpinGaugeMonoid r s → W →L[ℝ] W} (c : ℝ) {u : ι → 𝒜.LocalFamily W} {u' : 𝒜.LocalFamily W}
    (hu : TendstoSectionsModGauge l S g (gaugeAction ρ) u u') : TendstoSectionsModGauge l S g (gaugeAction ρ) (fun n => c • u n) (c • u') := by
  have := tendstoSectionsModGauge_clm_comp (ρ := ρ) (ρ' := ρ) (c • ContinuousLinearMap.id ℝ W) (fun h w => by simp) hu
  exact this

theorem tendstoSectionsModGauge_sub {ρ : SpinGaugeMonoid r s → W →L[ℝ] W} {u v : ι → 𝒜.LocalFamily W} {u' v' : 𝒜.LocalFamily W}
    (hu : TendstoSectionsModGauge l S g (gaugeAction ρ) u u') (hv : TendstoSectionsModGauge l S g (gaugeAction ρ) v v') :
    TendstoSectionsModGauge l S g (gaugeAction ρ) (fun n => u n - v n) (u' - v') := by
  have := tendstoSectionsModGauge_add hu (tendstoSectionsModGauge_smul (-1) hv)
  simp only [neg_one_smul, ← sub_eq_add_neg] at this
  exact this

theorem tendstoSectionsModGauge_zero {ρ : SpinGaugeMonoid r s → W →L[ℝ] W} (hU : ∀ a, IsOpen (𝒜.chartTargetOver (↑S)ᶜ a)) :
    TendstoSectionsModGauge l S g (gaugeAction ρ) (fun _ => (0 : 𝒜.LocalFamily W)) 0 := by
  intro a
  refine tendstoSmoothLocally_congr (tendstoSmoothLocally_zero (hU a)) ?_ rfl
  funext n x
  simp [gaugeAction]

theorem tendstoSectionsModGauge_sum {ρ : SpinGaugeMonoid r s → W →L[ℝ] W} (hU : ∀ a, IsOpen (𝒜.chartTargetOver (↑S)ᶜ a)) {κ : Type}
    (t : Finset κ) (F : κ → ι → 𝒜.LocalFamily W) (F' : κ → 𝒜.LocalFamily W)
    (h : ∀ i ∈ t, TendstoSectionsModGauge l S g (gaugeAction ρ) (F i) (F' i)) :
    TendstoSectionsModGauge l S g (gaugeAction ρ) (fun n a x => ∑ i ∈ t, F i n a x) (fun a x => ∑ i ∈ t, F' i a x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendstoSectionsModGauge_zero (l := l) (g := g) (ρ := ρ) hU
  | insert i t hi ih =>
    have h1 := h i (Finset.mem_insert_self i t)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have := tendstoSectionsModGauge_add h1 h2
    simp only [Finset.sum_insert hi]
    exact this
end

end RootSplicingLimit
end MonopoleEquations
