import MonopoleEquations.BubblingCompactness.LimitBundleStatements
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PartitionAveragedGauge

section
variable {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι}

theorem iteratedFDeriv_eq_of_eqOn_of_isOpen {f f' : RealFourSpace → W} {V : Set RealFourSpace} (hV : IsOpen V) (h : EqOn f f' V) {y : RealFourSpace}
    (hy : y ∈ V) (j : ℕ) : iteratedFDeriv ℝ j f y = iteratedFDeriv ℝ j f' y := by
  have : f =ᶠ[𝓝 y] f' := Filter.eventuallyEq_of_mem (hV.mem_nhds hy) h
  exact (this.iteratedFDeriv ℝ j).eq_of_nhds

theorem tendstoSmoothLocally_of_local {U : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ V : Set RealFourSpace, IsOpen V ∧ x ∈ V ∧ ∃ f' : ι → RealFourSpace → W, TendstoSmoothLocally l V f' g ∧
      ∀ᶠ n in l, EqOn (f n) (f' n) V) : TendstoSmoothLocally l U f g := by
  refine ⟨hU, contDiffOn_of_locally_contDiffOn fun x hx => ?_, fun x hx k => ?_⟩
  · obtain ⟨V, hV, hxV, f', hs, -⟩ := h x hx
    exact ⟨V, hV, hxV, hs.contDiffOn.mono inter_subset_right⟩
  · obtain ⟨V, hV, hxV, f', hs, hev⟩ := h x hx
    obtain ⟨ρ, hρ, hc⟩ := hs.tendsto_iteratedFDeriv x hxV k
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV x hxV
    refine ⟨min ρ r, lt_min hρ hr, fun ε hε => ((hc ε hε).and hev).mono fun n hn => ?_⟩
    obtain ⟨⟨hsm, hb⟩, heq⟩ := hn
    have hsub : ball x (min ρ r) ⊆ V := (ball_subset_ball (min_le_right _ _)).trans hrV
    have hsub' : ball x (min ρ r) ⊆ ball x ρ := ball_subset_ball (min_le_left _ _)
    refine ⟨(hsm.mono hsub').congr fun y hy => heq (hsub hy), fun j hj y hy => ?_⟩
    rw [iteratedFDeriv_eq_of_eqOn_of_isOpen hV heq (hsub hy) j]
    exact hb j hj y (hsub' hy)

theorem tendstoSmoothLocally_mono {U V : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hs : TendstoSmoothLocally l U f g) (hV : IsOpen V)
    (hVU : V ⊆ U) : TendstoSmoothLocally l V f g := by
  refine ⟨hV, hs.contDiffOn.mono hVU, fun x hx k => ?_⟩
  obtain ⟨ρ, hρ, hc⟩ := hs.tendsto_iteratedFDeriv x (hVU hx) k
  exact ⟨ρ, hρ, hc⟩

theorem tendstoSmoothLocally_const {U : Set RealFourSpace} {f : RealFourSpace → W} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    TendstoSmoothLocally l U (fun _ => f) f := by
  refine ⟨hU, hf, fun x hx k => ?_⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  exact ⟨r, hr, fun ε hε => Eventually.of_forall fun n =>
    ⟨hf.mono hrU, fun j _ y _ => by simp [hε.le]⟩⟩
end

variable {r s : ℕ}

def starCLM (r s : ℕ) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change star (c • a.1 i) = c • star (a.1 i)
        ext <;> simp
      · change star (c • a.2 i) = c • star (a.2 i)
        apply Complex.ext <;> simp }

@[simp] theorem starCLM_apply (a : GaugeAmbientAlgebra r s) : starCLM r s a = star a := rfl

section
variable {ι : Type} {l : Ultrafilter ι} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem tendstoSmoothLocally_congr_limit {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {U : Set RealFourSpace} {f : ι → RealFourSpace → W} {g g' : RealFourSpace → W} (h : TendstoSmoothLocally (l : Filter ι) U f g)
    (hg : EqOn g' g U) : TendstoSmoothLocally (l : Filter ι) U f g' :=
  SmoothLocalConvergenceGaugeFields.tendstoSmoothLocally_of_tendsto h.isOpen (SmoothLocalConvergenceGaugeFields.locallyUniformContDiffBounded_of_tendstoSmoothLocally h) fun x hx => by
    rw [hg hx]; exact SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally h x hx

theorem tendstoSmoothLocally_cutoff_smul {U O Z : Set RealFourSpace} {φ : RealFourSpace → ℝ} {f : ι → RealFourSpace → GaugeAmbientAlgebra r s} (hU : IsOpen U)
    (hZ : IsOpen Z) (hφ : ContDiffOn ℝ ∞ φ U) (h0 : ∀ y ∈ Z, φ y = 0) (hcov : U ⊆ O ∪ Z)
    (hf : TendstoSmoothLocally (l : Filter ι) (O ∩ U) f (fun _ => 1)) :
    TendstoSmoothLocally (l : Filter ι) U (fun n y => φ y • f n y) (fun y => φ y • (1 : GaugeAmbientAlgebra r s)) := by
  refine tendstoSmoothLocally_of_local hU fun x hx => ?_
  rcases hcov hx with h | h
  · exact ⟨O ∩ U, hf.isOpen, ⟨h, hx⟩, _,
      (tendstoSmoothLocally_const hf.isOpen (hφ.mono inter_subset_right)).smul hf,
      Eventually.of_forall fun _ _ _ => rfl⟩
  · exact ⟨Z, hZ, h, _, tendstoSmoothLocally_congr_limit (TendstoSmoothLocally.const hZ (0 : GaugeAmbientAlgebra r s)) (fun y hy => by simp [h0 y hy]),
      Eventually.of_forall fun _ y hy => by simp [h0 y hy]⟩
end

theorem gaugePart_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) :=
  ⟨congrArg (fun a : SpinGaugeMonoid r s => a.2.2) hk.1, congrArg (fun a : SpinGaugeMonoid r s => a.2.2) hk.2⟩

theorem gaugePart_mul_comm_of_central {z : SpinGaugeMonoid r s} (hz : ∀ k, z * k = k * z) (a : GaugeAmbientAlgebra r s) :
    z.2.2 * a = a * z.2.2 :=
  congrArg (fun b : SpinGaugeMonoid r s => b.2.2) (hz (1, 1, a))

theorem mul_star_intertwine_of_central_defect {R : Type} [Monoid R] [StarMul R] {z k1 k2 k3 T1 T2 T3 g : R}
    (hz : ∀ a, z * a = a * z) (h2 : k2 ∈ unitary R) (h3 : k3 ∈ unitary R)
    (hk : k1 * k2 = z * k3) (hT : T1 * T2 = z * T3) :
    T3 * g * star k3 * k1 = T1 * (T2 * g * star k2) := by
  have e1 : k1 = z * k3 * star k2 := by
    rw [← hk, mul_assoc, Unitary.mul_star_self_of_mem h2, mul_one]
  have e2 : star k3 * k1 = z * star k2 := by
    rw [e1, hz k3, ← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem h3, one_mul]
  calc T3 * g * star k3 * k1 = T3 * g * (star k3 * k1) := by rw [mul_assoc]
    _ = (T3 * g * z) * star k2 := by rw [e2, ← mul_assoc]
    _ = (z * T3) * g * star k2 := by rw [← hz, ← mul_assoc]
    _ = T1 * (T2 * g * star k2) := by rw [← hT]; simp only [mul_assoc]

theorem mul_star_change_reference_of_central_defect {R : Type} [Monoid R] [StarMul R] {z k1 k2 k3 T1 T2 T3 G h : R}
    (hz : ∀ a, z * a = a * z) (hzu : z ∈ unitary R) (hh : h ∈ unitary R)
    (hk : k1 * k2 = z * k3) (hT : T1 * T2 = z * T3) :
    T1 * (T2 * star (h * k2 * star G)) * h * star k1 = T3 * G * star k3 := by
  have e1 : star k2 * star k1 = star k3 * star z := by
    rw [← star_mul, hk, star_mul]
  have e2 : T1 * (T2 * star (h * k2 * star G)) * h * star k1 = T1 * T2 * G * (star k2 * star k1) := by
    simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star h) h, Unitary.star_mul_self_of_mem hh, one_mul]
  rw [e2, e1, hT]
  calc z * T3 * G * (star k3 * star z) = z * (T3 * G * star k3) * star z := by simp only [mul_assoc]
    _ = T3 * G * star k3 * (z * star z) := by rw [hz, mul_assoc]
    _ = T3 * G * star k3 := by rw [Unitary.mul_star_self_of_mem hzu, mul_one]

end PartitionAveragedGauge
end MonopoleEquations
