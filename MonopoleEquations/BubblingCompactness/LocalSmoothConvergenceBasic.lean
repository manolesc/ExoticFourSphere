import MonopoleEquations.BubblingCompactness.GaugeConvergenceStatements
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalSmoothConvergence

section
variable {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι}

theorem iteratedFDeriv_eq_of_eqOn {f f' : RealFourSpace → W} {V : Set RealFourSpace} (hV : IsOpen V) (h : EqOn f f' V) {y : RealFourSpace}
    (hy : y ∈ V) (j : ℕ) : iteratedFDeriv ℝ j f y = iteratedFDeriv ℝ j f' y := by
  have : f =ᶠ[𝓝 y] f' := Filter.eventuallyEq_of_mem (hV.mem_nhds hy) h
  exact (this.iteratedFDeriv ℝ j).eq_of_nhds

theorem tendstoSmoothLocally_of_forall_mem_nhds {U : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hU : IsOpen U)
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
    rw [iteratedFDeriv_eq_of_eqOn hV heq (hsub hy) j]
    exact hb j hj y (hsub' hy)

theorem tendstoSmoothLocally_of_eventually_eqOn {U : Set RealFourSpace} {f f' : ι → RealFourSpace → W} {g : RealFourSpace → W} (hs : TendstoSmoothLocally l U f' g)
    (hev : ∀ᶠ n in l, EqOn (f n) (f' n) U) : TendstoSmoothLocally l U f g :=
  tendstoSmoothLocally_of_forall_mem_nhds hs.isOpen fun x hx => ⟨U, hs.isOpen, hx, f', hs, hev⟩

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

theorem exists_smooth_cutoff_one_zero_near_diff {U U' : Set RealFourSpace} (hU : IsOpen U) (hU' : IsOpen U') : ∃ φ : RealFourSpace → ℝ,
    ContDiffOn ℝ ∞ φ (U ∪ U') ∧
    (∀ x ∈ U, x ∉ U' → ∃ ρ > 0, ∀ y ∈ ball x ρ, φ y = 1) ∧
    (∀ x ∈ U', x ∉ U → ∃ ρ > 0, ∀ y ∈ ball x ρ, φ y = 0) := by
  obtain ⟨a, ha, hac, har⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨b, hb, hbc, hbr⟩ := hU'.exists_contDiff_support_eq (n := ⊤)
  have ha0 : ∀ x, 0 ≤ a x := fun x => (har ⟨x, rfl⟩).1
  have hb0 : ∀ x, 0 ≤ b x := fun x => (hbr ⟨x, rfl⟩).1
  have haU : ∀ x ∈ U, 0 < a x := fun x hx => lt_of_le_of_ne (ha0 x) (fun h0 =>
    (Function.mem_support.1 (ha.symm ▸ hx : x ∈ Function.support a)) h0.symm)
  have hbU : ∀ x ∈ U', 0 < b x := fun x hx => lt_of_le_of_ne (hb0 x) (fun h0 =>
    (Function.mem_support.1 (hb.symm ▸ hx : x ∈ Function.support b)) h0.symm)
  have ha1 : ∀ x, x ∉ U → a x = 0 := fun x hx => by
    by_contra h0; exact hx (ha ▸ Function.mem_support.2 h0)
  have hb1 : ∀ x, x ∉ U' → b x = 0 := fun x hx => by
    by_contra h0; exact hx (hb ▸ Function.mem_support.2 h0)
  have hpos : ∀ x ∈ U ∪ U', a x + b x ≠ 0 := by
    rintro x (hx | hx)
    · exact ne_of_gt (by linarith [haU x hx, hb0 x])
    · exact ne_of_gt (by linarith [hbU x hx, ha0 x])
  have hψ : ContDiffOn ℝ ∞ (fun x => a x / (a x + b x)) (U ∪ U') :=
    hac.contDiffOn.div (hac.add hbc).contDiffOn hpos
  have hW : IsOpen (U ∪ U') := hU.union hU'
  refine ⟨fun x => Real.smoothTransition (3 * (a x / (a x + b x)) - 1), ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp_contDiffOn
      ((contDiffOn_const.mul hψ).sub contDiffOn_const)
  · intro x hx hx'
    have hψx : a x / (a x + b x) = 1 := by
      rw [hb1 x hx', add_zero]; exact div_self (haU x hx).ne'
    have hc : ContinuousAt (fun x => a x / (a x + b x)) x :=
      hψ.continuousOn.continuousAt (hW.mem_nhds (Or.inl hx))
    have hev : ∀ᶠ y in 𝓝 x, (2 : ℝ) / 3 < a y / (a y + b y) :=
      hc.eventually (lt_mem_nhds (by show (2:ℝ)/3 < a x / (a x + b x); rw [hψx]; norm_num))
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    exact ⟨ρ, hρ, fun y hy => Real.smoothTransition.one_of_one_le (by linarith [hball y hy])⟩
  · intro x hx hx'
    have hψx : a x / (a x + b x) = 0 := by rw [ha1 x hx', zero_div]
    have hc : ContinuousAt (fun x => a x / (a x + b x)) x :=
      hψ.continuousOn.continuousAt (hW.mem_nhds (Or.inr hx))
    have hev : ∀ᶠ y in 𝓝 x, a y / (a y + b y) < (1 : ℝ) / 3 :=
      hc.eventually (gt_mem_nhds (by show a x / (a x + b x) < (1:ℝ)/3; rw [hψx]; norm_num))
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    exact ⟨ρ, hρ, fun y hy => Real.smoothTransition.zero_of_nonpos (by linarith [hball y hy])⟩

end LocalSmoothConvergence
end MonopoleEquations
