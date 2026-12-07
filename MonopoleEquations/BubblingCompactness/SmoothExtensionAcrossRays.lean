import MonopoleEquations.BubblingCompactness.NegativeRayUnions
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ExtensionAcrossRays

theorem exists_contDiffOn_eqOn_of_locally_negRay [Fact SmoothExtensionAcrossRay] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {U Z : Set RealFourSpace} (f : RealFourSpace → W) (hf : ContDiffOn ℝ ∞ f (U \ Z))
    (hb : ∀ x ∈ U, ∃ ρ > 0, ∀ k, ∃ C, ∀ y ∈ ball x ρ \ Z, ‖iteratedFDeriv ℝ k f y‖ ≤ C)
    {x : RealFourSpace} {ρ : ℝ} (hρU : ball x ρ ⊆ U) (p w : RealFourSpace)
    (hZ : ∀ y ∈ ball x ρ, (y ∈ Z ↔ y - p ∈ negRay w)) :
    ∃ h : RealFourSpace → W, ContDiffOn ℝ ∞ h (ball x ρ) ∧ EqOn h f (ball x ρ \ Z) := by
  have hmem := fun y => mem_ball_sub_iff x p y ρ
  have H1 : ContDiffOn ℝ ∞ (fun y => f (y + p)) (ball (x - p) ρ \ negRay w) := by
    refine hf.comp (contDiff_id.add contDiff_const).contDiffOn ?_
    rintro y ⟨hy, hyw⟩
    have hy' := (hmem y).1 hy
    exact ⟨hρU hy', fun hz => hyw (by simpa using (hZ _ hy').1 hz)⟩
  have H2 : ∀ x' ∈ ball (x - p) ρ, ∃ ρ' > 0, ∀ k, ∃ C, ∀ y ∈ ball x' ρ' \ negRay w,
      ‖iteratedFDeriv ℝ k (fun y => f (y + p)) y‖ ≤ C := by
    intro x' hx'
    obtain ⟨ρ0, hρ0, hC⟩ := hb (x' + p) (hρU ((hmem x').1 hx'))
    have hd : 0 < ρ - dist x' (x - p) := sub_pos.2 (mem_ball.1 hx')
    refine ⟨min ρ0 (ρ - dist x' (x - p)), lt_min hρ0 hd, fun k => ?_⟩
    obtain ⟨C, hCk⟩ := hC k
    refine ⟨C, fun y hy => ?_⟩
    obtain ⟨hy, hyw⟩ := hy
    have hlt := lt_min_iff.1 (mem_ball.1 hy)
    have hy1 : y ∈ ball (x - p) ρ := by
      rw [mem_ball]; linarith [dist_triangle y x' (x - p), hlt.2]
    have hy2 : y + p ∈ ball (x' + p) ρ0 := by
      rw [mem_ball, dist_add_right]; exact hlt.1
    rw [iteratedFDeriv_comp_add_right]
    exact hCk (y + p) ⟨hy2, fun hz => hyw (by simpa using (hZ _ ((hmem y).1 hy1)).1 hz)⟩
  obtain ⟨g', hg', hgf⟩ := (Fact.out : SmoothExtensionAcrossRay) W (ball (x - p) ρ) w (fun y => f (y + p))
    isOpen_ball H1 H2
  refine ⟨fun y => g' (y - p), ?_, ?_⟩
  · exact hg'.comp (contDiff_id.sub contDiff_const).contDiffOn
      fun y hy => (hmem _).2 (by simpa using hy)
  · rintro y ⟨hy, hyZ⟩
    have := hgf ⟨(hmem _).2 (by simpa using hy), fun hs => hyZ ((hZ y hy).2 hs)⟩
    simpa using this

theorem exists_isSmoothUnitaryOn_ball_extending [Fact GaugeTransformExtendsAcrossRay] {r s : ℕ} {U Z : Set RealFourSpace} (e : Frame) (A A' : GaugePotential r s)
    (t : RealFourSpace → GaugeAmbientAlgebra r s) (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hA' : ContDiffOn ℝ ∞ A' U)
    (ht : IsSmoothUnitaryOn t (U \ Z)) (heq : EqOn A' (gaugeTransform e t A) (U \ Z))
    {x : RealFourSpace} {ρ : ℝ} (hρU : ball x ρ ⊆ U) (p w : RealFourSpace)
    (hZ : ∀ y ∈ ball x ρ, (y ∈ Z ↔ y - p ∈ negRay w)) :
    ∃ h : RealFourSpace → GaugeAmbientAlgebra r s, IsSmoothUnitaryOn h (ball x ρ) ∧ EqOn h t (ball x ρ \ Z) ∧
      EqOn A' (gaugeTransform e h A) (ball x ρ) := by
  have hmem := fun y => mem_ball_sub_iff x p y ρ
  have hmaps : MapsTo (fun y => y + p) (ball (x - p) ρ) U := fun y hy => hρU ((hmem y).1 hy)
  have hmaps' : MapsTo (fun y => y + p) (ball (x - p) ρ \ negRay w) (U \ Z) := fun y hy =>
    ⟨hρU ((hmem y).1 hy.1), fun hz => hy.2 (by simpa using (hZ _ ((hmem y).1 hy.1)).1 hz)⟩
  have hsh : ContDiff ℝ ∞ (fun y : RealFourSpace => y + p) := contDiff_id.add contDiff_const
  obtain ⟨t'', ht'', ht''t, hA''⟩ := (Fact.out : GaugeTransformExtendsAcrossRay) r s (fun z => e (z + p))
    (ball (x - p) ρ) w (fun z => A (z + p)) (fun z => A' (z + p)) (fun z => t (z + p))
    ⟨isOpen_ball, he.contDiffOn.comp hsh.contDiffOn hmaps, fun y hy => he.isInvertible _ (hmaps hy)⟩
    (hA.comp hsh.contDiffOn hmaps) (hA'.comp hsh.contDiffOn hmaps)
    ⟨ht.contDiffOn.comp hsh.contDiffOn hmaps', fun y hy => ht.mem_unitary _ (hmaps' hy)⟩
    (fun y hy => by rw [gaugeTransform_comp_add]; exact heq (hmaps' hy))
  have hsh' : ContDiff ℝ ∞ (fun y : RealFourSpace => y - p) := contDiff_id.sub contDiff_const
  have hmapsb : MapsTo (fun y => y - p) (ball x ρ) (ball (x - p) ρ) := fun y hy =>
    (hmem _).2 (by simpa using hy)
  refine ⟨fun y => t'' (y - p), ⟨ht''.contDiffOn.comp hsh'.contDiffOn hmapsb,
    fun y hy => ht''.mem_unitary _ (hmapsb hy)⟩, ?_, ?_⟩
  · rintro y ⟨hy, hyZ⟩
    have := ht''t ⟨hmapsb hy, fun hs => hyZ ((hZ y hy).2 hs)⟩
    simpa using this
  · intro y hy
    have h1 := hA'' (hmapsb hy)
    have h2 := gaugeTransform_comp_add e (fun y => t'' (y - p)) A p (y - p)
    simp only [add_sub_cancel_right, sub_add_cancel] at h1 h2
    exact h1.trans h2

end ExtensionAcrossRays

open ExtensionAcrossRays in
theorem smoothExtensionAcrossShadowRays [Fact SmoothExtensionAcrossRay] [Fact GaugeTransformExtendsAcrossRay] [Fact ShadowRaysGeometry] : SmoothExtensionAcrossShadowRays := by
  intro U S Z hU hS hZ
  have hd := dense_compl_of_eq_or_shadowRays hS hZ
  obtain ⟨v, hZv, hdisj⟩ := exists_eq_union_negRay_disjoint hZ
  have hloc := fun x (hx : x ∈ U) => exists_ball_disjoint_or_single_negRay hU hS v hZv hdisj hx
  refine ⟨fun W _ _ _ f hf hb => ?_, fun r s e A A' t he hA hA' ht heq => ?_⟩
  · have key : ∀ x ∈ U, ∃ ρ > 0, ball x ρ ⊆ U ∧ ∃ h : RealFourSpace → W, ContDiffOn ℝ ∞ h (ball x ρ) ∧
        EqOn h f (ball x ρ \ Z) := by
      intro x hx
      obtain ⟨ρ, hρ, hsub, hcase⟩ := hloc x hx
      refine ⟨ρ, hρ, hsub, ?_⟩
      rcases hcase with hno | ⟨p, w, hpw⟩
      · exact ⟨f, hf.mono fun y hy => ⟨hsub hy, hno y hy⟩, fun y _ => rfl⟩
      · exact exists_contDiffOn_eqOn_of_locally_negRay f hf hb hsub p w hpw
    refine ⟨fun y => limUnder (𝓝[Zᶜ] y) f, ?_, ?_⟩
    · refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
      obtain ⟨ρ, hρ, hsub, h, hh, hhf⟩ := key x hx
      exact ⟨ball x ρ, isOpen_ball, mem_ball_self hρ,
        (hh.congr (eqOn_limUnder_nhdsWithin_compl hd f h isOpen_ball hh.continuousOn hhf)).mono inter_subset_right⟩
    · intro y hy
      obtain ⟨ρ, hρ, hsub, h, hh, hhf⟩ := key y hy.1
      exact (eqOn_limUnder_nhdsWithin_compl hd f h isOpen_ball hh.continuousOn hhf (mem_ball_self hρ)).trans
        (hhf ⟨mem_ball_self hρ, hy.2⟩)
  · have key : ∀ x ∈ U, ∃ ρ > 0, ball x ρ ⊆ U ∧ ∃ h : RealFourSpace → GaugeAmbientAlgebra r s, IsSmoothUnitaryOn h (ball x ρ) ∧
        EqOn h t (ball x ρ \ Z) ∧ EqOn A' (gaugeTransform e h A) (ball x ρ) := by
      intro x hx
      obtain ⟨ρ, hρ, hsub, hcase⟩ := hloc x hx
      refine ⟨ρ, hρ, hsub, ?_⟩
      rcases hcase with hno | ⟨p, w, hpw⟩
      · have hs : ball x ρ ⊆ U \ Z := fun y hy => ⟨hsub hy, hno y hy⟩
        exact ⟨t, ⟨ht.contDiffOn.mono hs, fun y hy => ht.mem_unitary y (hs hy)⟩, fun y _ => rfl,
          fun y hy => heq (hs hy)⟩
      · exact exists_isSmoothUnitaryOn_ball_extending e A A' t he hA hA' ht heq hsub p w hpw
    refine ⟨fun y => limUnder (𝓝[Zᶜ] y) t, ⟨?_, ?_⟩, ?_, ?_⟩
    · refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
      obtain ⟨ρ, hρ, hsub, h, hh, hht, -⟩ := key x hx
      exact ⟨ball x ρ, isOpen_ball, mem_ball_self hρ,
        (hh.contDiffOn.congr (eqOn_limUnder_nhdsWithin_compl hd t h isOpen_ball hh.contDiffOn.continuousOn hht)).mono
          inter_subset_right⟩
    · intro y hy
      obtain ⟨ρ, hρ, hsub, h, hh, hht, -⟩ := key y hy
      show limUnder (𝓝[Zᶜ] y) t ∈ unitary (GaugeAmbientAlgebra r s)
      have e1 : limUnder (𝓝[Zᶜ] y) t = h y :=
        eqOn_limUnder_nhdsWithin_compl hd t h isOpen_ball hh.contDiffOn.continuousOn hht (mem_ball_self hρ)
      rw [e1]
      exact hh.mem_unitary y (mem_ball_self hρ)
    · intro y hy
      obtain ⟨ρ, hρ, hsub, h, hh, hht, -⟩ := key y hy.1
      exact (eqOn_limUnder_nhdsWithin_compl hd t h isOpen_ball hh.contDiffOn.continuousOn hht (mem_ball_self hρ)).trans
        (hht ⟨mem_ball_self hρ, hy.2⟩)
    · intro y hy
      obtain ⟨ρ, hρ, hsub, h, hh, hht, hAh⟩ := key y hy
      have hev : (fun y => limUnder (𝓝[Zᶜ] y) t) =ᶠ[𝓝 y] h :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ))
          (eqOn_limUnder_nhdsWithin_compl hd t h isOpen_ball hh.contDiffOn.continuousOn hht)
      rw [gaugeTransform_congr_of_eventuallyEq e A hev]
      exact hAh (mem_ball_self hρ)

instance instFactSmoothExtensionAcrossShadowRays
    [Fact SmoothExtensionAcrossRay] [Fact GaugeTransformExtendsAcrossRay] [Fact ShadowRaysGeometry] : Fact SmoothExtensionAcrossShadowRays :=
  ⟨smoothExtensionAcrossShadowRays⟩

end MonopoleEquations
