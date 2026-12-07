import MonopoleEquations.ThinTubeGluing.IneffectiveKernelGauge
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeNormalForm

theorem central_unitary_conj_mul_star_eq {κ X H h Y : GaugeAmbientAlgebra 2 2} (hκ : κ ∈ unitary (GaugeAmbientAlgebra 2 2)) (hκc : ∀ g, κ * g = g * κ)
    (hH : H ∈ unitary (GaugeAmbientAlgebra 2 2)) (hHh : H * h = h * H) :
    star κ * X * H * h * star (star κ * Y * H) = X * h * star Y := by
  rw [star_mul, star_mul, star_star]
  calc star κ * X * H * h * (star H * (star Y * κ)) = star κ * (X * h * (H * star H) * star Y) * κ := by
        rw [mul_assoc (star κ * X) H h, hHh]; simp only [mul_assoc]
    _ = X * h * star Y := by rw [(Unitary.mem_iff.1 hH).2, mul_one, star_mul_mul_self_of_central hκ hκc]

theorem normalFormExists_holds [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] [Fact LocallyConstantCocycleIsCoboundary] : NormalFormExists := by
  intro δ₀ n hT L ρ u₀ c h hh hu0 hρ hc hE hd
  have hδ₀ : 0 < δ₀ := hT.radius_pos_and_le.1
  have hA : ContDiffOn ℝ ∞ (potentialPart c) (tube ρ) := potentialPart_contDiffOn hc
  have hΦs : ContDiffOn ℝ ∞ (spinorPart c) (tube ρ) := spinorPart_contDiffOn hc
  have hpl := ofCoords_mem_tube hρ
  obtain ⟨G0, hG0, hR0⟩ := exists_unitary_gauge_isRadialOnTube hA
  set v : ℝ × ℝ → MatterSpace := fun p =>
    toZetaFrame (ofCoords u₀ p.1 p.2) (bifundamentalDoubletFirstRep.groupAction (G0 (ofCoords u₀ p.1 p.2)) (spinorPart c (ofCoords u₀ p.1 p.2))) with hvdef
  have hv : ContDiff ℝ ∞ v := by
    have hF : ContDiffOn ℝ ∞ (fun y => bifundamentalDoubletFirstRep.groupAction (G0 y) (spinorPart c y)) (tube ρ) :=
      (bifundamentalDoubletFirstRep_isQuaternionicUnitary.contDiff_groupAction.comp_contDiffOn hG0.contDiffOn).clm_apply hΦs
    have hP := contDiff_ofCoords_add u₀ 0 0
    simp only [add_zero] at hP
    have h2 := (bifundamentalDoubletFirstRep.quaternionMul (star (spinFrameChange u₀)).1).contDiff.comp (hF.comp_contDiff hP fun p => hpl _ _)
    convert h2 using 1
    funext p; simp [hvdef, toZetaFrame_eq_quaternionMul, complexCoord_ofCoords]
  have hdv : ∀ p, distSeedOrbit (v p) ≤ δ₀ / 2 := by
    intro p
    simp only [hvdef]
    rw [toZetaFrame_groupAction, (hT.distSeedOrbit_invariant _).1 _ (hG0.mem_unitary _ (hpl _ _))]
    exact hd p.1 p.2
  obtain ⟨G1, hG1s, hG1u, hG1sl⟩ := exists_unitary_gauge_into_normalSlice hT hv fun p => (hdv p).trans_lt (by linarith)
  obtain ⟨hG, hR⟩ := isRadialOnTube_mul_of_coordsOneThree hG0 hA hR0 hG1s hG1u
  set G : RealFourSpace → GaugeAmbientAlgebra 2 2 := fun y => G1 (y 1, y 3) * G0 y with hGdef
  have hsl : ∀ δ μ, toZetaFrame (ofCoords u₀ δ μ) (bifundamentalDoubletFirstRep.groupAction (G (ofCoords u₀ δ μ)) (spinorPart c (ofCoords u₀ δ μ))) - firstRepBasePointAtOne ∈ normalSlice ∧
      ‖toZetaFrame (ofCoords u₀ δ μ) (bifundamentalDoubletFirstRep.groupAction (G (ofCoords u₀ δ μ)) (spinorPart c (ofCoords u₀ δ μ))) - firstRepBasePointAtOne‖ ≤ δ₀ / 2 := by
    intro δ μ
    have e : toZetaFrame (ofCoords u₀ δ μ) (bifundamentalDoubletFirstRep.groupAction (G (ofCoords u₀ δ μ)) (spinorPart c (ofCoords u₀ δ μ))) =
        bifundamentalDoubletFirstRep.groupAction (G1 (δ, μ)) (v (δ, μ)) := by
      simp only [hGdef, hvdef, bifundamentalDoubletFirstRep_groupAction_mul, toZetaFrame_groupAction, ofCoords_apply_one, ofCoords_apply_three]
    rw [e]
    obtain ⟨s1, s2⟩ := hG1sl (δ, μ)
    refine ⟨s1, ?_⟩
    have := (hT.apply_seed_add_of_mem_normalSlice _ s1 s2).2
    rw [show firstRepBasePointAtOne + (bifundamentalDoubletFirstRep.groupAction (G1 (δ, μ)) (v (δ, μ)) - firstRepBasePointAtOne) = bifundamentalDoubletFirstRep.groupAction (G1 (δ, μ)) (v (δ, μ)) by abel] at this
    rw [← this, (hT.distSeedOrbit_invariant _).1 _ (hG1u _)]
    exact hdv _
  have hz_mem : ∀ y ∈ tube ρ, L.screwMotion y ∈ tube ρ := fun y hy => by rw [screwMotion_eq_mulTranslateMap]; exact mulTranslateMap_mem_tube norm_cubeRootOfUnity _ _ hy
  have hm_mem : ∀ y ∈ tube ρ, L.translation y ∈ tube ρ := fun y hy => by rw [translation_eq_mulTranslateMap]; exact mulTranslateMap_mem_tube norm_one _ _ hy
  have h3_mem : ∀ y ∈ tube ρ, L.deckTransform 3 0 y ∈ tube ρ := fun y hy => by rw [deckTransform_three_zero_eq_mulTranslateMap]; exact mulTranslateMap_mem_tube norm_one _ _ hy
  set a : RealFourSpace → GaugeAmbientAlgebra 2 2 := fun y => G y * h * star (G (L.screwMotion y)) with hadef
  have hbase : ∀ x ∈ tube ρ, a x = a (ofCoords 0 (x 1) (x 3)) := by
    intro x hx
    have hrel : ∀ y ∈ tube ρ, potentialPart c y 0 = InfinitesimalGaugeAlgebra.adjointAction h (Real.cos thirdTurnAngle • potentialPart c (mulTranslateMap cubeRootOfUnity L.screwShift 0 y) 0 +
        Real.sin thirdTurnAngle • potentialPart c (mulTranslateMap cubeRootOfUnity L.screwShift 0 y) 2) ∧ potentialPart c y 2 = InfinitesimalGaugeAlgebra.adjointAction h (-Real.sin thirdTurnAngle • potentialPart c (mulTranslateMap cubeRootOfUnity L.screwShift 0 y) 0 +
        Real.cos thirdTurnAngle • potentialPart c (mulTranslateMap cubeRootOfUnity L.screwShift 0 y) 2) := by
      intro y hy
      have e := (hE y hy).1
      rw [screwMotion_eq_mulTranslateMap] at e
      obtain ⟨r0, r2, -, -⟩ := fieldSymmetryAction_rotationLift_fst thirdTurnAngle h (c (mulTranslateMap cubeRootOfUnity L.screwShift 0 y))
      simp only [potentialPart]; rw [e]; exact ⟨r0, r2⟩
    have := gauge_mul_star_mulTranslateMap_eq_axis hG hA hR hh cubeRootOfUnity_eq_exp hrel hx
    simp only [hadef, screwMotion_eq_mulTranslateMap]; exact this
  have hrelm : ∀ y ∈ tube ρ, potentialPart c y 0 = InfinitesimalGaugeAlgebra.adjointAction 1 (Real.cos 0 • potentialPart c (mulTranslateMap 1 0 L.translationPeriod y) 0 +
      Real.sin 0 • potentialPart c (mulTranslateMap 1 0 L.translationPeriod y) 2) ∧ potentialPart c y 2 = InfinitesimalGaugeAlgebra.adjointAction 1 (-Real.sin 0 • potentialPart c (mulTranslateMap 1 0 L.translationPeriod y) 0 +
      Real.cos 0 • potentialPart c (mulTranslateMap 1 0 L.translationPeriod y) 2) := by
    intro y hy
    have e := (hE y hy).2
    rw [translation_eq_mulTranslateMap] at e
    simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, zero_add, neg_zero, InfinitesimalGaugeAlgebra.adjointAction_one,
      ContinuousLinearMap.one_apply, potentialPart]
    rw [← e]; exact ⟨rfl, rfl⟩
  obtain ⟨γm, hγm, hγmc⟩ := exists_mem_ineffectiveKernel_gauge_mul_star_eq hT hρ hG hsl (a := 0) (b := L.translationPeriod) (m := 1) (one_mem _)
    (fun δ μ => by
      rw [groupAction_one_apply]
      have := (hE (ofCoords u₀ δ μ) (hpl _ _)).2
      rw [translation_eq_mulTranslateMap, mulTranslateMap_ofCoords, one_mul] at this
      simp only [spinorPart]; rw [this])
  have hk : ∀ x ∈ tube ρ, G x * 1 * star (G (L.translation x)) = γm := by
    intro x hx
    have r1 := gauge_mul_star_mulTranslateMap_eq_axis hG hA hR (one_mem _) one_eq_exp_zero_mul_I hrelm hx
    have r2 := gauge_mul_star_mulTranslateMap_eq_axis hG hA hR (one_mem _) one_eq_exp_zero_mul_I hrelm (hpl (x 1) (x 3))
    rw [ofCoords_apply_one, ofCoords_apply_three] at r2
    rw [translation_eq_mulTranslateMap, r1, ← r2, mulTranslateMap_ofCoords, one_mul]
    exact hγmc (x 1) (x 3)
  have hgm : ∀ x ∈ tube ρ, G x = γm * G (L.translation x) := by
    intro x hx
    rw [← hk x hx, mul_one, mul_assoc, (Unitary.mem_iff.1 (hG.mem_unitary _ (hm_mem x hx))).1, mul_one]
  have hγmu := mem_unitary_of_mem_ineffectiveKernel hγm
  have hγmc' := (ineffectiveKernel_properties.2.2 γm hγm).2.1
  have hGm : ∀ y ∈ tube ρ, G (L.translation y) = star γm * G y := by
    intro y hy
    rw [hgm y hy, ← mul_assoc, (Unitary.mem_iff.1 hγmu).1, one_mul]
  have hhhh : h * h * h ∈ unitary (GaugeAmbientAlgebra 2 2) := mul_mem (mul_mem hh hh) hh
  obtain ⟨γ3, hγ3, hγ3c⟩ := exists_mem_ineffectiveKernel_gauge_mul_star_eq hT hρ hG hsl (a := 3 * L.screwShift) (b := 0) (m := centralSignFlip * (h * h * h))
    (mul_mem centralSignFlip_mem_unitary hhhh) (fun δ μ => by
      have := spinorPart_eq_neg_groupAction_deckTransform_three hh hE (hpl δ μ)
      rw [deckTransform_three_zero_eq_mulTranslateMap, mulTranslateMap_ofCoords, one_mul] at this
      rw [bifundamentalDoubletFirstRep_groupAction_mul, groupAction_centralSignFlip]; exact this)
  have hz3 : ∀ y, L.screwMotion (L.screwMotion (L.screwMotion y)) = L.deckTransform 3 0 y := fun y => by simp only [DeckLattice.screwMotion, deckTransform_deckTransform]; norm_num
  have hP3K : ∀ y ∈ tube ρ, a y * a (L.screwMotion y) * a (L.screwMotion (L.screwMotion y)) = G y * (h * h * h) * star (G (L.deckTransform 3 0 y)) := by
    intro y hy
    simp only [hadef]
    rw [mul_star_telescope_of_star_mul_self_eq_one (Unitary.mem_iff.1 (hG.mem_unitary _ (hz_mem y hy))).1
      (Unitary.mem_iff.1 (hG.mem_unitary _ (hz_mem _ (hz_mem y hy)))).1, hz3]
  have hnuc := centralSignFlip_mul_comm
  have hγ3c' := (ineffectiveKernel_properties.2.2 γ3 hγ3).2.1
  set γ := centralSignFlip * γ3 with hγdef
  have hγu : γ ∈ unitary (GaugeAmbientAlgebra 2 2) := mul_mem centralSignFlip_mem_unitary (mem_unitary_of_mem_ineffectiveKernel hγ3)
  have hγc : ∀ g, γ * g = g * γ := mul_mul_comm_of_central hnuc hγ3c'
  have hK3pl : ∀ δ μ, G (ofCoords u₀ δ μ) * (h * h * h) * star (G (L.deckTransform 3 0 (ofCoords u₀ δ μ))) = γ := by
    intro δ μ
    have := hγ3c δ μ
    rw [deckTransform_three_zero_eq_mulTranslateMap, mulTranslateMap_ofCoords, one_mul]
    have e : G (ofCoords u₀ δ μ) * (centralSignFlip * (h * h * h)) * star (G (ofCoords u₀ (δ + 3 * L.screwShift) (μ + 0))) =
        centralSignFlip * (G (ofCoords u₀ δ μ) * (h * h * h) * star (G (ofCoords u₀ (δ + 3 * L.screwShift) (μ + 0)))) := by
      rw [← mul_assoc (G _) centralSignFlip, ← hnuc (G _)]; simp only [mul_assoc]
    rw [hγdef, ← this, e, ← mul_assoc centralSignFlip centralSignFlip, centralSignFlip_mul_self, one_mul]
  have hP3 : ∀ x ∈ tube ρ, a x * a (L.screwMotion x) * a (L.screwMotion (L.screwMotion x)) = γ := by
    intro x hx
    have hx' := hpl (x 1) (x 3)
    rw [hbase x hx, hbase _ (hz_mem x hx), hbase _ (hz_mem _ (hz_mem x hx))]
    rw [← hK3pl (x 1) (x 3), ← hP3K _ hx', hbase _ hx', hbase _ (hz_mem _ hx'), hbase _ (hz_mem _ (hz_mem _ hx'))]
    simp only [screwMotion_eq_mulTranslateMap, mulTranslateMap_apply_one, mulTranslateMap_apply_three, ofCoords_apply_one, ofCoords_apply_three]
  have hK3 : ∀ y ∈ tube ρ, G y * (h * h * h) * star (G (L.deckTransform 3 0 y)) = γ := fun y hy => by
    rw [← hP3K y hy, hP3 y hy]
  have hG3 : ∀ y ∈ tube ρ, G (L.deckTransform 3 0 y) = star γ * G y * (h * h * h) := by
    intro y hy
    have hu' := (Unitary.mem_iff.1 (hG.mem_unitary _ (h3_mem y hy))).1
    calc G (L.deckTransform 3 0 y) = star γ * γ * G (L.deckTransform 3 0 y) := by rw [(Unitary.mem_iff.1 hγu).1, one_mul]
      _ = star γ * (G y * (h * h * h) * star (G (L.deckTransform 3 0 y))) * G (L.deckTransform 3 0 y) := by rw [hK3 y hy]
      _ = star γ * G y * (h * h * h) * (star (G (L.deckTransform 3 0 y)) * G (L.deckTransform 3 0 y)) := by simp only [mul_assoc]
      _ = _ := by rw [hu', mul_one]
  have hactγ : ∀ w, bifundamentalDoubletFirstRep.groupAction γ w = -w := fun w => by
    rw [hγdef, bifundamentalDoubletFirstRep_groupAction_mul, groupAction_eq_one_of_mem_ineffectiveKernel hγ3]; exact groupAction_centralSignFlip w
  have hactγs : ∀ w, bifundamentalDoubletFirstRep.groupAction (star γ) w = -w := fun w => by
    rw [hγdef, star_mul, bifundamentalDoubletFirstRep_groupAction_mul, star_centralSignFlip, groupAction_centralSignFlip, groupAction_eq_one_of_mem_ineffectiveKernel ((ineffectiveKernel_properties.2.2 γ3 hγ3).1)]; rfl
  have hdzdm : ∀ y, L.screwMotion (L.translation y) = L.translation (L.screwMotion y) := fun y => by
    simp only [DeckLattice.screwMotion, DeckLattice.translation, deckTransform_deckTransform, add_zero, zero_add]
  have hdz3 : ∀ y, L.screwMotion (L.deckTransform 3 0 y) = L.deckTransform 3 0 (L.screwMotion y) := fun y => by
    simp only [DeckLattice.screwMotion, deckTransform_deckTransform]; norm_num
  have haper : ∀ x ∈ tube ρ, a (L.deckTransform 3 0 x) = a x ∧ a (L.translation x) = a x := by
    intro x hx
    constructor
    · simp only [hadef]
      rw [hdz3, hG3 x hx, hG3 _ (hz_mem x hx)]
      exact central_unitary_conj_mul_star_eq hγu hγc hhhh (by simp only [mul_assoc])
    · simp only [hadef]
      rw [hdzdm, hGm x hx, hGm _ (hz_mem x hx), star_mul, star_star,
        show star γm * G x * h * (star (G (L.screwMotion x)) * γm) = star γm * (G x * h * star (G (L.screwMotion x))) * γm by
          simp only [mul_assoc], star_mul_mul_self_of_central hγmu hγmc']
  have hper : ∀ x ∈ tube ρ, fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c (L.deckTransform 3 0 x) = fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c x ∧
      fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c (L.translation x) = fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c x := by
    intro x hx
    constructor
    · have hg := gaugeTransform_mulTranslateMap_one_eq hG (A := potentialPart c) (κ := star γ) (m := h * h * h) (a := 3 * L.screwShift) (b := 0)
        (Unitary.star_mem hγu) (star_mul_comm_of_central hγc) hhhh
        (fun y hy => by rw [← deckTransform_three_zero_eq_mulTranslateMap]; exact hG3 y hy)
        (fun y hy i => by
          rw [← deckTransform_three_zero_eq_mulTranslateMap, potentialPart_eq_adjointAction_deckTransform_three hh hE hy i, ← adjointAction_mul, (Unitary.mem_iff.1 hhhh).1, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl) hx
      rw [← deckTransform_three_zero_eq_mulTranslateMap] at hg
      have hP : bifundamentalDoubletFirstRep.groupAction (h * h * h) (c (L.deckTransform 3 0 x)).snd = -(c x).snd := by
        have := spinorPart_eq_neg_groupAction_deckTransform_three hh hE hx; simp only [spinorPart] at this; rw [this, neg_neg]
      simp only [fieldGaugeTransform]
      rw [hg, hG3 x hx, bifundamentalDoubletFirstRep_groupAction_mul, bifundamentalDoubletFirstRep_groupAction_mul, hP, map_neg, hactγs, neg_neg]
    · have hg := gaugeTransform_mulTranslateMap_one_eq hG (A := potentialPart c) (κ := star γm) (m := 1) (a := 0) (b := L.translationPeriod)
        (Unitary.star_mem hγmu) (star_mul_comm_of_central hγmc') (one_mem _)
        (fun y hy => by rw [← translation_eq_mulTranslateMap, mul_one]; exact hGm y hy)
        (fun y hy i => by
          rw [← translation_eq_mulTranslateMap, star_one, InfinitesimalGaugeAlgebra.adjointAction_one]; simp only [potentialPart]; rw [← (hE y hy).2]; rfl) hx
      rw [← translation_eq_mulTranslateMap] at hg
      simp only [fieldGaugeTransform]
      rw [hg, hGm x hx, ← (hE x hx).2, bifundamentalDoubletFirstRep_groupAction_mul, groupAction_eq_one_of_mem_ineffectiveKernel ((ineffectiveKernel_properties.2.2 γm hγm).1)]; rfl
  refine ⟨G, a, ⟨hG, fun x _ => rfl, hbase, ⟨γm, hγm, hgm⟩, ⟨γ, hγu, ?_, hP3⟩, haper, hper⟩,
    ⟨fun x hx => hR x hx, fun δ' μ => hsl δ' μ⟩⟩
  exact ContinuousLinearMap.ext fun w => by rw [hactγ]; rfl

end TubeNormalForm

theorem normalFormExists [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] [Fact LocallyConstantCocycleIsCoboundary] : NormalFormExists := TubeNormalForm.normalFormExists_holds

instance instFactNormalFormExists [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] [Fact LocallyConstantCocycleIsCoboundary] :
    Fact NormalFormExists := ⟨normalFormExists⟩

end MonopoleEquations
