import MonopoleEquations.CuspNeckDensities.ModulusChangeOfProfilePunctures
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.RadialNeckRescaleTransplant

theorem modulusTransitionPropertiesHold [Fact NeckRescalingFamilyProperties] [Fact TwoArtanhHalfProperties] [Fact LatticeTransplantSmoothFamily] [Fact SmoothDiffeoFamilyClosure] [Fact PunctureEstimatesHold] : ModulusTransitionPropertiesHold := by
  intro P hP
  have hN : NeckRescalingFamilyProperties := Fact.out
  have hA : TwoArtanhHalfProperties := Fact.out
  have hL := @Fact.out LatticeTransplantSmoothFamily _
  have hD := @Fact.out SmoothDiffeoFamilyClosure _
  have hPu : PunctureEstimatesHold := Fact.out
  have hG : IsNeckCoordinate P.profile P.profileInv := hP.isNeckCoordinate
  have e : ∀ l l', P.modulusChange l l' = modulusChangeOfProfile P.profile P.profileInv l l' := fun _ _ => rfl
  exact
  { isSmoothDiffeomorphFamily := isSmoothDiffeomorphFamily_modulusChangeOfProfile hN hG hA hD hL
    modulusChange_comp := fun l l' l'' hl hl' hl'' z =>
      ⟨modulusChangeOfProfile_comp hN hG hA hD hL hl hl' hl'' z, modulusChangeOfProfile_self hN hG hA hD hL hl hl z⟩
    map_add_latticePoint := fun l l' hl hl' z j k => modulusChangeOfProfile_add_latticePoint hN hG hA hD hL hl hl' z j k
    map_near_latticePoint := fun l l' hl hl' z j k =>
      ⟨⟨fun h => (modulusChangeOfProfile_of_norm_sub_latticePoint_lt_one hN hG hA hD hL hl hl' h).2.1, fun h => by
          have := (modulusChangeOfProfile_of_norm_sub_latticePoint_lt_one hN hG hA hD hL hl' hl h).2.1
          rwa [e, modulusChangeOfProfile_swap_apply_apply hN hG hA hD hL hl hl'] at this⟩,
        fun h => ⟨(modulusChangeOfProfile_of_norm_sub_latticePoint_lt_one hN hG hA hD hL hl hl' h).1, (modulusChangeOfProfile_of_norm_sub_latticePoint_lt_one hN hG hA hD hL hl hl' h).2.2⟩⟩
    eq_stripNeckRescale_of_far := fun l l' hl hl' z h => modulusChangeOfProfile_eq_stripNeckRescale_of_le_norm hN hG hA hD hL hl hl' h
    map_latticeIndex := fun l l' hl hl' z =>
      ⟨(latticeIndex_modulusChangeOfProfile hN hG hA hD hL hl hl' z).1, (latticeIndex_modulusChangeOfProfile hN hG hA hD hL hl hl' z).2.1,
        (latticeIndex_modulusChangeOfProfile hN hG hA hD hL hl hl' z).2.2, onBubbleSide_modulusChangeOfProfile_iff hN hG hA hD hL hl hl' z,
        modulusChangeOfProfile_mem_offPunctures_iff hN hG hA hD hL hl hl' hPu z⟩
    map_neg_conj_and_neg := fun l l' hl hl' z => modulusChangeOfProfile_neg_conj hN hG hA hD hL hl hl' z
    twistCoordOfLog_map_of_deep := fun l l' hl hl' z h1 h2 => twistCoordOfLog_modulusChangeOfProfile hN hG hA hD hL hl hl' h1 h2
    eq_self_of_shallow := fun l l' hl hl' z h1 h2 h3 => modulusChangeOfProfile_eq_self_of_abs_re_le hN hG hA hD hL hl hl' h1 h2 h3 }

instance instFactNormEstimatesHold [Fact NeckRescalingFamilyProperties] [Fact TwoArtanhHalfProperties]
    [Fact LatticeTransplantSmoothFamily] [Fact SmoothDiffeoFamilyClosure] [Fact PunctureEstimatesHold] : Fact ModulusTransitionPropertiesHold := ⟨modulusTransitionPropertiesHold⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
