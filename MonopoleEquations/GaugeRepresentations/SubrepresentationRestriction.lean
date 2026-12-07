import MonopoleEquations.GaugeRepresentations.SummandMomentMaps
import MonopoleEquations.GaugeRepresentations.UnitChargeBlocks
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open BifundamentalSubrepresentations

theorem trifundamentalRepValidAndMomentNormSq [Fact TrifundamentalMomentNormSqSum] : TrifundamentalRepValidAndMomentNormSq := ⟨trifundamentalRep_isQuaternionicUnitary, trifundamentalRep_weightedMomentMapNormSq_one Fact.out⟩

theorem repsRestrictToSubreps : RepsRestrictToSubreps :=
  ⟨fun g v => ⟨bifundamentalDoubletFirstRep_groupAction_inl g v, bifundamentalDoubletSecondRep_groupAction_inl g v⟩,
   fun v k => ⟨fun p => ⟨(bifundamentalDoubletFirstRep_momentMap_inl v k).1 p, (bifundamentalDoubletSecondRep_momentMap_inl v k).1 p⟩, (bifundamentalDoubletFirstRep_momentMap_inl v k).2.1, (bifundamentalDoubletSecondRep_momentMap_inl v k).2.1,
     (bifundamentalDoubletFirstRep_momentMap_inl v k).2.2, (bifundamentalDoubletSecondRep_momentMap_inl v k).2.2⟩,
   fun g v => bifundamentalTrifundamentalRep_groupAction_inr g v,
   fun v k => bifundamentalTrifundamentalRep_momentMap_inr v k⟩

instance instFactTrifundamentalRepValidAndMomentNormSq [Fact TrifundamentalMomentNormSqSum] : Fact TrifundamentalRepValidAndMomentNormSq := ⟨trifundamentalRepValidAndMomentNormSq⟩
instance instFactRepsRestrictToSubreps : Fact RepsRestrictToSubreps := ⟨repsRestrictToSubreps⟩
end MonopoleEquations
