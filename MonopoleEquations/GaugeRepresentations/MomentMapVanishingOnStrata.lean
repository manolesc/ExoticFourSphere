import MonopoleEquations.GaugeRepresentations.QuaternionRightMatrixAction
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations

theorem momentMapVanishingOnStrata [Fact BifundamentalDoubletFirstRepMomentMapEq] [Fact BifundamentalDoubletSecondRepMomentMapEq] [Fact BifundamentalTrifundamentalRepMomentMapEq] : MomentMapVanishingOnStrata := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v k j hv
    obtain ⟨_, h2, h3, _⟩ := (Fact.out : BifundamentalDoubletFirstRepMomentMapEq) v k
    rw [h2 j, h3]
    simp [bifundamentalMomentSecond, bifundamentalMomentCircle, hv]
  · intro v k j hv
    obtain ⟨h1, _, h3, _⟩ := (Fact.out : BifundamentalDoubletSecondRepMomentMapEq) v k
    rw [h1 j, h3]
    simp [bifundamentalMomentFirst, bifundamentalMomentCircle, quaternionMomentMatrix, hv]
  · intro v k j hv
    obtain ⟨_, _, h3, _⟩ := (Fact.out : BifundamentalTrifundamentalRepMomentMapEq) v k
    rw [h3 j]
    simp [trifundamentalMomentThird, hv]
  · intro v k hv
    obtain ⟨_, _, _, h4⟩ := (Fact.out : BifundamentalTrifundamentalRepMomentMapEq) v k
    rw [h4]
    simp [bifundamentalMomentCircle, hv]

instance instFactMomentMapVanishingOnStrata [Fact BifundamentalDoubletFirstRepMomentMapEq] [Fact BifundamentalDoubletSecondRepMomentMapEq] [Fact BifundamentalTrifundamentalRepMomentMapEq] :
    Fact MomentMapVanishingOnStrata := ⟨momentMapVanishingOnStrata⟩

end MonopoleEquations
