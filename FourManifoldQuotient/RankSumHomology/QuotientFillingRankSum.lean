import FourManifoldQuotient.RankSumHomology.FillingDoubleCoverCoveringMap

namespace FourManifoldQuotient

theorem quotientFillingAlternatingRankSum_of_facts [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] [Fact DoubleCoverAlternatingRankSum] : QuotientFillingAlternatingRankSum :=
  ⟨fun X _ _ _ => FillingDoubleCover.hasFiniteHomology_and_truncatedAlternatingRankSum_eq Fact.out X,
    fun _ _ _ _ _ _ _ _ _ _ Fl n hX =>
      FillingDoubleCover.hasAlternatingRankSum_of_quotientFilling Fact.out Fact.out Fact.out Fact.out Fl n hX⟩

instance instFactQuotientFillingAlternatingRankSum
    [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] [Fact DoubleCoverAlternatingRankSum] : Fact QuotientFillingAlternatingRankSum :=
  ⟨quotientFillingAlternatingRankSum_of_facts⟩

end FourManifoldQuotient
