import MonopoleEquations.APrioriEstimates.LocalUnitaryGaugeExistenceUniqueness
import MonopoleEquations.APrioriEstimates.GaugeInvariantsOfLocalEquivalence
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
open LocalUnitaryGauge

theorem localUnitaryGaugeExistsUnique_holds [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact BifundamentalDoubletFirstRepKernel] [Fact DoubletFirstMomentNormSqDecomp] [Fact CurvatureGaugeCovariant] [Fact GaugeInvarianceProperties]
    [Fact SeedAndUnitaryGaugeReduction] : LocalUnitaryGaugeExistsUnique := by
  intro δ₀ n hT D f hok hf
  exact ⟨exists_isUnitaryGauge_locEq hT D f hok hf, eq_on_of_isUnitaryGauge_of_isLocallyGaugeEquivalent hT D f hok, gaugeInvariants_of_isLocallyGaugeEquivalent hT D f hok⟩

instance instFactLocalUnitaryGaugeExistsUnique
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact BifundamentalDoubletFirstRepKernel] [Fact DoubletFirstMomentNormSqDecomp] [Fact CurvatureGaugeCovariant] [Fact GaugeInvarianceProperties] [Fact SeedAndUnitaryGaugeReduction] :
    Fact LocalUnitaryGaugeExistsUnique := ⟨localUnitaryGaugeExistsUnique_holds⟩

end MonopoleEquations
