import FourManifoldQuotient.RankSumHomology.AlternatingRankSumStatements
import FourManifoldQuotient.EtaleQuotientGluing.GluedClosedManifold

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section
namespace FourManifoldQuotient

def GenericLocusAlternatingRankSumTwo : Prop := HasAlternatingRankSum ↥genericLocus 2

end FourManifoldQuotient
