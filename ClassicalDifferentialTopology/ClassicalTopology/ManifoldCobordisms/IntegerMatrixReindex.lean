import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.TransvectionProduct

open Matrix

namespace ClassicalDifferentialTopology.ClassicalTopology.IntegerMatrix

variable {ι ι' κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

omit [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] in
@[simp] lemma reindexEquiv_c (e : κ ≃ κ') (t : TransvectionStruct κ ℤ) : (t.reindexEquiv e).c = t.c := rfl

end ClassicalDifferentialTopology.ClassicalTopology.IntegerMatrix
