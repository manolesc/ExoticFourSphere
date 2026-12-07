import MonopoleEquations.QuotientGluingModel.HorizontalGluingCrossingCoords
import MonopoleEquations.QuotientGluingModel.ExtendedCoverCoordinates
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ExtendedCoverInjectivity
open MonopoleEquations.BubbleGluing FourManifoldQuotient.LogNormEstimates

variable (g : GluingData)

def InTubeImage (D : TubeFace) (u : ComplexTwoSpace) : Prop := ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u

def IsMiddleHorizontalTubePoint (b : LabeledPiece × ComplexTwoSpace) : Prop := b.1.1 = .middle ∧ b.2 ∈ g.middleDomain ∧ (InTubeImage g .horizontalDeck b.2 ∨ InTubeImage g .horizontalNeg b.2)

def LabelMatchesDeckTube (b : LabeledPiece × ComplexTwoSpace) : Prop := (b.1.2 = true ↔ InTubeImage g .horizontalDeck b.2)

def SameModLattice (y y' : ComplexTwoSpace) : Prop := y'.1 = y.1 ∧ ∃ j k : ℤ, y'.2 = y.2 + g.torusLattice j k

theorem sameModLattice_symm {y y' : ComplexTwoSpace} (h : SameModLattice g y y') : SameModLattice g y' y := by
  obtain ⟨h1, j, k, h2⟩ := h
  refine ⟨h1.symm, -j, -k, ?_⟩
  rw [h2, add_assoc, torusLattice_add]; simp [GluingData.torusLattice]

theorem false_of_inTubeImage_of_not_neighbor (hB : g.TubeNeighborProperties) {D D' : TubeFace} (hne : D ≠ D') (hn : ∀ j, neighbor D j ≠ D') {u : ComplexTwoSpace}
    (h : InTubeImage g D u) (h' : InTubeImage g D' u) : False := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨p', hp', he⟩ := h'
  exact normalizedTubeChart_ne_of_not_neighbor g hB hne hn hp hp' he.symm

theorem false_of_inTubeImage_horizontalDeck_horizontalNeg (hB : g.TubeNeighborProperties) {u : ComplexTwoSpace} (h : InTubeImage g .horizontalDeck u) (h' : InTubeImage g .horizontalNeg u) : False :=
  false_of_inTubeImage_of_not_neighbor g hB (by decide) (by decide) h h'

theorem middleTubePoint_and_label_of_hasExtendedCoverCoords (hB : g.TubeNeighborProperties) {y : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace} (h : g.HasExtendedCoverCoords y a) : IsMiddleHorizontalTubePoint g a ∧ LabelMatchesDeckTube g a := by
  rcases h with ⟨hm, ⟨ha, p, hp, j, hpa, -⟩ | ⟨ha, p, hp, j, k, hpa, -⟩⟩
  · refine ⟨⟨by rw [ha], hm, Or.inl ⟨p, hp, hpa⟩⟩, ?_⟩
    unfold LabelMatchesDeckTube; rw [ha]; simp only [true_iff]; exact ⟨p, hp, hpa⟩
  · refine ⟨⟨by rw [ha], hm, Or.inr ⟨p, hp, hpa⟩⟩, ?_⟩
    unfold LabelMatchesDeckTube; rw [ha]; simp only [Bool.false_eq_true, false_iff]
    exact fun h' => false_of_inTubeImage_horizontalDeck_horizontalNeg g hB h' ⟨p, hp, hpa⟩

theorem exists_horizontal_tube_preimage_of_hasExtendedCoverCoords {y : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace} (h : g.HasExtendedCoverCoords y a) : ∃ D : TubeFace, (D = .horizontalNeg ∨ D = .horizontalDeck) ∧
    ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = a.2 ∧ g.scaledLogNorm y.1 = g.scaledLogNorm p.1 := by
  rcases h with ⟨-, ⟨-, p, hp, j, hpa, -, hy1⟩ | ⟨-, p, hp, j, k, hpa, -, -, hy1⟩⟩
  · refine ⟨.horizontalDeck, Or.inr rfl, p, hp, hpa, ?_⟩
    rw [hy1]; simp [GluingData.scaledLogNorm, logNorm, Complex.norm_exp]
  · refine ⟨.horizontalNeg, Or.inl rfl, p, hp, hpa, ?_⟩
    rw [hy1]; simp [GluingData.scaledLogNorm, logNorm]

theorem sameModLattice_of_hasExtendedCoverCoords (hS : g.NormalizedTubeChartProperties) {y y' : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace} (h : g.HasExtendedCoverCoords y a)
    (h' : g.HasExtendedCoverCoords y' a) : SameModLattice g y y' := by
  rcases h with ⟨-, ⟨ha, p, hp, j, hpa, hp2, hy1⟩ | ⟨ha, p, hp, j, k, hpa, hn, hp2, hy1⟩⟩ <;>
  rcases h' with ⟨-, ⟨ha', p', hp', j', hpa', hp2', hy1'⟩ | ⟨ha', p', hp', j', k', hpa', hn', hp2', hy1'⟩⟩
  · have e : p' = p := hS.injOn_normalizedTubeChart .horizontalDeck hp' hp (hpa'.trans hpa.symm)
    subst e
    refine ⟨by rw [hy1, hy1'], ?_⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hp2'.symm.trans hp2)
    refine ⟨j' - j, n, ?_⟩
    unfold GluingData.torusLattice; push_cast; linear_combination hn
  · rw [ha] at ha'; simp at ha'
  · rw [ha] at ha'; simp at ha'
  · have e : p' = p := hS.injOn_normalizedTubeChart .horizontalNeg hp' hp (hpa'.trans hpa.symm)
    subst e
    refine ⟨by rw [hy1, hy1'], ?_⟩
    have h0 : g.horizontalNegBaseCoord (localCoordAtOne (exp (y.2 - g.torusLattice j k))) ≠ 0 := by rw [← hp2]; exact hp'.1
    have hz := eq_of_horizontalNegBaseCoord_eq g (hp2.symm.trans hp2') h0
    have hw := eq_of_localCoordAtOne_eq hz (exp_add_one_ne_zero_of_norm_lt_one hn) (exp_add_one_ne_zero_of_norm_lt_one hn')
    have := eq_of_exp_eq_of_norm_lt_one hn hn' hw
    refine ⟨j' - j, k' - k, ?_⟩
    unfold GluingData.torusLattice at this ⊢; push_cast; linear_combination -this

end MonopoleEquations.ExtendedCoverInjectivity
