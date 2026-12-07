import MonopoleEquations.CollarDepthCharts.DepthFunctionProperties
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.DepthFunction
open MonopoleEquations.BubbleGluing

theorem depth_add_eq_logConformalFactor_of_horizontalDeck (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (hs : 0 ≤ c.initialDepth) (hk : g.params = c.parameters) (hPc : TubeAtlas c.parameters)
    (hdom : ∀ (D : TubeFace) (p : ComplexTwoSpace), p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → c.initialDepth - 1 ≤ tubeLogWeight (depthThreshold c.parameters) D p → p ∈ tubeDomain c.parameters D)
    (hLam : DepthFunctionProperties c) (hadm : g.IsAdmissible) (hX : MemMiddleDomainIffTubeCoords) (hL : 0 < g.depth) (hbe : IsAdmissibleBaseDepth c g be)
    (h0eq : ∀ j, ∀ z ∈ g.sheetRegion j, piecewiseDepth c g z = horizontalPosDepth c g (exp (z - j * g.depth)))
    (hK1 : 3 * (c.initialDepth + 1) / 2 + 1 ≤ sixteenthRoot g.depth / 2) (hK2 : 2 * (2 * c.initialDepth + 3) ≤ sixteenthRoot g.depth / 2)
    (x : RealFourSpace) (a : LabeledPiece × ComplexTwoSpace) (hMt : a.2 ∈ g.middleDomain) (ha1 : a.1 = (.middle, true)) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (j : ℤ)
    (htub : g.normalizedTubeChart .horizontalDeck p = a.2) (hw : p.2 = exp ((expChart x).2 - j * g.depth))
    (hy : (expChart x).1 = p.1 * exp (π * g.twists.areaTwist (g.areaCoord (logNorm p.2)) * I))
    (hbig : sixteenthRoot g.depth / 2 < logConformalFactor c g x ∨ sixteenthRoot g.depth / 2 < c.depth .horizontalNeg a.2 + c.depth .horizontalDeck a.2) :
    c.depth .horizontalNeg a.2 + c.depth .horizontalDeck a.2 = logConformalFactor c g x ∧
      (a.1.2 = false → c.depth .verticalDeck a.2 + c.depth .verticalInvDeck a.2 = be (secondComplexCoordinate x) ∧ c.depth .horizontalDeck a.2 = 0) ∧
      (a.1.2 = true → be (secondComplexCoordinate x) = 0 ∧ c.depth .horizontalNeg a.2 = 0) ∧
      ∃ p ∈ c.deepLocus (if a.1.2 then .horizontalDeck else .horizontalNeg), tubeChart c.parameters (if a.1.2 then .horizontalDeck else .horizontalNeg) p = a.2 ∧
        tubeLogWeight c.initialDepth (if a.1.2 then .horizontalDeck else .horizontalNeg) p = logConformalFactor c g x := by
  set P := g.fromNormalized .horizontalDeck p with hPdef
  have hPd : P ∈ tubeDomain c.parameters .horizontalDeck := hk ▸ hp.2.2
  obtain ⟨hP1, -, hsnd_ne, hP3⟩ := id hPd
  have hB : secondComplexCoordinate x ∈ g.sheetRegion j := mem_sheetRegion_of_tubeChart_mem_middleDomain g hadm hX hL p hp (by rw [htub]; exact hMt) (secondComplexCoordinate x) j hw
  have hlg : logNorm p.1 = x 0 := by
    rw [← logNorm_expChart_fst x, hy]; simp [logNorm, Complex.norm_exp]
  have hraw : tubeLogWeight c.initialDepth .horizontalDeck P = logConformalFactor c g x := by
    rw [tubeLogWeight_fromNormalized_horizontalDeck g _ p hP1, logConformalFactor, h0eq j _ hB]; simp only [horizontalPosDepth]; rw [← hlg]
    have : exp (secondComplexCoordinate x - j * g.depth) = p.2 := hw.symm
    rw [this]
  have hta : tubeChart c.parameters .horizontalDeck P = a.2 := by rw [← hk]; exact htub
  obtain ⟨hDeep, h13z⟩ := mem_deepLocus_and_depth_eq_zero_of_lt c hs hPc hdom hLam .horizontalDeck .horizontalNeg rfl
    (fun p' hp' P' hP' h => tubeChart_horizontalNeg_ne_horizontalDeck c.parameters hPc p' hp' P' hP' h) P hPd hP1 hsnd_ne hP3 (by rw [hta]; exact hMt.1)
    (sixteenthRoot g.depth / 2) hK1 hK2 (by
      rw [hraw, hta]; rcases hbig with h | h
      · exact Or.inl h
      · right; linarith [h])
  obtain ⟨hl23, -, -⟩ := (hLam .horizontalDeck).2.1 P hDeep
  rw [hta] at hl23 h13z
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h13z, hl23, hraw]; ring
  · intro h; rw [ha1] at h; simp at h
  · intro _; exact ⟨(hbe.eq_zero_of_mem_sheetRegion j _ hB).2, h13z⟩
  · rw [ha1]; exact ⟨P, hDeep, hta, hraw⟩

theorem depth_add_eq_logConformalFactor_of_horizontalNeg (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (hs : 0 ≤ c.initialDepth) (hk : g.params = c.parameters) (hPc : TubeAtlas c.parameters)
    (hdom : ∀ (D : TubeFace) (p : ComplexTwoSpace), p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → c.initialDepth - 1 ≤ tubeLogWeight (depthThreshold c.parameters) D p → p ∈ tubeDomain c.parameters D)
    (hLam : DepthFunctionProperties c) (hadm : g.IsAdmissible) (hX : MemMiddleDomainIffTubeCoords) (hL : 0 < g.depth) (hbe : IsAdmissibleBaseDepth c g be)
    (h0eq : ∀ j k, ∀ z ∈ g.latticeDiskRegion j k, piecewiseDepth c g z = horizontalNegDepth c g (z - g.torusLattice j k))
    (hK1 : 3 * (c.initialDepth + 1) / 2 + 1 ≤ sixteenthRoot g.depth / 2) (hK2 : 2 * (2 * c.initialDepth + 3) ≤ sixteenthRoot g.depth / 2)
    (x : RealFourSpace) (a : LabeledPiece × ComplexTwoSpace) (hMt : a.2 ∈ g.middleDomain) (ha1 : a.1 = (.middle, false)) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalNeg)
    (j k : ℤ) (htub : g.normalizedTubeChart .horizontalNeg p = a.2) (hn : ‖(expChart x).2 - g.torusLattice j k‖ < 1)
    (hw : p.2 = g.horizontalNegBaseCoord (localCoordAtOne (exp ((expChart x).2 - g.torusLattice j k)))) (hy : (expChart x).1 = conj p.1) (hz : secondComplexCoordinate x ∈ g.cuspComplement)
    (hbig : sixteenthRoot g.depth / 2 < logConformalFactor c g x ∨ sixteenthRoot g.depth / 2 < c.depth .horizontalNeg a.2 + c.depth .horizontalDeck a.2) :
    c.depth .horizontalNeg a.2 + c.depth .horizontalDeck a.2 = logConformalFactor c g x ∧
      (a.1.2 = false → c.depth .verticalDeck a.2 + c.depth .verticalInvDeck a.2 = be (secondComplexCoordinate x) ∧ c.depth .horizontalDeck a.2 = 0) ∧
      (a.1.2 = true → be (secondComplexCoordinate x) = 0 ∧ c.depth .horizontalNeg a.2 = 0) ∧
      ∃ p ∈ c.deepLocus (if a.1.2 then .horizontalDeck else .horizontalNeg), tubeChart c.parameters (if a.1.2 then .horizontalDeck else .horizontalNeg) p = a.2 ∧
        tubeLogWeight c.initialDepth (if a.1.2 then .horizontalDeck else .horizontalNeg) p = logConformalFactor c g x := by
  set P := g.fromNormalized .horizontalNeg p with hPdef
  have hPd : P ∈ tubeDomain c.parameters .horizontalNeg := hk ▸ hp.2.2
  obtain ⟨hP1, -, hsnd_ne, hP3⟩ := id hPd
  have hB : secondComplexCoordinate x ∈ g.latticeDiskRegion j k := mem_latticeDiskRegion_of_tubeChart_mem_middleDomain g hadm hX hL p hp (by rw [htub]; exact hMt) (secondComplexCoordinate x) j k hz hn hw
  have hlg : logNorm p.1 = x 0 := by
    rw [← logNorm_expChart_fst x, hy]; simp [logNorm]
  have hP2eq : P.2 = g.twistedBaseCoord (secondComplexCoordinate x - g.torusLattice j k) := by
    show p.2 * _ = _
    rw [hw]; rfl
  have hraw : tubeLogWeight c.initialDepth .horizontalNeg P = logConformalFactor c g x := by
    rw [tubeLogWeight_fromNormalized_horizontalNeg g _ p hP1, logConformalFactor, h0eq j k _ hB, hP2eq]; simp only [horizontalNegDepth]; rw [← hlg, hw]; rfl
  have hta : tubeChart c.parameters .horizontalNeg P = a.2 := by rw [← hk]; exact htub
  obtain ⟨hDeep, h23z⟩ := mem_deepLocus_and_depth_eq_zero_of_lt c hs hPc hdom hLam .horizontalNeg .horizontalDeck rfl
    (fun p' hp' P' hP' h => tubeChart_horizontalNeg_ne_horizontalDeck c.parameters hPc P' hP' p' hp' h.symm) P hPd hP1 hsnd_ne hP3 (by rw [hta]; exact hMt.1)
    (sixteenthRoot g.depth / 2) hK1 hK2 (by rw [hraw, hta]; exact hbig)
  obtain ⟨hl13, hnb, -⟩ := (hLam .horizontalNeg).2.1 P hDeep
  have e0 := hnb 0
  have e1 := hnb 1
  rw [hta] at hl13 h23z e0 e1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h23z, hl13, hraw]; ring
  · intro _
    refine ⟨?_, h23z⟩
    rw [(hbe.eq_of_mem_latticeDiskRegion j k _ hB), ← hP2eq]
    simp only [ConstantChoice.triangularEndDepthSum, Fin.sum_univ_three, cornerInTriangle]
    simp only [neighborFace] at e0 e1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, if_true, if_false] at e0 e1 ⊢
    rw [e0, e1]; simp; ring
  · intro h; rw [ha1] at h; simp at h
  · rw [ha1]; exact ⟨P, hDeep, hta, hraw⟩

end MonopoleEquations.DepthFunction
