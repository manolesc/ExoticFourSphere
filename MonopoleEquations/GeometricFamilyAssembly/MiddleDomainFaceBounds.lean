import MonopoleEquations.GeometricFamilyAssembly.DepthRampLogNormBounds
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.GluedDepthEstimates
open MonopoleEquations.BubbleGluing

variable {c : ConstantChoice} {g : GluingData}

theorem neg_lt_logNorm_fst_of_mem_middleDomain (h : ConstantGluingHypotheses c g) (D : TubeFace) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D) (hu : g.normalizedTubeChart D p ∈ g.middleDomain) :
    -(g.depth / 1000) < logNorm p.1 := by
  have hL := depth_pos h
  have := ((h.normalizedTubeChart_mem_middleDomain_iff D p hp).1 hu).1
  rw [logNorm_eq_scaledLogNorm_mul g hL p.1]
  have hℓ : 0 < g.depth / 1000 := by positivity
  nlinarith

theorem middleDomain_bounds_vertical_faces (h : ConstantGluingHypotheses c g) (D : TubeFace) (hD : D = .vertical ∨ D = .verticalDeck ∨ D = .verticalInv) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D)
    (hu : g.normalizedTubeChart D p ∈ g.middleDomain) :
    -(g.depth / 1000) < 3 / 4 * logNorm (transitionAtZero p.2) + 500 * (g.depth / 1000) + logNorm p.1 ∧
    -(g.depth / 1000) < logNorm p.1 / 2 + 3 / 8 * logNorm (localCoordAtOne p.2) + 250 * (g.depth / 1000) := by
  have hL := depth_pos h
  have hℓ : 0 < g.depth / 1000 := by positivity
  obtain ⟨-, hj⟩ := (h.normalizedTubeChart_mem_middleDomain_iff D p hp).1 hu
  have e0 := (hj 0).1
  have e2 := (hj 2).1
  rw [logNorm_eq_scaledLogNorm_mul g hL p.1, logNorm_eq_scaledLogNorm_mul g hL (transitionAtZero p.2), logNorm_eq_scaledLogNorm_mul g hL (localCoordAtOne p.2)]
  rcases hD with rfl | rfl | rfl <;> simp [neighborLogRadius, GluingData.neighborOffset] at e0 e2 <;> constructor <;> nlinarith

theorem middleDomain_bounds_verticalInvDeck (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .verticalInvDeck) (hu : g.normalizedTubeChart .verticalInvDeck p ∈ g.middleDomain) :
    -(g.depth / 1000) < 3 / 4 * logNorm (transitionAtInfinity p.2) + 500 * (g.depth / 1000) + logNorm p.1 ∧
    -(g.depth / 1000) < logNorm p.1 / 2 + 3 / 8 * logNorm (localCoordAtOne p.2) + 250 * (g.depth / 1000) := by
  have hL := depth_pos h
  have hℓ : 0 < g.depth / 1000 := by positivity
  obtain ⟨-, hj⟩ := (h.normalizedTubeChart_mem_middleDomain_iff .verticalInvDeck p hp).1 hu
  have e1 := (hj 1).1
  have e2 := (hj 2).1
  rw [logNorm_eq_scaledLogNorm_mul g hL p.1, logNorm_eq_scaledLogNorm_mul g hL (transitionAtInfinity p.2), logNorm_eq_scaledLogNorm_mul g hL (localCoordAtOne p.2)]
  simp [neighborLogRadius, GluingData.neighborOffset] at e1 e2
  constructor <;> nlinarith

theorem middleDomain_bounds_horizontal_faces (h : ConstantGluingHypotheses c g) (D : TubeFace) (hD : D = .horizontal ∨ D = .horizontalNegDeck) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D)
    (hu : g.normalizedTubeChart D p ∈ g.middleDomain) :
    -(g.depth / 1000) < logNorm p.2 + 500 * (g.depth / 1000) ∧
    -(g.depth / 1000) < 250 * (g.depth / 1000) - 3 / 4 * logNorm p.2 + logNorm p.1 / 4 := by
  have hL := depth_pos h
  have hℓ : 0 < g.depth / 1000 := by positivity
  obtain ⟨-, hj⟩ := (h.normalizedTubeChart_mem_middleDomain_iff D p hp).1 hu
  have e0 := (hj 0).1
  have e1 := (hj 1).1
  rw [logNorm_eq_scaledLogNorm_mul g hL p.1, logNorm_eq_scaledLogNorm_mul g hL p.2]
  rcases hD with rfl | rfl <;> simp [neighborLogRadius, GluingData.neighborOffset] at e0 e1 <;> constructor <;> nlinarith

theorem middleDomain_bounds_horizontalDeck (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (hu : g.normalizedTubeChart .horizontalDeck p ∈ g.middleDomain) :
    -(g.depth / 1000) < logNorm p.2 + 500 * (g.depth / 1000) ∧ -(g.depth / 1000) < 500 * (g.depth / 1000) - logNorm p.2 ∧
    -(g.depth / 1000) < logNorm (localCoordAtOne p.2) + 1000 * (g.depth / 1000) := by
  have hL := depth_pos h
  have hℓ : 0 < g.depth / 1000 := by positivity
  obtain ⟨-, hj⟩ := (h.normalizedTubeChart_mem_middleDomain_iff .horizontalDeck p hp).1 hu
  have e0 := (hj 0).1
  have e1 := (hj 1).1
  have e2 := (hj 2).1
  rw [logNorm_eq_scaledLogNorm_mul g hL p.2, logNorm_eq_scaledLogNorm_mul g hL (localCoordAtOne p.2)]
  simp [neighborLogRadius, GluingData.neighborOffset] at e0 e1 e2
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem middleDomain_bounds_horizontalNeg (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (hu : g.normalizedTubeChart .horizontalNeg p ∈ g.middleDomain) :
    -(g.depth / 1000) < 3 / 4 * logNorm p.2 + 250 * (g.depth / 1000) + logNorm p.1 / 4 ∧
    -(g.depth / 1000) < 250 * (g.depth / 1000) - 3 / 4 * logNorm p.2 + logNorm p.1 / 4 ∧
    -(g.depth / 1000) < logNorm (localCoordAtOne p.2) + 1000 * (g.depth / 1000) := by
  have hL := depth_pos h
  have hℓ : 0 < g.depth / 1000 := by positivity
  obtain ⟨-, hj⟩ := (h.normalizedTubeChart_mem_middleDomain_iff .horizontalNeg p hp).1 hu
  have e0 := (hj 0).1
  have e1 := (hj 1).1
  have e2 := (hj 2).1
  rw [logNorm_eq_scaledLogNorm_mul g hL p.1, logNorm_eq_scaledLogNorm_mul g hL p.2, logNorm_eq_scaledLogNorm_mul g hL (localCoordAtOne p.2)]
  simp [neighborLogRadius, GluingData.neighborOffset] at e0 e1 e2
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

end MonopoleEquations.GluedDepthEstimates
