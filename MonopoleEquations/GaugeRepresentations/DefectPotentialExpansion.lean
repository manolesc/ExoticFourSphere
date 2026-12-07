import MonopoleEquations.APrioriEstimates.OrbitTubularNeighborhood
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.DefectPotentialExpansion
open MonopoleEquations

theorem isQuaternionicUnitary_bifundamentalDoubletFirstRep : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

def defectPotential (v : RepresentationSpace) : ℝ := bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings v - 2 * ‖v‖ ^ 2 + 3

def defectPotentialLinearTerm (v w : RepresentationSpace) : ℝ :=
  ∑ k, 4 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap v k), bifundamentalDoubletFirstRep.polarizedMomentMap k v w⟫ - 4 * ⟪v, w⟫
def defectPotentialQuadraticTerm (v w : RepresentationSpace) : ℝ := ∑ k, (4 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap k v w), bifundamentalDoubletFirstRep.polarizedMomentMap k v w⟫ +
  2 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap v k), bifundamentalDoubletFirstRep.momentMap w k⟫) - 2 * ‖w‖ ^ 2
def defectPotentialCubicTerm (v w : RepresentationSpace) : ℝ := ∑ k, 4 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap k v w), bifundamentalDoubletFirstRep.momentMap w k⟫
def defectPotentialQuarticTerm (w : RepresentationSpace) : ℝ := ∑ k, ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap w k), bifundamentalDoubletFirstRep.momentMap w k⟫

theorem momentMap_add_smul (v w : RepresentationSpace) (t : ℝ) (k : Fin 3) :
    bifundamentalDoubletFirstRep.momentMap (v + t • w) k = bifundamentalDoubletFirstRep.momentMap v k + (2 * t) • bifundamentalDoubletFirstRep.polarizedMomentMap k v w + t ^ 2 • bifundamentalDoubletFirstRep.momentMap w k := by
  have hs := isQuaternionicUnitary_bifundamentalDoubletFirstRep.polarizedMomentMap_comm k w v
  simp only [QuaternionicRepresentation.momentMap, map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hs]
  module

theorem inner_couplingScale_add_smul_add_smul (x y z : InfinitesimalGaugeAlgebra 2 2) (t : ℝ) :
    ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (x + (2 * t) • y + t ^ 2 • z), x + (2 * t) • y + t ^ 2 • z⟫ =
      ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings x, x⟫ + t * (4 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings x, y⟫) +
      t ^ 2 * (4 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings y, y⟫ + 2 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings x, z⟫) +
      t ^ 3 * (4 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings y, z⟫) + t ^ 4 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings z, z⟫ := by
  have hs : ∀ a b : InfinitesimalGaugeAlgebra 2 2, ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings b, a⟫ = ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings a, b⟫ := fun a b => by
    rw [InfinitesimalGaugeAlgebra.inner_couplingScale, real_inner_comm]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [hs x y, hs x z, hs y z]
  ring

theorem norm_add_smul_sq (v w : RepresentationSpace) (t : ℝ) :
    ‖v + t • w‖ ^ 2 = ‖v‖ ^ 2 + t * (2 * ⟪v, w⟫) + t ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]; ring

theorem defectPotential_add_smul (v w : RepresentationSpace) (t : ℝ) : defectPotential (v + t • w) =
    defectPotential v + t * defectPotentialLinearTerm v w + t ^ 2 * defectPotentialQuadraticTerm v w + t ^ 3 * defectPotentialCubicTerm v w + t ^ 4 * defectPotentialQuarticTerm w := by
  simp only [defectPotential, QuaternionicRepresentation.weightedMomentMapNormSq_eq_sum_inner, momentMap_add_smul, inner_couplingScale_add_smul_add_smul, norm_add_smul_sq, defectPotentialLinearTerm, defectPotentialQuadraticTerm, defectPotentialCubicTerm, defectPotentialQuarticTerm,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem coeff_linear_eq_zero_of_forall_nonneg {a1 a2 a3 a4 : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t * a1 + t ^ 2 * a2 + t ^ 3 * a3 + t ^ 4 * a4) : a1 = 0 := by
  set f : ℝ → ℝ := fun t => a1 + t * a2 + t ^ 2 * a3 + t ^ 3 * a4 with hf
  have hc : Continuous f := by fun_prop
  have h0 : f 0 = a1 := by simp [hf]
  have ht : Tendsto f (𝓝 0) (𝓝 a1) := h0 ▸ hc.tendsto 0
  have hmul : ∀ t, 0 ≤ t * f t := fun t => by
    have := h t; simp only [hf]; nlinarith
  have hp : 0 ≤ a1 := ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_nhdsWithin_of_forall fun t (htp : t ∈ Ioi 0) => by
      have := hmul t; have htp' : 0 < t := htp; nlinarith)
  have hn : a1 ≤ 0 := le_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Iio 0)))
    (eventually_nhdsWithin_of_forall fun t (htp : t ∈ Iio 0) => by
      have := hmul t; have htp' : t < 0 := htp
      by_contra hh; push Not at hh; nlinarith)
  linarith

theorem coeff_quadratic_nonneg_of_forall_nonneg {a2 a3 a4 : ℝ} (h : ∀ t : ℝ, 0 ≤ t ^ 2 * a2 + t ^ 3 * a3 + t ^ 4 * a4) :
    0 ≤ a2 := by
  set f : ℝ → ℝ := fun t => a2 + t * a3 + t ^ 2 * a4 with hf
  have hc : Continuous f := by fun_prop
  have h0 : f 0 = a2 := by simp [hf]
  have ht : Tendsto f (𝓝 0) (𝓝 a2) := h0 ▸ hc.tendsto 0
  refine ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_nhdsWithin_of_forall fun t (htp : t ∈ Ioi 0) => ?_)
  have htp' : 0 < t := htp
  have := h t
  have e : t ^ 2 * a2 + t ^ 3 * a3 + t ^ 4 * a4 = t ^ 2 * f t := by simp only [hf]; ring
  rw [e] at this
  exact (mul_nonneg_iff_of_pos_left (pow_pos htp' 2)).mp this

theorem doubletFirstDefect_one_three_eq (v : RepresentationSpace) : doubletFirstDefect 1 3 v = bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings v - ‖v‖ ^ 4 / 3 := by
  have := (MonopoleEquations.QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp 1 3 v).1
  have e : firstRepCouplings = doubletCouplings 1 3 := rfl
  rw [e]; linarith

theorem doubletFirstDefect_nonneg (v : RepresentationSpace) : 0 ≤ doubletFirstDefect 1 3 v := (MonopoleEquations.QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp 1 3 v).2 le_rfl (by norm_num)

theorem defectPotential_eq_doubletFirstDefect_add (v : RepresentationSpace) : defectPotential v = doubletFirstDefect 1 3 v + (‖v‖ ^ 2 - 3) ^ 2 / 3 := by rw [defectPotential, doubletFirstDefect_one_three_eq]; ring

theorem defectPotential_nonneg (v : RepresentationSpace) : 0 ≤ defectPotential v := by rw [defectPotential_eq_doubletFirstDefect_add]; have := doubletFirstDefect_nonneg v; positivity

theorem seedOrbitPolynomial_eq_defectPotential_add (v : RepresentationSpace) : seedOrbitPolynomial v =
    defectPotential v + 2 / 3 * (‖v‖ ^ 2 - 3) ^ 2 + (‖bifundamentalDoubletFirstRep.momentMap v 1‖ ^ 2 + ‖bifundamentalDoubletFirstRep.momentMap v 2‖ ^ 2) := by
  rw [seedOrbitPolynomial, defectPotential_eq_doubletFirstDefect_add]; ring

theorem seedOrbitPolynomial_nonneg (v : RepresentationSpace) : 0 ≤ seedOrbitPolynomial v := by
  rw [seedOrbitPolynomial]; have := doubletFirstDefect_nonneg v; positivity

theorem continuous_seedOrbitPolynomial : Continuous seedOrbitPolynomial := by
  have e : seedOrbitPolynomial = fun v => bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings v - ‖v‖ ^ 4 / 3 + (‖v‖ ^ 2 - 3) ^ 2 +
      (‖bifundamentalDoubletFirstRep.momentMap v 1‖ ^ 2 + ‖bifundamentalDoubletFirstRep.momentMap v 2‖ ^ 2) := funext fun v => by rw [seedOrbitPolynomial, doubletFirstDefect_one_three_eq]
  rw [e]
  have h0 := (bifundamentalDoubletFirstRep.contDiff_weightedMomentMapNormSq firstRepCouplings).continuous
  have h1 := (bifundamentalDoubletFirstRep.contDiff_momentMap 1).continuous
  have h2 := (bifundamentalDoubletFirstRep.contDiff_momentMap 2).continuous
  fun_prop

theorem momentMap_groupAction_of_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : RepresentationSpace) (k : Fin 3) :
    bifundamentalDoubletFirstRep.momentMap (bifundamentalDoubletFirstRep.groupAction g v) k = InfinitesimalGaugeAlgebra.adjointAction g (bifundamentalDoubletFirstRep.momentMap v k) := isQuaternionicUnitary_bifundamentalDoubletFirstRep.polarizedMomentMap_groupAction hg k v v

theorem seedOrbitPolynomial_groupAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : RepresentationSpace) :
    seedOrbitPolynomial (bifundamentalDoubletFirstRep.groupAction g v) = seedOrbitPolynomial v := by
  rw [seedOrbitPolynomial_eq_defectPotential_add, seedOrbitPolynomial_eq_defectPotential_add, defectPotential, defectPotential, isQuaternionicUnitary_bifundamentalDoubletFirstRep.weightedMomentMapNormSq_groupAction hg, isQuaternionicUnitary_bifundamentalDoubletFirstRep.norm_groupAction hg, momentMap_groupAction_of_mem_unitary hg, momentMap_groupAction_of_mem_unitary hg,
    InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hg, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hg]

theorem conjImMatrix_offDiag_eq_zero_of_normalizesImagI {p : ℍ} (h : NormalizesImagI p) :
    conjImMatrix p 1 0 = 0 ∧ conjImMatrix p 2 0 = 0 ∧ conjImMatrix p 0 1 = 0 ∧ conjImMatrix p 0 2 = 0 := by
  rcases h with ⟨hJ, hK⟩ | ⟨hR, hI⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [conjImMatrix, imCoords, imaginaryUnits, hJ, hK] <;> ring
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [conjImMatrix, imCoords, imaginaryUnits, hR, hI] <;> ring

theorem momentMap_quaternionMul (p : ℍ) (v : RepresentationSpace) (k : Fin 3) :
    bifundamentalDoubletFirstRep.momentMap (bifundamentalDoubletFirstRep.quaternionMul p v) k = ∑ b, conjImMatrix p k b • bifundamentalDoubletFirstRep.momentMap v b := isQuaternionicUnitary_bifundamentalDoubletFirstRep.polarizedMomentMap_quaternionMul p k v v

theorem norm_smul_add_smul_sq (a b : ℝ) (x y : InfinitesimalGaugeAlgebra 2 2) :
    ‖a • x + b • y‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + 2 * (a * b) * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring

theorem seedOrbitPolynomial_quaternionMul_of_normalizesImagI {p : ℍ} (hp : ‖p‖ = 1) (hN : NormalizesImagI p) (v : RepresentationSpace) : seedOrbitPolynomial (bifundamentalDoubletFirstRep.quaternionMul p v) = seedOrbitPolynomial v := by
  obtain ⟨h10, h20, h01, h02⟩ := conjImMatrix_offDiag_eq_zero_of_normalizesImagI hN
  have o := fun b c => MonopoleEquations.QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hp b c
  have o11 := o 1 1; have o12 := o 1 2; have o22 := o 2 2
  simp only [Fin.sum_univ_three, h01, h02] at o11 o12 o22
  have h12 : ((1 : Fin 3) = 2) = False := by decide
  simp only [h12, if_false, if_true] at o11 o12 o22
  norm_num at o11 o12 o22
  have e1 : bifundamentalDoubletFirstRep.momentMap (bifundamentalDoubletFirstRep.quaternionMul p v) 1 = conjImMatrix p 1 1 • bifundamentalDoubletFirstRep.momentMap v 1 + conjImMatrix p 1 2 • bifundamentalDoubletFirstRep.momentMap v 2 := by
    rw [momentMap_quaternionMul, Fin.sum_univ_three, h10, zero_smul, zero_add]
  have e2 : bifundamentalDoubletFirstRep.momentMap (bifundamentalDoubletFirstRep.quaternionMul p v) 2 = conjImMatrix p 2 1 • bifundamentalDoubletFirstRep.momentMap v 1 + conjImMatrix p 2 2 • bifundamentalDoubletFirstRep.momentMap v 2 := by
    rw [momentMap_quaternionMul, Fin.sum_univ_three, h20, zero_smul, zero_add]
  have hn : ‖bifundamentalDoubletFirstRep.quaternionMul p v‖ = ‖v‖ := by rw [isQuaternionicUnitary_bifundamentalDoubletFirstRep.norm_quaternionMul, hp, one_mul]
  rw [seedOrbitPolynomial_eq_defectPotential_add, seedOrbitPolynomial_eq_defectPotential_add, defectPotential, defectPotential, isQuaternionicUnitary_bifundamentalDoubletFirstRep.weightedMomentMapNormSq_quaternionMul hp, hn, e1, e2, norm_smul_add_smul_sq, norm_smul_add_smul_sq]
  linear_combination (‖bifundamentalDoubletFirstRep.momentMap v 1‖ ^ 2) * o11 + 2 * ⟪bifundamentalDoubletFirstRep.momentMap v 1, bifundamentalDoubletFirstRep.momentMap v 2⟫ * o12 +
    (‖bifundamentalDoubletFirstRep.momentMap v 2‖ ^ 2) * o22

end MonopoleEquations.DefectPotentialExpansion
