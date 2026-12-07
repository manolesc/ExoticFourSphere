import MonopoleEquations.WeightedAnalysis.FieldSymmetryActionComponents
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations.FieldEquationGaugeEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem exists_continuousBilinear_fibreAlgebra_mul : ∃ L : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra, ∀ w w', L w w' = w.mul w' :=
  ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).1
theorem exists_clm_infinitesimalToFibreAlgebra : ∃ J : GaugeAlgebra →L[ℝ] ModelFibreAlgebra, ∀ ξ, J ξ = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ :=
  ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.1

theorem inv_smul_commutator_eq_sub_of_intertwine {T : ModelFibreAlgebra} {A' : GaugeAlgebra →L[ℝ] GaugeAlgebra} (hTJ : ∀ ξ, T.mul (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) = (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (A' ξ)).mul T)
    {a e : ℝ} (ha : a ≠ 0) {d : ModelFibreAlgebra} {X c0 x0 p q : GaugeAlgebra} (hd : d = e • (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra X).mul T)
    (hx : a • p = x0 - c0) (hy : a • q = A' x0 - e • X - c0) :
    a⁻¹ • (d + ((bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra c0).mul T - T.mul (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra c0))) = T.mul (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra p) - (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra q).mul T := by
  obtain ⟨L, hL⟩ := exists_continuousBilinear_fibreAlgebra_mul
  obtain ⟨J, hJ⟩ := exists_clm_infinitesimalToFibreAlgebra
  have hp : p = a⁻¹ • (x0 - c0) := by rw [← hx, smul_smul, inv_mul_cancel₀ ha, one_smul]
  have hq : q = a⁻¹ • (A' x0 - e • X - c0) := by rw [← hy, smul_smul, inv_mul_cancel₀ ha, one_smul]
  simp only [← hL, ← hJ] at hTJ hd ⊢
  subst hp hq hd
  simp only [map_smul, map_sub, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, hTJ]
  module

theorem inv_smul_map_sub_self_eq_neg_sub {P : MatterSpace →L[ℝ] MatterSpace} {a : ℝ} (ha : a ≠ 0) {cs xs p q : MatterSpace} (hx : a • p = xs - cs)
    (hy : a • q = P xs - cs) : a⁻¹ • (P cs - (1 : ℝ) • cs) = -(P p) - -((1 : ℝ) • q) := by
  have hp : p = a⁻¹ • (xs - cs) := by rw [← hx, smul_smul, inv_mul_cancel₀ ha, one_smul]
  have hq : q = a⁻¹ • (P xs - cs) := by rw [← hy, smul_smul, inv_mul_cancel₀ ha, one_smul]
  subst hp hq
  simp only [map_smul, map_sub]
  module

theorem fderiv_unitaryRep_comp {G : ℂ → GaugeAmbientAlgebra 2 2} {z : ℂ} (hG : DifferentiableAt ℝ G z)
    (hGu : G z ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : ℂ)
    (hX : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ G z v * star (G z))) = fderiv ℝ G z v * star (G z)) :
    fderiv ℝ (fun y => (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (G y) : ModelFibreAlgebra)) z v =
      (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ G z v * star (G z)))).mul (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (G z)) := by
  obtain ⟨L, hL⟩ := exists_continuousBilinear_fibreAlgebra_mul
  have hW := (Fact.out : FibreAlgebraGaugeGroupProperties) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary L hL
  have hsm : ContDiff ℝ ∞ (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra : GaugeAmbientAlgebra 2 2 → ModelFibreAlgebra) :=
    ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc : fderiv ℝ (fun y => (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (G y) : ModelFibreAlgebra)) z = (fderiv ℝ bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (G z)).comp (fderiv ℝ G z) :=
    fderiv_comp (g := bifundamentalDoubletFirstRep.gaugeToFibreAlgebra) z (hsm.differentiable (by simp) (G z)) hG
  set X := InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ G z v * star (G z)) with hXd
  have hv : fderiv ℝ G z v = InfinitesimalGaugeAlgebra.toGaugeAlgebra X * G z := by
    rw [hX, mul_assoc, Unitary.star_mul_self_of_mem hGu, mul_one]
  rw [hc, ContinuousLinearMap.comp_apply, hv]
  exact (hW.2.2.2.2.2.2.2 (G z) hGu X).2 0

end MonopoleEquations.FieldEquationGaugeEquivariance
