import MonopoleEquations.RadialAndCylinderGauges.LinearizedComponentNorms
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace LinearizedOperatorCoercivity
open PlanarFieldEquations

theorem norm_apply_sub_opNorm_mul_le_left {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (B : MatterSpace →L[ℝ] MatterSpace →L[ℝ] W)
    (Φ Ψ φ : MatterSpace) : ‖B Ψ φ‖ - ‖B‖ * ‖Φ - Ψ‖ * ‖φ‖ ≤ ‖B Φ φ‖ := by
  have h1 : B Ψ φ = B Φ φ + B (Ψ - Φ) φ := by rw [map_sub, ContinuousLinearMap.sub_apply]; abel
  have h2 : ‖B (Ψ - Φ) φ‖ ≤ ‖B‖ * ‖Φ - Ψ‖ * ‖φ‖ := by
    rw [norm_sub_rev]; exact B.le_opNorm₂ _ _
  have h3 := norm_add_le (B Φ φ) (B (Ψ - Φ) φ)
  rw [← h1] at h3
  linarith

theorem norm_apply_sub_opNorm_mul_le_right (B : CotangentTensor GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace) (a : CotangentTensor GaugeAlgebra) (Φ Ψ : MatterSpace) :
    ‖B a Ψ‖ - ‖B‖ * ‖a‖ * ‖Φ - Ψ‖ ≤ ‖B a Φ‖ := by
  have h1 : B a Ψ = B a Φ + B a (Ψ - Φ) := by rw [map_sub]; abel
  have h2 : ‖B a (Ψ - Φ)‖ ≤ ‖B‖ * ‖a‖ * ‖Φ - Ψ‖ := by
    rw [norm_sub_rev]; exact B.le_opNorm₂ _ _
  have h3 := norm_add_le (B a Φ) (B a (Ψ - Φ))
  rw [← h1] at h3
  linarith

theorem exists_sub_mul_norm_le_linearizedComponentNormSum : ∃ K ≥ (0 : ℝ), ∀ (Φ Ψ : MatterSpace) (v : FieldSpace), linearizedComponentNormSum Ψ v - K * ‖Φ - Ψ‖ * ‖v‖ ≤ linearizedComponentNormSum Φ v := by
  have hGC : GaugeConnectionIdentities := Fact.out
  obtain ⟨β0, hβ0, -⟩ := (hGC.isParallelBilinear_maps Frame.flat ∅ (0 : GaugePotential 2 2) bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.1
  obtain ⟨βX, hβX, -⟩ := (hGC.isParallelBilinear_maps Frame.flat ∅ (0 : GaugePotential 2 2) bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2
  let Bc : Fin 4 → MatterSpace →L[ℝ] MatterSpace →L[ℝ] GaugeAlgebra := ![β0, bifundamentalDoubletFirstRep.polarizedMomentMap 0, bifundamentalDoubletFirstRep.polarizedMomentMap 1, bifundamentalDoubletFirstRep.polarizedMomentMap 2]
  have hBc : ∀ m Φ φ, momentMapComponents Φ φ m = Bc m Φ φ := by
    intro m Φ φ; fin_cases m <;> simp [momentMapComponents, Bc, hβ0]
  have hX : ∀ Φ v, linearizedSpinorPart Φ v = βX v.fst Φ := fun Φ v => (hβX _ _).symm
  refine ⟨∑ m, ‖Bc m‖ + ‖βX‖, by positivity, fun Φ Ψ v => ?_⟩
  have hs : ‖v.snd‖ ≤ ‖v‖ := WithLp.norm_snd_le (x := v)
  have hf : ‖v.fst‖ ≤ ‖v‖ := WithLp.norm_fst_le (x := v)
  have hd := norm_nonneg (Φ - Ψ)
  simp only [linearizedComponentNormSum, hBc, hX]
  have hm : ∀ m, ‖Bc m Ψ v.snd‖ - ‖Bc m‖ * ‖Φ - Ψ‖ * ‖v‖ ≤ ‖Bc m Φ v.snd‖ := fun m => by
    have := norm_apply_sub_opNorm_mul_le_left (Bc m) Φ Ψ v.snd
    have : ‖Bc m‖ * ‖Φ - Ψ‖ * ‖v.snd‖ ≤ ‖Bc m‖ * ‖Φ - Ψ‖ * ‖v‖ := by gcongr
    linarith
  have hx : ‖βX v.fst Ψ‖ - ‖βX‖ * ‖Φ - Ψ‖ * ‖v‖ ≤ ‖βX v.fst Φ‖ := by
    have := norm_apply_sub_opNorm_mul_le_right βX v.fst Φ Ψ
    have : ‖βX‖ * ‖v.fst‖ * ‖Φ - Ψ‖ ≤ ‖βX‖ * ‖Φ - Ψ‖ * ‖v‖ := by
      calc ‖βX‖ * ‖v.fst‖ * ‖Φ - Ψ‖ = ‖βX‖ * ‖Φ - Ψ‖ * ‖v.fst‖ := by ring
        _ ≤ _ := by gcongr
    linarith
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hm m
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
  nlinarith

theorem mul_norm_sq_le_inner_couplingScale {t : GaugeFactor 2 2 → ℝ} {tm : ℝ} (ht : ∀ f, tm ≤ t f) (y : GaugeAlgebra) :
    tm * ‖y‖ ^ 2 ≤ ⟪InfinitesimalGaugeAlgebra.couplingScale t y, y⟫ := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  simp only [PiLp.inner_apply, InfinitesimalGaugeAlgebra.couplingScale]
  refine Finset.sum_le_sum fun α _ => ?_
  have := ht α.factor
  simp only [Real.norm_eq_abs, sq_abs, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
  nlinarith [sq_nonneg (y α)]

end LinearizedOperatorCoercivity
end MonopoleEquations
