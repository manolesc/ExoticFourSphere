import MonopoleEquations.GaugeRepresentations.FirstRepStabilizerTransport
import MonopoleEquations.GaugeRepresentations.FirstRepStabilizerSeedVector
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
import MonopoleEquations.GaugeRepresentations.InfinitesimalActionIdentities
import MonopoleEquations.GaugeRepresentations.NormalFormsAndComplexMoments
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace FirstRepSeedStabilizer

theorem firstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)

theorem firstRep_quaternionMul_groupAction_comp (p₂ p : ℍ) (g₂ g : GaugeAmbientAlgebra 2 2) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    bifundamentalDoubletFirstRep.quaternionMul p₂ (bifundamentalDoubletFirstRep.groupAction g₂ (bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g v))) = bifundamentalDoubletFirstRep.quaternionMul (p₂ * p) (bifundamentalDoubletFirstRep.groupAction (g₂ * g) v) := by
  have h1 : bifundamentalDoubletFirstRep.groupAction g₂ (bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g v)) = bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g₂ (bifundamentalDoubletFirstRep.groupAction g v)) :=
    congrArg (fun f => f (bifundamentalDoubletFirstRep.groupAction g v)) (firstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul g₂ p)
  rw [h1, firstRep_isQuaternionicUnitary.quaternionMul_mul, firstRep_isQuaternionicUnitary.groupAction_mul]; rfl

theorem norm_firstRepNormalForm_sq (c : ℝ) (d : Fin 2 → Fin 3 → ℝ) :
    ‖firstRepNormalForm c d‖ ^ 2 = c ^ 2 + ∑ k, d 0 k ^ 2 + ∑ k, d 1 k ^ 2 := by
  rw [QuaternionInnerProductSpace.norm_sq_eq_normSqSum]
  simp [normSqSum, firstRepNormalForm, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
    norm_smul, norm_imaginaryUnits]
  ring

theorem firstRep_infinitesimalAction_basePoint_inr_zero : bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inl (0, 0)) + InfinitesimalGaugeAlgebra.basisVector (.inl (1, 0))) (firstRepBasePoint 1) (.inr 0) = -imaginaryUnits 0 := by
  rw [((Fact.out : BifundamentalDoubletFirstRepInfinitesimalActionEq) _ _).2 0]
  ext <;> simp [doubletAction, InfinitesimalGaugeAlgebra.spComponent, InfinitesimalGaugeAlgebra.basisVector, firstRepBasePoint, imaginaryQuaternion, imaginaryUnits, Fin.sum_univ_two, complexMulMatrix]

end FirstRepSeedStabilizer
open FirstRepSeedStabilizer

theorem parallelFirstRepIsBasePoint_holds [Fact DefectZeroSetNormalForm] [Fact ParallelNormalFormIsBasePoint] [Fact FirstRepBasePointMomentProperties] : ParallelFirstRepIsBasePoint := by
  intro t₀ t' v w ht₀ ht' hv0 hq hw
  obtain ⟨p, g, c, d, hp, hg, hc0, hd0, hd1, hd01, hnf⟩ := (Fact.out : DefectZeroSetNormalForm) t₀ t' v ht₀ ht' hq
  have hnorm : ∀ (p : ℍ) (g : GaugeAmbientAlgebra 2 2), ‖p‖ = 1 → g ∈ unitary (GaugeAmbientAlgebra 2 2) →
      ‖bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g v)‖ = ‖v‖ := fun p g hp hg => by
    rw [firstRep_isQuaternionicUnitary.norm_quaternionMul, firstRep_isQuaternionicUnitary.norm_groupAction hg, hp, one_mul]
  have hc : 0 < c := by
    rcases hc0.lt_or_eq with h | h
    · exact h
    · exfalso; apply hv0
      have := norm_firstRepNormalForm_sq c d
      rw [← hnf, hnorm p g hp hg, hd0, hd1, ← h] at this
      have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
      exact norm_eq_zero.1 this
  have hw' := fun k => quaternionMul_add_infinitesimalAction_transport_eq_zero firstRep_isQuaternionicUnitary (doubletCouplings t₀ t') hp hg v w hw k
  simp only [hnf] at hw'
  obtain ⟨p₂, g₂, hp₂, hg₂, hseed⟩ := (Fact.out : ParallelNormalFormIsBasePoint) t₀ t' c d _ hc hd0 hd1 hd01 hw'
  rw [← hnf, firstRep_quaternionMul_groupAction_comp] at hseed
  have hP : ‖p₂ * p‖ = 1 := by rw [norm_mul, hp₂, hp, one_mul]
  have hG : g₂ * g ∈ unitary (GaugeAmbientAlgebra 2 2) := mul_mem hg₂ hg
  have hS := (Fact.out : FirstRepBasePointMomentProperties) 1 (Or.inl rfl)
  refine ⟨p₂ * p, g₂ * g, c, hP, hG, hc, ?_, hseed, ?_⟩
  · have := hnorm _ _ hP hG
    rw [hseed, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at this
    rw [← this, mul_pow, hS.1]; ring
  · set P₀ := p₂ * p with hP₀
    set W : Fin 3 → ℍ := fun k => ∑ b, conjImMatrix P₀ k b • (P₀ * w b * star P₀) with hWdef
    have key : ∀ k, W k = (c ^ 2 * if k = 0 then 1 else 0) • imaginaryUnits 0 := by
      intro k
      have E := quaternionMul_add_infinitesimalAction_transport_eq_zero firstRep_isQuaternionicUnitary (doubletCouplings t₀ t') hP hG v w hw k
      rw [hseed, QuaternionicRepresentation.momentMap_smul, show InfinitesimalGaugeAlgebra.couplingScale (doubletCouplings t₀ t') (c ^ 2 • bifundamentalDoubletFirstRep.momentMap (firstRepBasePoint 1) k) =
        c ^ 2 • InfinitesimalGaugeAlgebra.couplingScale (doubletCouplings t₀ t') (bifundamentalDoubletFirstRep.momentMap (firstRepBasePoint 1) k) from map_smul _ _ _, hS.2.1 t₀ t' k] at E
      have hlin : ∀ (ζ : InfinitesimalGaugeAlgebra 2 2) (x : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)),
          bifundamentalDoubletFirstRep.infinitesimalAction (c ^ 2 • ζ) (c • x) = c • (c ^ 2 • bifundamentalDoubletFirstRep.infinitesimalAction ζ x) := fun ζ x => by
        simp [smul_smul]
      rw [hlin, (bifundamentalDoubletFirstRep.quaternionMul _).map_smul c (firstRepBasePoint 1), ← smul_add, smul_eq_zero] at E
      have E1 := E.resolve_left hc.ne'
      have E0 := congrArg (fun u => u (.inr 0)) E1
      have hx : firstRepBasePoint 1 (.inr 0) = 1 := rfl
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply] at E0
      rw [show bifundamentalDoubletFirstRep.quaternionMul (W k) (firstRepBasePoint 1) (.inr 0) = W k * firstRepBasePoint 1 (.inr 0) from rfl, hx, mul_one] at E0
      split_ifs at E0 with hk
      · rw [firstRep_infinitesimalAction_basePoint_inr_zero] at E0
        rw [if_pos hk, mul_one]
        rw [smul_neg, add_neg_eq_zero] at E0
        exact E0
      · rw [if_neg hk, mul_zero, zero_smul]
        simpa using E0
    intro l
    have hinv := sum_conjImMatrix_smul_sum_conjImMatrix_smul hP (fun b => P₀ * w b * star P₀) l
    have h1 : P₀ * w l * star P₀ = (c ^ 2 * conjImMatrix P₀ 0 l) • imaginaryUnits 0 := by
      rw [← hinv]
      change ∑ k, conjImMatrix P₀ k l • W k = _
      simp only [key, smul_smul, ← Finset.sum_smul]
      congr 1
      simp; ring
    have hpp : star P₀ * P₀ = 1 := (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm P₀).2 hP
    calc w l = star P₀ * P₀ * w l * (star P₀ * P₀) := by rw [hpp, one_mul, mul_one]
      _ = star P₀ * (P₀ * w l * star P₀) * P₀ := by simp only [mul_assoc]
      _ = _ := by rw [h1, mul_smul_comm, smul_mul_assoc]

instance instFactParallelFirstRepIsBasePoint
    [Fact DefectZeroSetNormalForm] [Fact ParallelNormalFormIsBasePoint] [Fact FirstRepBasePointMomentProperties] : Fact ParallelFirstRepIsBasePoint := ⟨parallelFirstRepIsBasePoint_holds⟩

theorem basePointStabilizerIsLine_holds : BasePointStabilizerIsLine := by
  intro σ hσ w η hw
  rw [firstRepBasePoint_eq_seedVector]
  have hτ : σ / √2 ≠ 0 :=
    div_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) (by positivity)
  constructor
  · intro H
    obtain ⟨h1, h2⟩ := eq_of_quaternionMul_add_infinitesimalAction_seedVector_eq_zero _ hτ w η hw H
    exact ⟨w.imI, h1, h2⟩
  · rintro ⟨θ, rfl, rfl⟩
    exact quaternionMul_add_infinitesimalAction_seedVector_eq_zero _ θ

instance instFactBasePointStabilizerIsLine : Fact BasePointStabilizerIsLine := ⟨basePointStabilizerIsLine_holds⟩

end MonopoleEquations
