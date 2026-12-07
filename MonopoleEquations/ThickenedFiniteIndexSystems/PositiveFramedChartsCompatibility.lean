import MonopoleEquations.ThickenedFiniteIndexSystems.Thickening
open scoped Topology
noncomputable section
namespace MonopoleEquations

namespace RelativeSignCompactDifference

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem isFiniteRankLimit_sub_of_relativeSign_eq_one (hC : ApproximableIsClosedIdeal) (S T : E →L[ℝ] F) (hS : S.IsInvertible) (h : relativeSign S T = 1) :
    IsFiniteRankLimit (T - S) := by
  unfold relativeSign compactPerturbationSign at h
  split_ifs at h with hj
  · have hm : IsFiniteRankLimit (S.inverse ∘L T - 1) := (hj.mem.2).2
    have := (hC E E F).2.2.2.2.1 _ S hm
    have e : S ∘L (S.inverse ∘L T - 1) = T - S := by
      rw [ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_assoc, hS.self_comp_inverse]
      rfl
    rwa [e] at this

theorem isFiniteRankLimit_neg (hC : ApproximableIsClosedIdeal) (K : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (-K) := by
  have := (hC E F F).2.2.1 (-1) K h
  rwa [neg_one_smul] at this

theorem isFiniteRankLimit_sub_comm (hC : ApproximableIsClosedIdeal) (S T : E →L[ℝ] F) (h : IsFiniteRankLimit (T - S)) : IsFiniteRankLimit (S - T) := by
  have := isFiniteRankLimit_neg hC _ h
  rwa [neg_sub] at this

theorem relativeSign_comm (hR : RelativeSignCalculus) (S T : E →L[ℝ] F) (hS : S.IsInvertible) (hT : T.IsInvertible)
    (h : IsFiniteRankLimit (T - S)) : relativeSign T S = relativeSign S T :=
  ((hR E F).2.1 S T T hS hT hT h h).2

theorem det_ne_zero_of_mem_unitary {r : ℕ} (k : StandardInnerSpaceEnd r) (hk : k ∈ unitary (StandardInnerSpaceEnd r)) : k.det ≠ 0 := by
  intro h0
  have e := congrArg (fun m : StandardInnerSpaceEnd r => LinearMap.det (m : StandardInnerSpace r →ₗ[ℝ] StandardInnerSpace r))
    (Unitary.mul_star_self_of_mem hk)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id,
    LinearMap.det_id] at e
  change LinearMap.det ((k : StandardInnerSpace r →ₗ[ℝ] StandardInnerSpace r) ∘ₗ (star k : StandardInnerSpace r →ₗ[ℝ] StandardInnerSpace r)) = 1 at e
  rw [LinearMap.det_comp] at e
  rw [ContinuousLinearMap.det] at h0
  rw [h0, zero_mul] at e
  exact zero_ne_one e

theorem mul_pos_of_sign_eq (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (if 0 < a then (1 : ℤ) else -1) = if 0 < b then 1 else -1) : 0 < a * b := by
  by_cases h1 : 0 < a <;> by_cases h2 : 0 < b <;> simp only [h1, h2, if_true, if_false] at h
  · positivity
  · norm_num at h
  · norm_num at h
  · have : a < 0 := lt_of_le_of_ne (not_lt.1 h1) ha
    have : b < 0 := lt_of_le_of_ne (not_lt.1 h2) hb
    nlinarith

end RelativeSignCompactDifference

open ParametrizedGaugeSystem EquivariantKernelBundle RelativeSignCompactDifference in
theorem positiveFramedChartsCompatible_of_relativeSignCalculus [Fact ThickeningIsAdmissible] [Fact OrthonormalFrameProperties] [Fact ConstantReferenceSignProperties] [Fact ThickenedReferenceOperatorProperties] [Fact RelativeSignCalculus]
    [Fact ApproximableIsClosedIdeal] : PositiveFramedChartsCompatible := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 h𝒢 Λ H _ _ _ _ _ _ Θ r hΘ R hR w g v v' φ φ' A η
    hwZ hv hv' hφ hφ' hA hrel hs hs'
  obtain ⟨t, x, ξ⟩ := w
  have hC : ApproximableIsClosedIdeal := Fact.out
  have hRA : RelativeSignCalculus := Fact.out
  have EV := (Fact.out : ThickeningIsAdmissible) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ
  have FE := (Fact.out : OrthonormalFrameProperties) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ
  have RS := (Fact.out : ThickenedReferenceOperatorProperties) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ R hR
  have SP := (Fact.out : ConstantReferenceSignProperties) (X × Λ) (Y × H) L L' G (Θ.toGaugeSystem 𝒢) EV.1 r
  have h𝒮 := EV.1
  have hΩ : (t, x, ξ) ∈ (Θ.toGaugeSystem 𝒢).domain := hwZ.1
  have hO : (t, x) ∈ Θ.domain := hΩ.1
  have hOg : (t, 𝒢.action t g x) ∈ Θ.domain := hΘ.action_mem_domain t x g hO
  have hΩg : (t, (Θ.toGaugeSystem 𝒢).action t g (x, ξ)) ∈ (Θ.toGaugeSystem 𝒢).domain := h𝒮.act_mem_domain _ _ _ hΩ
  have hZg : (t, (Θ.toGaugeSystem 𝒢).action t g (x, ξ)) ∈ (Θ.toGaugeSystem 𝒢).zeroSet := by
    refine ⟨hΩg, ?_⟩
    show (Θ.toGaugeSystem 𝒢).fieldEquation t ((Θ.toGaugeSystem 𝒢).action t g (x, ξ)) = 0
    rw [h𝒮.equation_act _ _ _ hΩ, hwZ.2, map_zero]
  have hsurj := (EV.2.1 _ hΩ).2
  have hsurjg := (EV.2.1 _ hΩg).2
  obtain ⟨Sinv, Scpt, -, Sgauge, -⟩ := RS t x φ hO hφ
  have hφg := ((FE.2.1 t x φ hO hφ).2.2.2.1 g).1
  obtain ⟨S1inv, S1cpt, -⟩ := RS t (𝒢.action t g x) _ hOg hφg
  obtain ⟨S2inv, S2cpt, S2k, -⟩ := RS t (𝒢.action t g x) φ' hOg hφ'
  obtain ⟨hku, hkeq⟩ := (FE.2.1 t (𝒢.action t g x) φ' hOg hφ').2.2.2.2.2 _ hφg
  dsimp only at hrel hs hs'
  obtain ⟨-, hSP⟩ := SP (Θ.referenceOperator (R t) t x φ) t (x, ξ) hwZ hsurj Sinv (Scpt ξ)
  obtain ⟨hbg, hsg⟩ := (hSP v hv).2.2.2.2.1 g
  obtain ⟨-, hSP1⟩ := SP (Θ.referenceOperator (R t) t (𝒢.action t g x) ((Θ.extensionAction g : Λ →L[ℝ] Λ) ∘L φ)) t
    ((Θ.toGaugeSystem 𝒢).action t g (x, ξ)) hZg hsurjg S1inv (S1cpt (Θ.extensionAction g ξ))
  obtain ⟨-, -, hchg1, -⟩ := hSP1 _ hbg
  have Sginv : (conjugate ((Θ.toGaugeSystem 𝒢).configurationAction g) ((((Θ.toGaugeSystem 𝒢).equationAction g).prodCongr ((Θ.toGaugeSystem 𝒢).gaugeFixingAction g)).prodCongr
      (.refl ℝ (RealCoordinateSpace r))) (Θ.referenceOperator (R t) t x φ)).IsInvertible := by
    unfold conjugate
    exact ContinuousLinearMap.isInvertible_equiv.comp (Sinv.comp ContinuousLinearMap.isInvertible_equiv)
  have hcpt1 := isFiniteRankLimit_sub_of_relativeSign_eq_one hC _ _ S1inv (Sgauge g)
  have e1 := hchg1 _ Sginv hcpt1
  rw [relativeSign_comm hRA _ _ S1inv Sginv hcpt1, Sgauge g, one_mul, hsg, hs] at e1
  have hk2 := S2k _ hku
  rw [← hkeq] at hk2
  have hcpt2 := isFiniteRankLimit_sub_comm hC _ _ hk2.1
  have e2 := hchg1 _ S2inv hcpt2
  rw [relativeSign_comm hRA _ _ S1inv S2inv hcpt2, ← e1, mul_one, hk2.2] at e2
  obtain ⟨-, hSP2⟩ := SP (Θ.referenceOperator (R t) t (𝒢.action t g x) φ') t
    ((Θ.toGaugeSystem 𝒢).action t g (x, ξ)) hZg hsurjg S2inv (S2cpt (Θ.extensionAction g ξ))
  obtain ⟨-, -, -, hcob, -⟩ := hSP2 v' hv'
  have e3 := (hcob A (-η) hA).2
  have hv'' : v' ∘L A + (Θ.toGaugeSystem 𝒢).infinitesimalAction t ((Θ.toGaugeSystem 𝒢).action t g (x, ξ)) ∘L (-η) =
      ((Θ.toGaugeSystem 𝒢).configurationAction g : X × Λ →L[ℝ] X × Λ) ∘L v := by
    rw [ContinuousLinearMap.comp_neg, hrel, add_neg_cancel_right]
  rw [hv'', e2, hs', one_mul] at e3
  exact mul_pos_of_sign_eq _ _ hA (det_ne_zero_of_mem_unitary _ hku) e3.symm

instance instFactPositiveFramedChartsCompatible
    [Fact ThickeningIsAdmissible] [Fact OrthonormalFrameProperties] [Fact ConstantReferenceSignProperties] [Fact ThickenedReferenceOperatorProperties] [Fact RelativeSignCalculus] [Fact ApproximableIsClosedIdeal] :
    Fact PositiveFramedChartsCompatible := ⟨positiveFramedChartsCompatible_of_relativeSignCalculus⟩

end MonopoleEquations
