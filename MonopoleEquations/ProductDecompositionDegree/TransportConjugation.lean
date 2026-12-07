import MonopoleEquations.ProductDecompositionDegree.OrientedDegreeHomotopyProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace DeformationProblemTransport
open ParametrizedGaugeSystem

section
variable {E F E' F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']

lemma conjugate_apply (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') (B : E →L[ℝ] F) (x : E') : conjugate a b B x = b (B (a.symm x)) := rfl

lemma isInvertible_conjugate (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') (B : E →L[ℝ] F) (hB : B.IsInvertible) :
    (conjugate a b B).IsInvertible :=
  ContinuousLinearMap.isInvertible_equiv.comp (hB.comp ContinuousLinearMap.isInvertible_equiv)

lemma conjugate_sub (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') (B B' : E →L[ℝ] F) :
    conjugate a b B - conjugate a b B' = conjugate a b (B - B') := by
  ext x; simp [conjugate_apply]

lemma inverse_conjugate (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') (S : E →L[ℝ] F) (hS : S.IsInvertible) :
    (conjugate a b S).inverse = conjugate b a S.inverse := by
  rcases hS with ⟨e, rfl⟩
  have : conjugate a b (e : E →L[ℝ] F) = (((a.symm.trans e).trans b : E' ≃L[ℝ] F') : E' →L[ℝ] F') := by
    ext v; rfl
  rw [this, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv]
  ext v; rfl

lemma isFiniteRankLimit_conjugate (hC : ApproximableIsClosedIdeal) [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F']
    (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') (B : E →L[ℝ] F) (hB : IsFiniteRankLimit B) : IsFiniteRankLimit (conjugate a b B) := by
  have h1 : IsFiniteRankLimit (B ∘L (a.symm : E' →L[ℝ] E)) := (hC E' E F).2.2.2.2.2.1 B _ hB
  exact (hC E' F F').2.2.2.2.1 _ (b : F →L[ℝ] F') h1

lemma isFiniteIndex_conjugate (hI : IndexCalculus) [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F']
    (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') (B : E →L[ℝ] F) (hB : IsFiniteIndex B) : IsFiniteIndex (conjugate a b B) := by
  have ha : IsFiniteIndex (a.symm : E' →L[ℝ] E) := ((hI E' E _).1 ContinuousLinearMap.isInvertible_equiv).1
  have hb : IsFiniteIndex (b : F →L[ℝ] F') := ((hI F F' _).1 ContinuousLinearMap.isInvertible_equiv).1
  have h1 : IsFiniteIndex (B ∘L (a.symm : E' →L[ℝ] E)) := ((hI E' E _).2.2.2.2.1 F B ha hB).1
  exact ((hI E' F _).2.2.2.2.1 F' _ h1 hb).1

lemma relativeSign_conjugate_eq_one (hS : SignIsLocallyConstantHom) [CompleteSpace E] [CompleteSpace E'] (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F')
    (S T : E →L[ℝ] F) (hSi : S.IsInvertible) (h : relativeSign S T = 1) :
    relativeSign (conjugate a b S) (conjugate a b T) = 1 := by
  have hg : S.inverse ∘L T ∈ invertibleCompactPerturbations E := by
    unfold relativeSign compactPerturbationSign at h
    split_ifs at h with hj
    exact hj.mem.2
  have e1 : (conjugate a b S).inverse ∘L conjugate a b T = conjugate a a (S.inverse ∘L T) := by
    rw [inverse_conjugate a b S hSi]; ext v; simp [conjugate_apply]
  unfold relativeSign
  rw [e1, ((hS E).2.2.2.1 E' a _ hg).2]
  exact h
end

section
variable {X Y L L' X₂ Y₂ L₂ L₂' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup Y₂]
  [NormedSpace ℝ Y₂] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [NormedAddCommGroup L₂'] [NormedSpace ℝ L₂'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G) (a : X ≃L[ℝ] X₂) (b : Y ≃L[ℝ] Y₂) (l : L ≃L[ℝ] L₂) (c : L' ≃L[ℝ] L₂')

lemma coe_conjugateHom_apply (ρ : G →* (X ≃L[ℝ] X)) (g : G) :
    ((conjugateHom a ρ g : X₂ ≃L[ℝ] X₂) : X₂ →L[ℝ] X₂) =
      (a : X →L[ℝ] X₂) ∘L (ρ g : X →L[ℝ] X) ∘L (a.symm : X₂ →L[ℝ] X) := by
  ext x; rfl

lemma transport_infinitesimalAction (t : ℝ) (x : X₂) : (𝒢.transport a b l c).infinitesimalAction t x =
    (a : X →L[ℝ] X₂) ∘L 𝒢.infinitesimalAction t (a.symm x) ∘L (l.symm : L₂ →L[ℝ] L) := by
  unfold ParametrizedGaugeSystem.infinitesimalAction
  have : (fun ξ => (𝒢.transport a b l c).action t ((𝒢.transport a b l c).expMap ξ) x) =
      a ∘ ((fun ξ => 𝒢.action t (𝒢.expMap ξ) (a.symm x)) ∘ l.symm) := rfl
  rw [this, a.comp_fderiv, l.symm.comp_right_fderiv, map_zero]

lemma transport_linearizedEquation (t : ℝ) (x : X₂) : (𝒢.transport a b l c).linearizedEquation t x =
    (b : Y →L[ℝ] Y₂) ∘L 𝒢.linearizedEquation t (a.symm x) ∘L (a.symm : X₂ →L[ℝ] X) := by
  unfold ParametrizedGaugeSystem.linearizedEquation
  have : (𝒢.transport a b l c).fieldEquation t = b ∘ (𝒢.fieldEquation t ∘ a.symm) := rfl
  rw [this, b.comp_fderiv, a.symm.comp_right_fderiv]

lemma transport_deformationOperator (t : ℝ) (x : X₂) : (𝒢.transport a b l c).deformationOperator t x = conjugate a (b.prodCongr c) (𝒢.deformationOperator t (a.symm x)) := by
  unfold ParametrizedGaugeSystem.deformationOperator
  rw [transport_linearizedEquation]
  ext v <;> rfl

lemma transport_infinitesimalAction_apply (t : ℝ) (x : X) (ξ : L) : (𝒢.transport a b l c).infinitesimalAction t (a x) (l ξ) = a (𝒢.infinitesimalAction t x ξ) := by
  rw [transport_infinitesimalAction]; simp

lemma transport_actsTrivially (g : G) (h : 𝒢.ActsTrivially g) : (𝒢.transport a b l c).ActsTrivially g := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun t x => ?_, ?_, ?_⟩
  · show a (𝒢.action t g (a.symm x)) = x
    rw [h1]; exact a.apply_symm_apply x
  · ext y; show b (𝒢.equationAction g (b.symm y)) = y
    rw [h2]; exact b.apply_symm_apply y
  · ext y; show c (𝒢.gaugeFixingAction g (c.symm y)) = y
    rw [h3]; exact c.apply_symm_apply y

theorem transport_isAdmissible (hI : IndexCalculus) [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L'] [CompleteSpace X₂]
    [CompleteSpace Y₂] [CompleteSpace L₂'] (h : 𝒢.IsAdmissible) : (𝒢.transport a b l c).IsAdmissible := by
  have hφ : Continuous fun z : ℝ × X₂ => (z.1, a.symm z.2) :=
    continuous_fst.prodMk (a.symm.continuous.comp continuous_snd)
  have hφd : ContDiff ℝ ∞ fun z : ℝ × X₂ => (z.1, a.symm z.2) :=
    contDiff_fst.prodMk (a.symm.contDiff.comp contDiff_snd)
  refine
  { act_one := fun t x => ?_
    act_mul := fun t g k x => ?_
    act_sub_act := fun t g x y => ?_
    contDiff_act_zero := fun g => ?_
    exp_zero := ?_
    contDiff_act_exp := ?_
    contDiff_equationAction_exp := ?_
    isOpen_domain := h.isOpen_domain.preimage hφ
    act_mem_domain := fun t x g hx => ?_
    contDiffOn_equation := ?_
    equation_act := fun t x g hx => ?_
    continuousOn_gaugeFixing := ?_
    gaugeFixing_act := fun t x g v hx => ?_
    isInvertible_gaugeFixing_comp_infinitesimalAction := fun t x hx => ?_
    isFiniteIndex_deformationOperator := fun t x hx => ?_
    actsTrivially_of_act_eq_self := fun t x g hx hfix => ?_
    exists_subseq_eq_mul_exp_of_tendsto_act := fun z g z₀ y hz₀ hz hy => ?_ }
  · show a (𝒢.action t 1 (a.symm x)) = x
    rw [h.act_one]; exact a.apply_symm_apply x
  · show a (𝒢.action t (g * k) (a.symm x)) = a (𝒢.action t g (a.symm (a (𝒢.action t k (a.symm x)))))
    rw [h.act_mul, a.symm_apply_apply]
  · show a (𝒢.action t g (a.symm x)) - a (𝒢.action t g (a.symm y)) = a (𝒢.configurationAction g (a.symm (x - y)))
    rw [← map_sub, h.act_sub_act]; simp only [map_sub]
  · show ContDiff ℝ ∞ fun t => a (𝒢.action t g (a.symm 0))
    rw [map_zero]; exact a.contDiff.comp (h.contDiff_act_zero g)
  · show 𝒢.expMap (l.symm 0) = 1
    rw [map_zero, h.exp_zero]
  · show ContDiff ℝ ∞ fun z : L₂ × ℝ × X₂ => a (𝒢.action z.2.1 (𝒢.expMap (l.symm z.1)) (a.symm z.2.2))
    have hψ : ContDiff ℝ ∞ fun z : L₂ × ℝ × X₂ => (l.symm z.1, z.2.1, a.symm z.2.2) :=
      (l.symm.contDiff.comp contDiff_fst).prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (a.symm.contDiff.comp (contDiff_snd.comp contDiff_snd)))
    exact a.contDiff.comp (h.contDiff_act_exp.comp hψ)
  · have : (fun ξ => ((𝒢.transport a b l c).equationAction ((𝒢.transport a b l c).expMap ξ) : Y₂ →L[ℝ] Y₂)) = fun ξ =>
        (b : Y →L[ℝ] Y₂) ∘L (𝒢.equationAction (𝒢.expMap (l.symm ξ)) : Y →L[ℝ] Y) ∘L (b.symm : Y₂ →L[ℝ] Y) := by
      funext ξ; exact coe_conjugateHom_apply b 𝒢.equationAction _
    rw [this]
    exact contDiff_const.clm_comp ((h.contDiff_equationAction_exp.comp l.symm.contDiff).clm_comp contDiff_const)
  · show (t, a.symm (a (𝒢.action t g (a.symm x)))) ∈ 𝒢.domain
    rw [a.symm_apply_apply]; exact h.act_mem_domain _ _ _ hx
  · show ContDiffOn ℝ ∞ (fun z : ℝ × X₂ => b (𝒢.fieldEquation z.1 (a.symm z.2))) {z | (z.1, a.symm z.2) ∈ 𝒢.domain}
    exact b.contDiff.comp_contDiffOn (h.contDiffOn_equation.comp hφd.contDiffOn (fun z hz => hz))
  · show b (𝒢.fieldEquation t (a.symm (a (𝒢.action t g (a.symm x))))) = b (𝒢.equationAction g (b.symm (b (𝒢.fieldEquation t (a.symm x)))))
    rw [a.symm_apply_apply, b.symm_apply_apply, h.equation_act _ _ _ hx]
  · show ContinuousOn (fun z : ℝ × X₂ => (c : L' →L[ℝ] L₂') ∘L 𝒢.gaugeFixing z.1 (a.symm z.2) ∘L
      (a.symm : X₂ →L[ℝ] X)) {z | (z.1, a.symm z.2) ∈ 𝒢.domain}
    exact continuousOn_const.clm_comp ((h.continuousOn_gaugeFixing.comp hφ.continuousOn (fun z hz => hz)).clm_comp
      continuousOn_const)
  · show c (𝒢.gaugeFixing t (a.symm (a (𝒢.action t g (a.symm x)))) (a.symm (a (𝒢.configurationAction g (a.symm v))))) =
      c (𝒢.gaugeFixingAction g (c.symm (c (𝒢.gaugeFixing t (a.symm x) (a.symm v)))))
    rw [a.symm_apply_apply, a.symm_apply_apply, c.symm_apply_apply, h.gaugeFixing_act _ _ _ _ hx]
  · rw [transport_infinitesimalAction]
    have : (𝒢.transport a b l c).gaugeFixing t x ∘L ((a : X →L[ℝ] X₂) ∘L 𝒢.infinitesimalAction t (a.symm x) ∘L (l.symm : L₂ →L[ℝ] L)) =
        (c : L' →L[ℝ] L₂') ∘L (𝒢.gaugeFixing t (a.symm x) ∘L 𝒢.infinitesimalAction t (a.symm x)) ∘L (l.symm : L₂ →L[ℝ] L) := by
      ext v; simp [ParametrizedGaugeSystem.transport, conjugate_apply]
    rw [this]
    exact ContinuousLinearMap.isInvertible_equiv.comp ((h.isInvertible_gaugeFixing_comp_infinitesimalAction _ _ hx).comp
      ContinuousLinearMap.isInvertible_equiv)
  · rw [transport_deformationOperator]; exact isFiniteIndex_conjugate hI _ _ _ (h.isFiniteIndex_deformationOperator _ _ hx)
  · have hf : 𝒢.action t g (a.symm x) = a.symm x := by
      have hfix' : a (𝒢.action t g (a.symm x)) = x := hfix
      have := congrArg a.symm hfix'
      simpa using this
    exact transport_actsTrivially 𝒢 a b l c g (h.actsTrivially_of_act_eq_self _ _ _ hx hf)
  · have h1 : Tendsto (fun n => ((z n).1, a.symm (z n).2)) atTop (𝓝 (z₀.1, a.symm z₀.2)) :=
      (hφ.tendsto z₀).comp hz
    have h2 : Tendsto (fun n => 𝒢.action ((z n).1, a.symm (z n).2).1 (g n) ((z n).1, a.symm (z n).2).2)
        atTop (𝓝 (a.symm y)) := by
      have := (a.symm.continuous.tendsto y).comp hy
      refine this.congr fun n => ?_
      show a.symm (a (𝒢.action (z n).1 (g n) (a.symm (z n).2))) = _
      exact a.symm_apply_apply _
    obtain ⟨φ, g₀, ξ, hφm, hξ, hg⟩ := h.exists_subseq_eq_mul_exp_of_tendsto_act _ g _ (a.symm y) hz₀ h1 h2
    refine ⟨φ, g₀, fun n => l (ξ n), hφm, ?_, fun n => ?_⟩
    · have := (l.continuous.tendsto 0).comp hξ
      rw [map_zero] at this; exact this
    · show g (φ n) = g₀ * 𝒢.expMap (l.symm (l (ξ n)))
      rw [l.symm_apply_apply]; exact hg n
end

end DeformationProblemTransport
end MonopoleEquations
