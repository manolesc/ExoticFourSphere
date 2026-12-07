import MonopoleEquations.ProductDecompositionDegree.TransportConjugation
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace DeformationProblemTransport
open ParametrizedGaugeSystem

lemma norm_comp_comp_symm_le {Y Y₂ : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y₂]
    [NormedSpace ℝ Y₂] (b : Y ≃L[ℝ] Y₂) (A : Y →L[ℝ] Y) (K : ℝ) (hA : ‖A‖ ≤ K) :
    ‖(b : Y →L[ℝ] Y₂) ∘L A ∘L (b.symm : Y₂ →L[ℝ] Y)‖ ≤ ‖(b : Y →L[ℝ] Y₂)‖ * K * ‖(b.symm : Y₂ →L[ℝ] Y)‖ := by
  calc ‖(b : Y →L[ℝ] Y₂) ∘L A ∘L (b.symm : Y₂ →L[ℝ] Y)‖
      ≤ ‖(b : Y →L[ℝ] Y₂)‖ * ‖A ∘L (b.symm : Y₂ →L[ℝ] Y)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(b : Y →L[ℝ] Y₂)‖ * (‖A‖ * ‖(b.symm : Y₂ →L[ℝ] Y)‖) := by
        gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(b : Y →L[ℝ] Y₂)‖ * (K * ‖(b.symm : Y₂ →L[ℝ] Y)‖) := by gcongr
    _ = _ := by ring

section
variable {X Y L L' X₂ Y₂ L₂ L₂' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup Y₂]
  [NormedSpace ℝ Y₂] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [NormedAddCommGroup L₂'] [NormedSpace ℝ L₂'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G) (a : X ≃L[ℝ] X₂) (b : Y ≃L[ℝ] Y₂) (l : L ≃L[ℝ] L₂) (c : L' ≃L[ℝ] L₂')

theorem transport_admitsCutoffPerturbation (hC : ApproximableIsClosedIdeal) (hB : SmoothBumpFunctionProperties) [CompleteSpace Y] [CompleteSpace L] [CompleteSpace Y₂]
    [CompleteSpace L₂] (hA : 𝒢.AdmitsCutoffPerturbation) : (𝒢.transport a b l c).AdmitsCutoffPerturbation := by
  have hφ : Continuous fun z : ℝ × X₂ => (z.1, a.symm z.2) :=
    continuous_fst.prodMk (a.symm.continuous.comp continuous_snd)
  refine ⟨(hB.2 X X₂).2 a hA.hasSmoothBumpFunction, fun ξ y => ?_, fun z g z₀ C hz₀ hz hCb => ?_⟩
  · show IsFiniteRankLimit (fderiv ℝ (fun η => b (𝒢.equationAction (𝒢.expMap (l.symm η)) (b.symm y))) ξ)
    have : (fun η => b (𝒢.equationAction (𝒢.expMap (l.symm η)) (b.symm y))) =
        b ∘ ((fun η => 𝒢.equationAction (𝒢.expMap η) (b.symm y)) ∘ l.symm) := rfl
    rw [this, b.comp_fderiv, l.symm.comp_right_fderiv]
    have h1 := (hC L₂ L Y).2.2.2.2.2.1 _ (l.symm : L₂ →L[ℝ] L) (hA.isFiniteRankLimit_fderiv_equationAction (l.symm ξ) (b.symm y))
    exact (hC L₂ Y Y₂).2.2.2.2.1 _ (b : Y →L[ℝ] Y₂) h1
  · have hb : ∀ n, ‖𝒢.action ((z n).1, a.symm (z n).2).1 (g n) ((z n).1, a.symm (z n).2).2‖ ≤
        ‖(a.symm : X₂ →L[ℝ] X)‖ * C := by
      intro n
      have e : 𝒢.action (z n).1 (g n) (a.symm (z n).2) =
          (a.symm : X₂ →L[ℝ] X) ((𝒢.transport a b l c).action (z n).1 (g n) (z n).2) := (a.symm_apply_apply _).symm
      show ‖𝒢.action (z n).1 (g n) (a.symm (z n).2)‖ ≤ _
      rw [e]
      exact ((a.symm : X₂ →L[ℝ] X).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCb n) (norm_nonneg _))
    obtain ⟨K, hK⟩ := hA.exists_norm_equationAction_le (fun n => ((z n).1, a.symm (z n).2)) g (z₀.1, a.symm z₀.2) _ hz₀
      ((hφ.tendsto z₀).comp hz) hb
    refine ⟨‖(b : Y →L[ℝ] Y₂)‖ * K * ‖(b.symm : Y₂ →L[ℝ] Y)‖, fun n => ⟨?_, ?_⟩⟩
    · rw [show (((𝒢.transport a b l c).equationAction (g n)⁻¹ : Y₂ ≃L[ℝ] Y₂) : Y₂ →L[ℝ] Y₂) = _ from coe_conjugateHom_apply b 𝒢.equationAction _]
      exact norm_comp_comp_symm_le b _ K (hK n).1
    · rw [show (((𝒢.transport a b l c).equationAction (g n) : Y₂ ≃L[ℝ] Y₂) : Y₂ →L[ℝ] Y₂) = _ from coe_conjugateHom_apply b 𝒢.equationAction _]
      exact norm_comp_comp_symm_le b _ K (hK n).2

theorem transport_invariantOrientation (hC : ApproximableIsClosedIdeal) (hS : SignIsLocallyConstantHom) [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L']
    [CompleteSpace X₂] [CompleteSpace Y₂] [CompleteSpace L₂'] (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0)
    (hO : 𝒢.InvariantOrientation 0 R) :
    (𝒢.transport a b l c).InvariantOrientation 0 (fun t => conjugate a ((b.prodCongr c).prodCongr (.refl ℝ (RealCoordinateSpace 0))) (R t)) := by
  refine ⟨?_, fun t x hx => ?_, fun t x g hx => ?_⟩
  · have hsub : Prod.fst '' (𝒢.transport a b l c).domain ⊆ Prod.fst '' 𝒢.domain := by
      rintro _ ⟨z, hz, rfl⟩; exact ⟨(z.1, a.symm z.2), hz, rfl⟩
    unfold conjugate
    exact continuousOn_const.clm_comp ((hO.continuousOn.mono hsub).clm_comp continuousOn_const)
  · obtain ⟨hi, hc⟩ := hO.isInvertible_and_isFiniteRankLimit_sub t (a.symm x) hx
    refine ⟨isInvertible_conjugate _ _ _ hi, ?_⟩
    have e : ((𝒢.transport a b l c).deformationOperator t x).prod (0 : X₂ →L[ℝ] RealCoordinateSpace 0) =
        conjugate a ((b.prodCongr c).prodCongr (.refl ℝ (RealCoordinateSpace 0))) ((𝒢.deformationOperator t (a.symm x)).prod 0) := by
      rw [transport_deformationOperator]
      refine ContinuousLinearMap.ext fun v => ?_
      rfl
    rw [e, conjugate_sub]
    exact isFiniteRankLimit_conjugate hC _ _ _ hc
  · have e : conjugate ((𝒢.transport a b l c).configurationAction g) ((((𝒢.transport a b l c).equationAction g).prodCongr ((𝒢.transport a b l c).gaugeFixingAction g)).prodCongr
        (.refl ℝ (RealCoordinateSpace 0))) (conjugate a ((b.prodCongr c).prodCongr (.refl ℝ (RealCoordinateSpace 0))) (R t)) =
        conjugate a ((b.prodCongr c).prodCongr (.refl ℝ (RealCoordinateSpace 0)))
          (conjugate (𝒢.configurationAction g) (((𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)).prodCongr (.refl ℝ (RealCoordinateSpace 0))) (R t)) := by
      have hs : ∀ v, ((𝒢.transport a b l c).configurationAction g).symm v = a ((𝒢.configurationAction g).symm (a.symm v)) := fun v => rfl
      have hY : ∀ y, (𝒢.transport a b l c).equationAction g y = b (𝒢.equationAction g (b.symm y)) := fun y => rfl
      have hL : ∀ y, (𝒢.transport a b l c).gaugeFixingAction g y = c (𝒢.gaugeFixingAction g (c.symm y)) := fun y => rfl
      refine ContinuousLinearMap.ext fun v => ?_
      simp [conjugate_apply, hs, hY, hL]
    rw [e]
    exact relativeSign_conjugate_eq_one hS _ _ _ _ (hO.isInvertible_and_isFiniteRankLimit_sub _ _ hx).1 (hO.relativeSign_conjugate_eq_one _ _ g hx)
end

section
variable {X Y L L' X₂ Y₂ L₂ L₂' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup Y₂]
  [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂]
  [NormedAddCommGroup L₂'] [NormedSpace ℝ L₂'] [CompleteSpace L₂'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G) (a : X ≃L[ℝ] X₂) (b : Y ≃L[ℝ] Y₂) (l : L ≃L[ℝ] L₂) (c : L' ≃L[ℝ] L₂')

theorem transport_hasDegree_iff (hD : DegreeNaturalityUnderIso) (hB : DegreeWellDefined) (hR : RelativeSignCalculus) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0)
    (hG : 𝒢.IsOrientedIndexZero R)
    (hG₂ : (𝒢.transport a b l c).IsOrientedIndexZero (fun t => conjugate a ((b.prodCongr c).prodCongr (.refl ℝ (RealCoordinateSpace 0))) (R t)))
    (t : ℝ) (n : ℤ) :
    (𝒢.transport a b l c).HasDegree (fun t => conjugate a ((b.prodCongr c).prodCongr (.refl ℝ (RealCoordinateSpace 0))) (R t)) t n ↔
      𝒢.HasDegree R t n := by
  by_cases hΩ : ∃ x, (t, x) ∈ 𝒢.domain
  · obtain ⟨x, hx⟩ := hΩ
    have hRi := (hG.invariantOrientation.isInvertible_and_isFiniteRankLimit_sub t x hx).1
    have iso1 : 𝒢.IsAffineIsoAt t (𝒢.transport a b l c) t a 0 b c :=
      { exists_intertwining_of_source := fun g => ⟨g, fun x => by
            show a (𝒢.action t g (a.symm (a x + 0))) = a (𝒢.action t g x) + 0
            rw [add_zero, add_zero, a.symm_apply_apply], fun y => by
            show b (𝒢.equationAction g (b.symm (b y))) = b (𝒢.equationAction g y)
            rw [b.symm_apply_apply]⟩
        exists_intertwining_of_target := fun g => ⟨g, fun x => by
            show a (𝒢.action t g (a.symm (a x + 0))) = a (𝒢.action t g x) + 0
            rw [add_zero, add_zero, a.symm_apply_apply], fun y => by
            show b (𝒢.equationAction g (b.symm (b y))) = b (𝒢.equationAction g y)
            rw [b.symm_apply_apply]⟩
        mem_domain_iff := fun x => by
          show _ ↔ (t, a.symm (a x + 0)) ∈ 𝒢.domain
          rw [add_zero, a.symm_apply_apply]
        fieldEquation_map := fun x _ => by
          show b (𝒢.fieldEquation t (a.symm (a x + 0))) = b (𝒢.fieldEquation t x)
          rw [add_zero, a.symm_apply_apply]
        gaugeFixing_map := fun x v _ => by
          show c (𝒢.gaugeFixing t (a.symm (a x + 0)) (a.symm (a v))) = c (𝒢.gaugeFixing t x v)
          rw [add_zero, a.symm_apply_apply, a.symm_apply_apply] }
    have iso2 : (𝒢.transport a b l c).IsAffineIsoAt t 𝒢 t a.symm 0 b.symm c.symm :=
      { exists_intertwining_of_source := fun g => ⟨g, fun x => by
            show 𝒢.action t g (a.symm x + 0) = a.symm (a (𝒢.action t g (a.symm x))) + 0
            rw [add_zero, add_zero, a.symm_apply_apply], fun y => by
            show 𝒢.equationAction g (b.symm y) = b.symm (b (𝒢.equationAction g (b.symm y)))
            rw [b.symm_apply_apply]⟩
        exists_intertwining_of_target := fun g => ⟨g, fun x => by
            show 𝒢.action t g (a.symm x + 0) = a.symm (a (𝒢.action t g (a.symm x))) + 0
            rw [add_zero, add_zero, a.symm_apply_apply], fun y => by
            show 𝒢.equationAction g (b.symm y) = b.symm (b (𝒢.equationAction g (b.symm y)))
            rw [b.symm_apply_apply]⟩
        mem_domain_iff := fun x => by
          show (t, a.symm x) ∈ 𝒢.domain ↔ (t, a.symm x + 0) ∈ 𝒢.domain
          rw [add_zero]
        fieldEquation_map := fun x _ => by
          show 𝒢.fieldEquation t (a.symm x + 0) = b.symm (b (𝒢.fieldEquation t (a.symm x)))
          rw [add_zero, b.symm_apply_apply]
        gaugeFixing_map := fun x v _ => by
          show 𝒢.gaugeFixing t (a.symm x + 0) (a.symm v) = c.symm (c (𝒢.gaugeFixing t (a.symm x) (a.symm v)))
          rw [add_zero, c.symm_apply_apply] }
    have k1 : relativeSign (conjugate a ((b.prodCongr c).prodCongr (.refl ℝ (RealCoordinateSpace 0))) (R t))
        (conjugate a ((b.prodCongr c).prodCongr (.refl ℝ (RealCoordinateSpace 0))) (R t)) = 1 :=
      (hR X₂ ((Y₂ × L₂') × RealCoordinateSpace 0)).1 _ (isInvertible_conjugate _ _ _ hRi)
    have e2 : conjugate a.symm ((b.symm.prodCongr c.symm).prodCongr (.refl ℝ (RealCoordinateSpace 0)))
        (conjugate a ((b.prodCongr c).prodCongr (.refl ℝ (RealCoordinateSpace 0))) (R t)) = R t := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp [conjugate_apply]
    have k2 : relativeSign (R t) (R t) = 1 := (hR X ((Y × L') × RealCoordinateSpace 0)).1 _ hRi
    constructor
    · intro hn
      have := hD X₂ Y₂ L₂ L₂' G (𝒢.transport a b l c) _ hG₂ X Y L L' G 𝒢 R hG t t a.symm 0 b.symm c.symm n iso2 hn
      simp only [e2, k2, one_mul] at this
      exact this
    · intro hn
      have := hD X Y L L' G 𝒢 R hG X₂ Y₂ L₂ L₂' G (𝒢.transport a b l c) _ hG₂ t t a 0 b c n iso1 hn
      simp only [k1, one_mul] at this
      exact this
  · have z1 : 𝒢.zeroSetOn {t} = ∅ := by
      ext ⟨s, x⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hx, -⟩, hs⟩
      have hs' : s = t := hs
      subst hs'
      exact hΩ ⟨x, hx⟩
    have z2 : (𝒢.transport a b l c).zeroSetOn {t} = ∅ := by
      ext ⟨s, x⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hx, -⟩, hs⟩
      have hs' : s = t := hs
      subst hs'
      exact hΩ ⟨a.symm x, hx⟩
    have d1 := (hB X Y L L' G 𝒢 R hG t).2.1 z1
    have u1 := (hB X Y L L' G 𝒢 R hG t).2.2.1
    have d2 := (hB X₂ Y₂ L₂ L₂' G (𝒢.transport a b l c) _ hG₂ t).2.1 z2
    have u2 := (hB X₂ Y₂ L₂ L₂' G (𝒢.transport a b l c) _ hG₂ t).2.2.1
    constructor
    · intro hn
      have := u2 _ _ hn d2
      subst this
      exact d1
    · intro hn
      have := u1 _ _ hn d1
      subst this
      exact d2
end
end DeformationProblemTransport

open DeformationProblemTransport in
theorem transport_preserves_orientedDegree [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact SignIsLocallyConstantHom] [Fact RelativeSignCalculus] [Fact DegreeWellDefined]
    [Fact DegreeNaturalityUnderIso] [Fact SmoothBumpFunctionProperties] : TransportPreservesOrientedDegree := by
  intro X _ _ _ Y _ _ _ L _ _ _ L' _ _ _ X₂ _ _ _ Y₂ _ _ _ L₂ _ _ _ L₂' _ _ _ G _ 𝒢 a b l c R hG
  have hG₂ : (𝒢.transport a b l c).IsOrientedIndexZero (fun t => conjugate a ((b.prodCongr c).prodCongr (.refl ℝ (RealCoordinateSpace 0))) (R t)) :=
    ⟨transport_isAdmissible 𝒢 a b l c (Fact.out : IndexCalculus) hG.isAdmissible,
     transport_admitsCutoffPerturbation 𝒢 a b l c (Fact.out : ApproximableIsClosedIdeal) (Fact.out : SmoothBumpFunctionProperties) hG.cutoffPerturbable,
     transport_invariantOrientation 𝒢 a b l c (Fact.out : ApproximableIsClosedIdeal) (Fact.out : SignIsLocallyConstantHom) R hG.invariantOrientation⟩
  exact ⟨hG₂, fun t x ξ => transport_infinitesimalAction_apply 𝒢 a b l c t x ξ, fun t n =>
    transport_hasDegree_iff 𝒢 a b l c (Fact.out : DegreeNaturalityUnderIso) (Fact.out : DegreeWellDefined) (Fact.out : RelativeSignCalculus) R hG hG₂ t n⟩

instance instFactTransportPreservesOrientedDegree
    [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact SignIsLocallyConstantHom] [Fact RelativeSignCalculus] [Fact DegreeWellDefined]
    [Fact DegreeNaturalityUnderIso] [Fact SmoothBumpFunctionProperties] : Fact TransportPreservesOrientedDegree := ⟨transport_preserves_orientedDegree⟩
end MonopoleEquations
