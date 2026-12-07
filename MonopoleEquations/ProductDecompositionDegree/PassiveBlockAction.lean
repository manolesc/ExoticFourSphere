import MonopoleEquations.ProductDecompositionDegree.PassiveConfigActionLocalOperator
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PassiveActionComplexLinearity

section
variable {r s : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}
  {HA HX X₁ Xb SA Γ : Type} [NormedAddCommGroup HA] [NormedSpace ℝ HA] [NormedAddCommGroup HX]
  [NormedSpace ℝ HX] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup Xb] [NormedSpace ℝ Xb]

theorem passiveBlockAction_apply_comm [Fact ContinuousExtensionProperties] {κq : TransitionCocycle 𝒜 W} (σs : InnerProductScale κq.smoothSections) (j : ℕ) (ιA : SA → HA) (Gs : Set SA)
    (val : Γ → HA) (hr : range val = closure (ιA '' Gs)) (E : HA →L[ℝ] HX →L[ℝ] HX)
    (Ya : HX ≃L[ℝ] (X₁ × Xb × σs.CompletedLevel j)) (Q : QuaternionicRepresentation r s W) (e : InfinitesimalGaugeAlgebra r s)
    (hcomm : ∀ g, Q.groupAction g * Q.infinitesimalAction e = Q.infinitesimalAction e * Q.groupAction g)
    (Jop : σs.CompletedLevel j →L[ℝ] σs.CompletedLevel j) (hJ : ExtendsFibreMap σs σs j j (Q.infinitesimalAction e) Jop)
    (hloc : ∀ w ∈ Gs, ∃ h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s), (∀ b, ∀ x ∈ 𝒜.chartTarget b, h b x ∈ unitary (GaugeAmbientAlgebra r s)) ∧
      ExtendsLocalOperator σs σs j j (fun u b x => Q.groupAction (h b x) (u b x))
        (fun x => (Ya (E (ιA w) (Ya.symm (0, 0, x)))).2.2)) (γ : Γ) (x : σs.CompletedLevel j) :
    (Ya (E (val γ) (Ya.symm (0, 0, Jop x)))).2.2 = Jop (Ya (E (val γ) (Ya.symm (0, 0, x)))).2.2 := by
  refine apply_eq_of_range_eq_closure ιA Gs val hr (fun w => (Ya (E w (Ya.symm (0, 0, Jop x)))).2.2)
    (fun w => Jop (Ya (E w (Ya.symm (0, 0, x)))).2.2) (continuous_thirdComponent_apply_left Ya E _)
    (Jop.continuous.comp (continuous_thirdComponent_apply_left Ya E _)) ?_ γ
  intro w hw
  obtain ⟨h, -, hl⟩ := hloc w hw
  have hc := continuous_thirdComponent_conj Ya (E (ιA w))
  have hJ' : ExtendsLocalOperator σs σs j j (fun u b x => Q.infinitesimalAction e (u b x)) (fun x => Jop x) := hJ
  have l1 : ExtendsLocalOperator σs σs j j (fun u b x => Q.groupAction (h b x) (Q.infinitesimalAction e (u b x)))
      (fun x => (Ya (E (ιA w) (Ya.symm (0, 0, Jop x)))).2.2) :=
    extendsLocalOperator_comp hJ' hl fun u v huv b x hx => congrArg (Q.groupAction (h b x)) (huv b hx)
  have l2 : ExtendsLocalOperator σs σs j j (fun u b x => Q.infinitesimalAction e (Q.groupAction (h b x) (u b x)))
      (fun x => Jop (Ya (E (ιA w) (Ya.symm (0, 0, x)))).2.2) :=
    extendsLocalOperator_comp hl hJ' fun u v huv b x hx => congrArg (Q.infinitesimalAction e) (huv b hx)
  have := eq_of_extendsLocalOperator (hc.comp Jop.continuous) (Jop.continuous.comp hc) l1 l2
    (fun u b x _ => DFunLike.congr_fun (hcomm (h b x)) (u.1 b x))
  exact congrFun this x

theorem bilin_passiveBlockAction_apply [Fact ContinuousExtensionProperties] {κq : TransitionCocycle 𝒜 W} (σs : InnerProductScale κq.smoothSections) (j : ℕ) (ιA : SA → HA) (Gs : Set SA)
    (val : Γ → HA) (hr : range val = closure (ιA '' Gs)) (E : HA →L[ℝ] HX →L[ℝ] HX)
    (Ya : HX ≃L[ℝ] (X₁ × Xb × σs.CompletedLevel j)) (Q : QuaternionicRepresentation r s W) (hQV : Q.IsQuaternionicUnitary)
    (G : OrthonormalFrameMetric 𝒜) (ip : σs.CompletedLevel j →L[ℝ] σs.CompletedLevel j →L[ℝ] ℝ) (hip : ExtendsScaledL2Inner G σs j j 1 ip)
    (hloc : ∀ w ∈ Gs, ∃ h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s), (∀ b, ∀ x ∈ 𝒜.chartTarget b, h b x ∈ unitary (GaugeAmbientAlgebra r s)) ∧
      ExtendsLocalOperator σs σs j j (fun u b x => Q.groupAction (h b x) (u b x))
        (fun x => (Ya (E (ιA w) (Ya.symm (0, 0, x)))).2.2)) (γ : Γ) (x y : σs.CompletedLevel j) :
    ip (Ya (E (val γ) (Ya.symm (0, 0, x)))).2.2 (Ya (E (val γ) (Ya.symm (0, 0, y)))).2.2 = ip x y := by
  refine apply_eq_of_range_eq_closure ιA Gs val hr
    (fun w => ip (Ya (E w (Ya.symm (0, 0, x)))).2.2 (Ya (E w (Ya.symm (0, 0, y)))).2.2)
    (fun _ => ip x y) ((ip.continuous.comp (continuous_thirdComponent_apply_left Ya E _)).clm_apply (continuous_thirdComponent_apply_left Ya E _))
    continuous_const ?_ γ
  intro w hw
  obtain ⟨h, hu, hl⟩ := hloc w hw
  exact pairing_eq_of_extendsLocalOperator_orthogonal σs G j ip hip _ (continuous_thirdComponent_conj Ya (E (ιA w))) (fun b x => Q.groupAction (h b x)) hl
    (fun b x hx v v' => inner_groupAction_of_mem_unitary hQV _ (hu b x hx) v v') x y

end
end PassiveActionComplexLinearity
end MonopoleEquations
