import MonopoleEquations.SectionSpacesAndFibreAlgebras.ResolventSpinorPartExtension
open scoped ContDiff Topology Manifold RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordValueSmoothExtension
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem exists_extendsSmoothly_wordValue (hL : SmoothLiftCalculus) (hM : LocalOperatorsExist) (hCD : CoordinateScaleDifferentialBounds) (hCB : CoordinateScaleBilinearBounds) (hOS : SourcesAreSmoothSections) (hP : P.IsQuaternionicUnitary)
    (𝒟 : DeformationPath B) (hX : B.configCocycle.IsOrthogonalCocycle) (hWp : B.positiveFieldCocycle.IsOrthogonalCocycle) (σX : InnerProductScale B.configCocycle.smoothSections) (hσX : IsEquivalentToCoordinateNorm σX)
    (σ0 : InnerProductScale B.positiveFieldCocycle.smoothSections) (h0 : IsEquivalentToCoordinateNorm σ0) (m : ℝ) (hres : ResolventExtendsSmoothly 𝒟 σX σ0 m) :
    ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → ∃ F : ℝ → B.configCocycle.smoothSections → B.positiveFieldCocycle.smoothSections,
      (∀ t u, 𝒜.EqOnTargets (F t u).1 ((𝒟.metric t).wordValue m (𝒟.configuration t u.1) w)) ∧ σX.ExtendsSmoothly σ0 F := by
  have hOp := hOS r s V X P 𝒜 B (𝒟.metric 0) hP
  have hLW := hL B.configCocycle.smoothSections σX B.positiveFieldCocycle.smoothSections σ0 B.positiveFieldCocycle.smoothSections σ0 B.positiveFieldCocycle.smoothSections σ0
  have hzeroOrder : ∀ K : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections, IsZerothOrderDiffOp K → ∀ F : ℝ → B.configCocycle.smoothSections → B.positiveFieldCocycle.smoothSections,
      σX.ExtendsSmoothly σ0 F → σX.ExtendsSmoothly σ0 (fun t u => K (F t u)) := fun K hK F hF =>
    hLW.2.2.2.2.1 F (fun _ => K) hF
      (fun k => ⟨fun _ => (hCD X 𝒜 _ B.positiveFieldCocycle hWp _ B.positiveFieldCocycle hWp σ0 σ0 h0 h0 K k).2.1 hK, contDiff_const⟩)
  have bil : ∀ Q : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections, IsPointwiseBilinear Q →
      ∀ F F' : ℝ → B.configCocycle.smoothSections → B.positiveFieldCocycle.smoothSections, σX.ExtendsSmoothly σ0 F → σX.ExtendsSmoothly σ0 F' →
      σX.ExtendsSmoothly σ0 (fun t u => Q (F t u) (F' t u)) := fun Q hQ F F' hF hF' =>
    hLW.2.2.2.2.2 F F' Q hF hF' (fun m j hm hj =>
      hCB X 𝒜 _ B.positiveFieldCocycle hWp _ B.positiveFieldCocycle hWp _ B.positiveFieldCocycle hWp σ0 σ0 σ0 h0 h0 h0 Q hQ m j hm hj)
  obtain ⟨Q₁, Q₂, hQ, -⟩ := hOp.2.2.2.2.2.1
  intro w
  induction w with
  | field =>
    intro _
    obtain ⟨K, hK⟩ := exists_linearMap_of_pointwise hM hWp (κ := B.configCocycle) (fun _ _ => spinorPartEmbedding r s V) (fun u =>
      ⟨fun a => (spinorPartEmbedding r s V).contDiff.comp_contDiffOn ((smoothSections_isSmoothSection u).1 a), fun a b x hx => by
        beta_reduce; rw [(smoothSections_isSmoothSection u).2 a b x hx, spinorPartEmbedding_comm_cocycle]⟩)
    refine ⟨fun _ u => K u, fun t u a x hx => ?_, ?_⟩
    · rw [hK u a x hx]; rfl
    · have hLX := hL B.configCocycle.smoothSections σX B.configCocycle.smoothSections σX B.positiveFieldCocycle.smoothSections σ0 B.positiveFieldCocycle.smoothSections σ0
      exact hLX.2.2.2.2.1 (fun _ u => u) (fun _ => K) hLX.2.1 (fun k =>
        ⟨fun _ => (hCD X 𝒜 _ B.configCocycle hX _ B.positiveFieldCocycle hWp σX σ0 hσX h0 K k).2.1 ⟨_, isSmooth_const _, hK⟩,
          contDiff_const⟩)
  | applyMap o w ih =>
    intro hw
    simp only [OperatorWord.IsAdmissible] at hw
    obtain ⟨F, hFE, hFL⟩ := ih hw.2
    obtain ⟨-, hos, ⟨L, C, hLs, hLe, -⟩, -⟩ := hOp.1 o hw.1
    obtain ⟨K, hK⟩ := exists_linearMap_of_pointwise hM hWp (κ := B.positiveFieldCocycle) L (fun u => by
      have : (fun a x => L a x (u.1 a x)) = fun a x => o.apply P a x (u.1 a x) := by
        funext a x; exact hLe a x _
      rw [this]; exact hos u.1 (smoothSections_isSmoothSection u))
    refine exists_extendsSmoothly_wordValue_of_source 𝒟 σX σ0 m hres _ (fun t u a x => o.apply P a x ((𝒟.metric t).wordValue m (𝒟.configuration t u.1) w a x))
      (fun t u => K (F t u)) (hzeroOrder K ⟨L, hLs, hK⟩ F hFL) (fun t u a x hx => ?_) (fun t u => rfl)
    rw [hK _ a x hx, hLe, hFE t u a hx]
  | momentMap w w' ih ih' =>
    intro hw
    simp only [OperatorWord.IsAdmissible] at hw
    obtain ⟨F, hFE, hFL⟩ := ih hw.1
    obtain ⟨F', hFE', hFL'⟩ := ih' hw.2
    obtain ⟨Q, hQr⟩ := exists_bilinearMap_of_const hM hWp (κ := B.positiveFieldCocycle) (κ' := B.positiveFieldCocycle) Q₁ (fun u v => by
      have : (fun a x => Q₁ (u.1 a x) (v.1 a x)) =
          fun a x => orthogonalSumMk 0 (orthogonalSumMk 0 (P.scaledMomentMap 1 (u.1 a x).fst (v.1 a x).fst)) := by
        funext a x; exact (hQ _ _).1
      rw [this]; exact (hOp.2.2.2.1 u.1 v.1 (smoothSections_isSmoothSection u) (smoothSections_isSmoothSection v)).1)
    refine exists_extendsSmoothly_wordValue_of_source 𝒟 σX σ0 m hres _ (fun t u a x => orthogonalSumMk 0 (orthogonalSumMk 0 (P.scaledMomentMap 1
        ((𝒟.metric t).wordValue m (𝒟.configuration t u.1) w a x).fst ((𝒟.metric t).wordValue m (𝒟.configuration t u.1) w' a x).fst)))
      (fun t u => Q (F t u) (F' t u)) (bil Q ⟨_, isSmooth_const _, hQr⟩ F F' hFL hFL')
      (fun t u a x hx => ?_) (fun t u => rfl)
    rw [hQr _ _ a x hx]
    beta_reduce
    rw [(hQ _ _).1, hFE t u a hx, hFE' t u a hx]
  | action w w' ih ih' =>
    intro hw
    simp only [OperatorWord.IsAdmissible] at hw
    obtain ⟨F, hFE, hFL⟩ := ih hw.1
    obtain ⟨F', hFE', hFL'⟩ := ih' hw.2
    obtain ⟨Q, hQr⟩ := exists_bilinearMap_of_const hM hWp (κ := B.positiveFieldCocycle) (κ' := B.positiveFieldCocycle) Q₂ (fun u v => by
      have : (fun a x => Q₂ (u.1 a x) (v.1 a x)) =
          fun a x => orthogonalSumMk (P.infinitesimalAction (u.1 a x).snd.fst (v.1 a x).fst) 0 := by
        funext a x; exact (hQ _ _).2
      rw [this]; exact (hOp.2.2.2.1 u.1 v.1 (smoothSections_isSmoothSection u) (smoothSections_isSmoothSection v)).2)
    refine exists_extendsSmoothly_wordValue_of_source 𝒟 σX σ0 m hres _ (fun t u a x => orthogonalSumMk (P.infinitesimalAction
        ((𝒟.metric t).wordValue m (𝒟.configuration t u.1) w a x).snd.fst ((𝒟.metric t).wordValue m (𝒟.configuration t u.1) w' a x).fst) 0)
      (fun t u => Q (F t u) (F' t u)) (bil Q ⟨_, isSmooth_const _, hQr⟩ F F' hFL hFL')
      (fun t u a x hx => ?_) (fun t u => rfl)
    rw [hQr _ _ a x hx]
    beta_reduce
    rw [(hQ _ _).2, hFE t u a hx, hFE' t u a hx]
  | constant b =>
    intro _
    obtain ⟨c0, hc0⟩ := exists_smoothSection_eqOnTargets hM hWp (hOp.2.2.2.2.1 b)
    exact exists_extendsSmoothly_wordValue_of_source 𝒟 σX σ0 m hres _ (fun _ _ _ _ => orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.basisVector (.inr b)) 0)) (fun _ _ => c0)
      (hLW.2.2.1 (fun _ => c0) (fun _ => contDiff_const)) (fun _ _ => hc0) (fun _ _ => rfl)

end WordValueSmoothExtension
end MonopoleEquations
