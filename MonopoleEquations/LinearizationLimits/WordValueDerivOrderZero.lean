import MonopoleEquations.LinearizationLimits.OrderZeroWithAdjointBundleMap
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace OrderZeroSectionOperators

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

set_option maxHeartbeats 1600000 in
theorem exists_linearMap_wordValueDeriv_isOrderZeroWithAdjoint (hD : BundleMapOrderZeroWithAdjoint) (hO : OrderZeroOperatorCalculus) (hDG : DeformationOperatorGlobalProperties) (hDA : DeformationOperatorLocalCalculus) (hGr : ExistsResolventOnSections) (hV : WordValuesAreSections)
    (hOp : SourcesAreSmoothSections) (hCo : ExistsCoordinateScale) (hCA : HasSmoothSectionCalculus) (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (m : ℝ) (c : Configuration 𝒜 r s V)
    (hm : 0 < m) (hc : M.IsSmoothConfigurationSection c) : ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → ∃ (K : B.configCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections)
      (Ks : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections), (∀ u, (K u).1 = M.wordValueDeriv m c u.1 w) ∧ IsOrderZeroWithAdjoint M.frameGeometry K Ks := by
  obtain ⟨hWpV, hWnegV, hTgV, -, hWpI, -, hXI, -, -⟩ := hDG r s V X P 𝒜 B M hP
  have hPV : B.positiveActionCocycle.IsOrthogonalCocycle := isOrthogonalCocycle_of_orthogonalSum_left hWpV
  have hXV : B.configCocycle.IsOrthogonalCocycle := (hCA M.frameGeometry (B.cotangentTensorCocycle B.adjointCocycle) B.positiveActionCocycle).orthogonalSum_isOrthogonalCocycle hTgV hPV
  have hsm : HasCoordinateL2Scale M.frameGeometry B.negativeFieldCocycle := (hCo X 𝒜 _ B.negativeFieldCocycle hWnegV).1 M.frameGeometry
  obtain ⟨Dp, Dm, T, hops, -, -, hord⟩ := hGr r s V X P 𝒜 B M hP m c.potential hm hc.1.isConnection
  have hT : IsOrderZeroWithAdjointSameScale M.frameGeometry T T := fun σ hσ hl => by
    obtain ⟨τ, hτ, hτl⟩ := hsm
    exact (hord σ τ hσ hτ hl hτl).2.2.2.2.1
  have hTD : IsOrderZeroWithAdjoint M.frameGeometry (T ∘ₗ Dm) (Dp ∘ₗ T) := fun τ σ hτ hσ hτl hl =>
    (hord σ τ hσ hτ hl hτl).2.2.2.2.2.1
  obtain ⟨hop, -, -, hprod, -, ⟨Q₁, Q₂, hQ, -⟩, -⟩ := hOp r s V X P 𝒜 B M hP
  have hval : ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → M.wordValue m c w ∈ B.positiveFieldCocycle.smoothSections := fun w hw =>
    ((hV r s V X P 𝒜 B M hP m c hm hc).1 w hw).1
  have STEP := exists_isOrderZeroWithAdjoint_inverse_comp hD hO hDG hDA hP M m c.potential hc.1.isConnection hops hT hTD hsm hXV
  obtain ⟨Kφ, Kφs, hKφ, hKφO⟩ := exists_isOrderZeroWithAdjoint_of_bundleMap hD M.frameGeometry hXV hWpV
    (fun _ _ => orthogonalSumProd (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) 0) (fun _ => contDiffOn_const) (fun u hu => by
      rw [hWpI]
      refine ⟨?_, ?_, ?_⟩
      · exact ((hXI u).1 hu).2
      · exact (hCA M.frameGeometry B.adjointCocycle B.adjointCocycle).isSmoothSection_zero
      · exact (hCA M.frameGeometry (B.selfDualCocycle B.adjointCocycle) (B.selfDualCocycle B.adjointCocycle)).isSmoothSection_zero)
  have hz : IsOrderZeroWithAdjoint M.frameGeometry (0 : B.configCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections) 0 := IsOrderZeroWithAdjoint.zero hO ⟨Kφ, Kφs, hKφO⟩
  intro w
  induction w with
  | field =>
    intro _
    refine ⟨Kφ, Kφs, fun u => ?_, hKφO⟩
    funext a x
    by_cases hx : x ∈ 𝒜.chartTarget a
    · rw [hKφ u a x hx]; rfl
    · rw [(Kφ u).2.2 a x hx]; show _ = orthogonalSumMk (u.1 a x).snd 0; rw [u.2.2 a x hx]; rfl
  | applyMap o w ih =>
    intro hw
    have hw' : o.IsAdmissible B ∧ w.IsAdmissible B := hw
    obtain ⟨Kw, Kws, hKw, hKwO⟩ := ih hw'.2
    obtain ⟨-, hoS, ⟨L, C, hL, hLapp, -⟩, -⟩ := hop o hw'.1
    obtain ⟨O, Os, hOf, hOO⟩ := exists_isOrderZeroWithAdjoint_of_bundleMap hD M.frameGeometry hWpV hWpV L hL (fun u hu => by
      have e : (fun a x => L a x (u a x)) = fun a x => o.apply P a x (u a x) := by
        funext a x; exact hLapp a x _
      rw [e]; exact hoS u hu)
    obtain ⟨K, Ks, hK, hKO⟩ := STEP (M.wordValue m c (.applyMap o w)) (hval _ hw) (O ∘ₗ Kw) (Kws ∘ₗ Os)
      (hKwO.comp_sameScale hO hOO.isOrderZeroWithAdjointSameScale)
      (fun u a x => o.apply P a x (M.wordValueDeriv m c u w a x) -
        P.compositeOperatorDirectionalDeriv (M.frame a) (c.potential a) (fun y => (u a y).fst) (M.wordValue m c (.applyMap o w) a) x)
      (fun u a x hx => by
        beta_reduce
        rw [LinearMap.comp_apply, hOf _ a x hx, hKw, hLapp])
    exact ⟨K, Ks, fun u => by rw [hK u]; rfl, hKO⟩
  | momentMap w w' ih ih' =>
    intro hw
    have hw2 : w.IsAdmissible B ∧ w'.IsAdmissible B := hw
    obtain ⟨Kw, Kws, hKw, hKwO⟩ := ih hw2.1
    obtain ⟨Kw', Kws', hKw', hKwO'⟩ := ih' hw2.2
    have hv := hval w hw2.1
    have hv' := hval w' hw2.2
    obtain ⟨QR, QRs, hQR, hQRO⟩ := exists_isOrderZeroWithAdjoint_of_bundleMap hD M.frameGeometry hWpV hWpV (fun a x => Q₁.flip (M.wordValue m c w' a x))
      (fun a => Q₁.flip.contDiff.comp_contDiffOn (hv'.1.1 a)) (fun u hu => by
        have e : (fun a x => Q₁.flip (M.wordValue m c w' a x) (u a x)) =
            fun a x => orthogonalSumMk 0 (orthogonalSumMk 0 (P.scaledMomentMap 1 (u a x).fst (M.wordValue m c w' a x).fst)) := by
          funext a x; exact (hQ _ _).1
        rw [e]; exact (hprod u _ hu hv'.1).1)
    obtain ⟨QL, QLs, hQL, hQLO⟩ := exists_isOrderZeroWithAdjoint_of_bundleMap hD M.frameGeometry hWpV hWpV (fun a x => Q₁ (M.wordValue m c w a x))
      (fun a => Q₁.contDiff.comp_contDiffOn (hv.1.1 a)) (fun u hu => by
        have e : (fun a x => Q₁ (M.wordValue m c w a x) (u a x)) =
            fun a x => orthogonalSumMk 0 (orthogonalSumMk 0 (P.scaledMomentMap 1 (M.wordValue m c w a x).fst (u a x).fst)) := by
          funext a x; exact (hQ _ _).1
        rw [e]; exact (hprod _ u hv.1 hu).1)
    obtain ⟨K, Ks, hK, hKO⟩ := STEP (M.wordValue m c (.momentMap w w')) (hval _ hw) (QR ∘ₗ Kw + QL ∘ₗ Kw')
      (Kws ∘ₗ QRs + Kws' ∘ₗ QLs) ((hKwO.comp_sameScale hO hQRO.isOrderZeroWithAdjointSameScale).add hO (hKwO'.comp_sameScale hO hQLO.isOrderZeroWithAdjointSameScale))
      (fun u a x => orthogonalSumMk 0 (orthogonalSumMk 0 (P.scaledMomentMap 1 (M.wordValueDeriv m c u w a x).fst (M.wordValue m c w' a x).fst +
        P.scaledMomentMap 1 (M.wordValue m c w a x).fst (M.wordValueDeriv m c u w' a x).fst)) -
        P.compositeOperatorDirectionalDeriv (M.frame a) (c.potential a) (fun y => (u a y).fst) (M.wordValue m c (.momentMap w w') a) x)
      (fun u a x hx => by
        beta_reduce
        simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, LinearMap.comp_apply]
        rw [hQR _ a x hx, hQL _ a x hx, hKw, hKw', ContinuousLinearMap.flip_apply, (hQ _ _).1,
          (hQ _ _).1, orthogonalSumMk_add, orthogonalSumMk_add]
        simp only [add_zero])
    exact ⟨K, Ks, fun u => by rw [hK u]; rfl, hKO⟩
  | action w w' ih ih' =>
    intro hw
    have hw2 : w.IsAdmissible B ∧ w'.IsAdmissible B := hw
    obtain ⟨Kw, Kws, hKw, hKwO⟩ := ih hw2.1
    obtain ⟨Kw', Kws', hKw', hKwO'⟩ := ih' hw2.2
    have hv := hval w hw2.1
    have hv' := hval w' hw2.2
    obtain ⟨QR, QRs, hQR, hQRO⟩ := exists_isOrderZeroWithAdjoint_of_bundleMap hD M.frameGeometry hWpV hWpV (fun a x => Q₂.flip (M.wordValue m c w' a x))
      (fun a => Q₂.flip.contDiff.comp_contDiffOn (hv'.1.1 a)) (fun u hu => by
        have e : (fun a x => Q₂.flip (M.wordValue m c w' a x) (u a x)) =
            fun a x => orthogonalSumMk (P.infinitesimalAction (u a x).snd.fst (M.wordValue m c w' a x).fst) 0 := by
          funext a x; exact (hQ _ _).2
        rw [e]; exact (hprod u _ hu hv'.1).2)
    obtain ⟨QL, QLs, hQL, hQLO⟩ := exists_isOrderZeroWithAdjoint_of_bundleMap hD M.frameGeometry hWpV hWpV (fun a x => Q₂ (M.wordValue m c w a x))
      (fun a => Q₂.contDiff.comp_contDiffOn (hv.1.1 a)) (fun u hu => by
        have e : (fun a x => Q₂ (M.wordValue m c w a x) (u a x)) =
            fun a x => orthogonalSumMk (P.infinitesimalAction (M.wordValue m c w a x).snd.fst (u a x).fst) 0 := by
          funext a x; exact (hQ _ _).2
        rw [e]; exact (hprod _ u hv.1 hu).2)
    obtain ⟨K, Ks, hK, hKO⟩ := STEP (M.wordValue m c (.action w w')) (hval _ hw) (QR ∘ₗ Kw + QL ∘ₗ Kw')
      (Kws ∘ₗ QRs + Kws' ∘ₗ QLs) ((hKwO.comp_sameScale hO hQRO.isOrderZeroWithAdjointSameScale).add hO (hKwO'.comp_sameScale hO hQLO.isOrderZeroWithAdjointSameScale))
      (fun u a x => orthogonalSumMk (P.infinitesimalAction (M.wordValueDeriv m c u w a x).snd.fst (M.wordValue m c w' a x).fst +
        P.infinitesimalAction (M.wordValue m c w a x).snd.fst (M.wordValueDeriv m c u w' a x).fst) 0 -
        P.compositeOperatorDirectionalDeriv (M.frame a) (c.potential a) (fun y => (u a y).fst) (M.wordValue m c (.action w w') a) x)
      (fun u a x hx => by
        beta_reduce
        simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, LinearMap.comp_apply]
        rw [hQR _ a x hx, hQL _ a x hx, hKw, hKw', ContinuousLinearMap.flip_apply, (hQ _ _).2,
          (hQ _ _).2, orthogonalSumMk_add]
        simp only [add_zero])
    exact ⟨K, Ks, fun u => by rw [hK u]; rfl, hKO⟩
  | constant b =>
    intro hw
    obtain ⟨K, Ks, hK, hKO⟩ := STEP (M.wordValue m c (.constant b)) (hval _ hw) 0 0 hz
      (fun u a x => -P.compositeOperatorDirectionalDeriv (M.frame a) (c.potential a) (fun y => (u a y).fst) (M.wordValue m c (.constant b) a) x)
      (fun u a x hx => by
        beta_reduce
        simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero, Pi.zero_apply, zero_sub])
    exact ⟨K, Ks, fun u => by rw [hK u]; rfl, hKO⟩

end
end OrderZeroSectionOperators

open OrderZeroSectionOperators in
theorem wordValueDerivOrderZero_holds [Fact ExistsResolventOnSections] [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections] [Fact DeformationOperatorGlobalProperties] [Fact DeformationOperatorLocalCalculus] [Fact BundleMapOrderZeroWithAdjoint]
    [Fact OrderZeroOperatorCalculus] [Fact HasSmoothSectionCalculus] [Fact ExistsCoordinateScale] : WordValueDerivIsOrderZero := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP m c hm hc w hw
  obtain ⟨K, Ks, h1, h2⟩ := exists_linearMap_wordValueDeriv_isOrderZeroWithAdjoint (Fact.out : BundleMapOrderZeroWithAdjoint) (Fact.out : OrderZeroOperatorCalculus) (Fact.out : DeformationOperatorGlobalProperties)
    (Fact.out : DeformationOperatorLocalCalculus) (Fact.out : ExistsResolventOnSections) (Fact.out : WordValuesAreSections) (Fact.out : SourcesAreSmoothSections) (Fact.out : ExistsCoordinateScale)
    (@Fact.out HasSmoothSectionCalculus _) hP M m c hm hc w hw
  exact ⟨K, Ks, h1, h2⟩

instance instFactDeformationValuesAreSections
    [Fact ExistsResolventOnSections] [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections] [Fact DeformationOperatorGlobalProperties] [Fact DeformationOperatorLocalCalculus] [Fact BundleMapOrderZeroWithAdjoint]
    [Fact OrderZeroOperatorCalculus] [Fact HasSmoothSectionCalculus] [Fact ExistsCoordinateScale] : Fact WordValueDerivIsOrderZero := ⟨wordValueDerivOrderZero_holds⟩

end MonopoleEquations
