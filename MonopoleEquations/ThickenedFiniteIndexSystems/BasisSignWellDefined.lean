import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
import MonopoleEquations.ThickenedFiniteIndexSystems.ParametrizedGaugeSystem
import MonopoleEquations.ThickenedFiniteIndexSystems.BasisSignContinuity
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem KernelComplementBasis

theorem basisSignWellDefined_holds [Fact OrbitDirectionsEquivariant] [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact RelativeSignCalculus]
    [Fact SignIsLocallyConstantHom] : BasisSignWellDefined := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hV r R hR t x hZ hDsurj
  have hΩ : (t, x) ∈ 𝒢.domain := hZ.1
  have hOT := (Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hV
  have hDd : 𝒢.linearizedEquation t x ∘L 𝒢.infinitesimalAction t x = 0 := (hOT.2.2.2.2 t x hΩ).1 hZ.2
  have hlap := hV.isInvertible_gaugeFixing_comp_infinitesimalAction t x hΩ
  obtain ⟨hM, hc⟩ := hR.isInvertible_and_isFiniteRankLimit_sub t x hΩ
  have hc' : IsFiniteRankLimit (((𝒢.linearizedEquation t x).prod (𝒢.gaugeFixing t x)).prod 0 - R t) := hc
  refine ⟨?_, fun v hv => ?_⟩
  · have hTs := surjective_prod_of_surjective hDd hlap hDsurj
    have fk := finrank_ker_eq_rank_of_surjective (T := (𝒢.linearizedEquation t x).prod (𝒢.gaugeFixing t x)) hM hc' (hV.isFiniteIndex_deformationOperator t x hΩ) hTs
    haveI := fk.1
    exact exists_isKernelComplementBasis hDd hlap fk.2
  have hv' : IsKernelComplementBasis (𝒢.linearizedEquation t x) (𝒢.infinitesimalAction t x) v := hv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨P, hP⟩ := exists_isAdmissibleProjection hlap hv'
    exact ⟨P, hP.1, hP.2⟩
  · intro P h1 h2
    exact ⟨isInvertible_prod_of_isAdmissibleProjection hlap hM hc' hv' ⟨h1, h2⟩, basisSign_eq_relativeSign_prod hlap hM hc' hv' ⟨h1, h2⟩⟩
  · intro A η hA
    exact basisSign_comp_add_comp hDd hlap hM hc' hv' A hA η
  · intro g
    have hΩ' := hV.act_mem_domain t x g hΩ
    have hG := (hOT.2.2.2.2 t x hΩ).2 g
    have hD' : ∀ u, 𝒢.linearizedEquation t (𝒢.action t g x) u = 𝒢.equationAction g (𝒢.linearizedEquation t x ((𝒢.configurationAction g).symm u)) := fun u => by
      have := congrArg (fun f => (f u).1) hG.2
      simpa [ParametrizedGaugeSystem.deformationOperator, conjugate] using this
    have hinj := injective_of_isInvertible_comp (hV.isInvertible_gaugeFixing_comp_infinitesimalAction t _ hΩ')
    have hvg := isKernelComplementBasis_equiv_comp (𝒢.configurationAction g) (𝒢.equationAction g) hD' hG.1 hinj hDd hv'
    refine ⟨hvg, ?_⟩
    obtain ⟨P, hP⟩ := exists_isAdmissibleProjection hlap hv'
    have hPg := isAdmissibleProjection_equiv_comp (𝒢.configurationAction g) hG.1 hP
    obtain ⟨hM', hc2⟩ := hR.isInvertible_and_isFiniteRankLimit_sub t _ hΩ'
    have hc2' : IsFiniteRankLimit (((𝒢.linearizedEquation t (𝒢.action t g x)).prod (𝒢.gaugeFixing t (𝒢.action t g x))).prod 0 - R t) := hc2
    have e1 := basisSign_eq_relativeSign_prod (hV.isInvertible_gaugeFixing_comp_infinitesimalAction t _ hΩ') hM' hc2' hvg hPg
    have e0 := basisSign_eq_relativeSign_prod hlap hM hc' hv' hP
    change basisSign (R t) ((𝒢.linearizedEquation t (𝒢.action t g x)).prod (𝒢.gaugeFixing t (𝒢.action t g x))) (𝒢.infinitesimalAction t (𝒢.action t g x))
      ((𝒢.configurationAction g : X →L[ℝ] X) ∘L v) = basisSign (R t) ((𝒢.linearizedEquation t x).prod (𝒢.gaugeFixing t x)) (𝒢.infinitesimalAction t x) v
    rw [e1, e0]
    set b3 := ((𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)).prodCongr (ContinuousLinearEquiv.refl ℝ (RealCoordinateSpace r))
    have eU : ((𝒢.linearizedEquation t (𝒢.action t g x)).prod (𝒢.gaugeFixing t (𝒢.action t g x))).prod
        (P ∘L ((𝒢.configurationAction g).symm : X →L[ℝ] X)) =
        conjugate (𝒢.configurationAction g) b3 (((𝒢.linearizedEquation t x).prod (𝒢.gaugeFixing t x)).prod P) := by
      have h2 : (𝒢.linearizedEquation t (𝒢.action t g x)).prod (𝒢.gaugeFixing t (𝒢.action t g x)) =
          conjugate (𝒢.configurationAction g) ((𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)) ((𝒢.linearizedEquation t x).prod (𝒢.gaugeFixing t x)) := hG.2
      rw [h2]
      ext u <;> simp [conjugate, b3]
    rw [eU]
    have hU := isInvertible_prod_of_isAdmissibleProjection hlap hM hc' hv' hP
    refine relativeSign_conjugate_eq (R t) _ (𝒢.configurationAction g) b3 hM hU (isFiniteRankLimit_prod_sub_of_prod_zero_sub hc' P) ?_ (hR.relativeSign_conjugate_eq_one t x g hΩ)
    rw [← eU]
    exact isFiniteRankLimit_prod_sub_of_prod_zero_sub hc2' _
  · have hopen : IsOpen (Prod.fst '' 𝒢.domain) := isOpenMap_fst _ hV.isOpen_domain
    have hRt : ContinuousAt R t :=
      hR.continuousOn.continuousAt (hopen.mem_nhds ⟨(t, x), hΩ, rfl⟩)
    have c11 : Continuous fun w : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] X) => w.1.1 :=
      continuous_fst.comp continuous_fst
    have cM : ContinuousAt (fun w : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] X) => R w.1.1) ((t, x), v) :=
      ContinuousAt.comp (f := fun w : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] X) => w.1.1) hRt c11.continuousAt
    have cT : ContinuousAt (fun w : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] X) => 𝒢.deformationOperator w.1.1 w.1.2) ((t, x), v) :=
      ContinuousAt.comp (f := fun w : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] X) => w.1)
        (g := fun z : ℝ × X => 𝒢.deformationOperator z.1 z.2)
        (hOT.2.2.2.1.continuousAt (hV.isOpen_domain.mem_nhds hΩ)) continuous_fst.continuousAt
    have cδ : ContinuousAt (fun w : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] X) => 𝒢.gaugeFixing w.1.1 w.1.2) ((t, x), v) :=
      ContinuousAt.comp (f := fun w : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] X) => w.1)
        (g := fun z : ℝ × X => 𝒢.gaugeFixing z.1 z.2)
        (hV.continuousOn_gaugeFixing.continuousAt (hV.isOpen_domain.mem_nhds hΩ)) continuous_fst.continuousAt
    have cd : ContinuousAt (fun w : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] X) => 𝒢.infinitesimalAction w.1.1 w.1.2) ((t, x), v) :=
      (hOT.1.continuous.comp continuous_fst).continuousAt
    have h := eventually_surjective_and_basisSign_eq (fun w : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] X) => R w.1.1)
      (fun w => 𝒢.deformationOperator w.1.1 w.1.2) (fun w => 𝒢.linearizedEquation w.1.1 w.1.2) (fun w => 𝒢.gaugeFixing w.1.1 w.1.2)
      (fun w => 𝒢.infinitesimalAction w.1.1 w.1.2) (fun w => w.2) ((t, x), v) (fun w => rfl) cM cT cδ cd
      continuous_snd.continuousAt hlap hM hc hv'
    filter_upwards [h] with w hw
    intro hZw hBw
    obtain ⟨hMw, hcw⟩ := hR.isInvertible_and_isFiniteRankLimit_sub w.1.1 w.1.2 hZw.1
    exact hw (hV.isInvertible_gaugeFixing_comp_infinitesimalAction _ _ hZw.1) hMw hcw hBw

instance instFactBasisSignWellDefined
    [Fact OrbitDirectionsEquivariant] [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact RelativeSignCalculus] [Fact SignIsLocallyConstantHom] :
    Fact BasisSignWellDefined := ⟨basisSignWellDefined_holds⟩

end MonopoleEquations
