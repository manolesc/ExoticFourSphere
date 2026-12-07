import MonopoleEquations.ThickenedFiniteIndexSystems.TrivialBundleChartOrientation
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TrivialBundleCharts
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G)

open Classical in
def orbitZeroSetChartMap {r : ℕ} (ψ : ℝ × RealCoordinateSpace r → X) (y₀ : 𝒢.orbitZeroSet) (v : ℝ × RealCoordinateSpace r) : 𝒢.orbitZeroSet :=
  if h : (v.1, ψ v) ∈ 𝒢.zeroSet then ⟨𝒢.toOrbitSpace (v.1, ψ v), _, h, rfl⟩ else y₀

theorem orbitZeroSetChartMap_of_mem_zeroSet {r : ℕ} {ψ : ℝ × RealCoordinateSpace r → X} (y₀ : 𝒢.orbitZeroSet) {v : ℝ × RealCoordinateSpace r} (h : (v.1, ψ v) ∈ 𝒢.zeroSet) :
    orbitZeroSetChartMap 𝒢 ψ y₀ v = ⟨𝒢.toOrbitSpace (v.1, ψ v), _, h, rfl⟩ := by
  simp [orbitZeroSetChartMap, h]

theorem coe_orbitZeroSetChartMap {r : ℕ} {V : Set (ℝ × RealCoordinateSpace r)} {ψ : ℝ × RealCoordinateSpace r → X} (hch : 𝒢.IsLiftedChart V ψ) (y₀ : 𝒢.orbitZeroSet)
    {v : ℝ × RealCoordinateSpace r} (hv : v ∈ V) : (orbitZeroSetChartMap 𝒢 ψ y₀ v : 𝒢.OrbitSpace) = 𝒢.toOrbitSpace (v.1, ψ v) := by
  rw [orbitZeroSetChartMap_of_mem_zeroSet 𝒢 y₀ (hch.mem_zeroSet v hv)]

theorem injOn_orbitZeroSetChartMap {r : ℕ} {V : Set (ℝ × RealCoordinateSpace r)} {ψ : ℝ × RealCoordinateSpace r → X} (hch : 𝒢.IsLiftedChart V ψ) (y₀ : 𝒢.orbitZeroSet) :
    InjOn (orbitZeroSetChartMap 𝒢 ψ y₀) V := by
  intro v hv w hw h
  have := congrArg Subtype.val h
  rw [coe_orbitZeroSetChartMap 𝒢 hch y₀ hv, coe_orbitZeroSetChartMap 𝒢 hch y₀ hw] at this
  exact hch.injOn_toOrbitSpace hv hw this

theorem continuousOn_orbitZeroSetChartMap [Fact OrbitMapOpenSeparated] (hV : 𝒢.IsAdmissible) {r : ℕ} {V : Set (ℝ × RealCoordinateSpace r)} {ψ : ℝ × RealCoordinateSpace r → X}
    (hch : 𝒢.IsLiftedChart V ψ) (y₀ : 𝒢.orbitZeroSet) : ContinuousOn (orbitZeroSetChartMap 𝒢 ψ y₀) V := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  have hπ := ((Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢 hV).2.1
  have : ContinuousOn (fun v : ℝ × RealCoordinateSpace r => 𝒢.toOrbitSpace (v.1, ψ v)) V :=
    hπ.comp_continuousOn (continuousOn_fst.prodMk hch.contDiffOn.continuousOn)
  exact this.congr fun v hv => coe_orbitZeroSetChartMap 𝒢 hch y₀ hv

theorem isOpen_image_orbitZeroSetChartMap {r : ℕ} {V : Set (ℝ × RealCoordinateSpace r)} {ψ : ℝ × RealCoordinateSpace r → X} (hch : 𝒢.IsLiftedChart V ψ)
    (y₀ : 𝒢.orbitZeroSet) {O : Set (ℝ × RealCoordinateSpace r)} (hO : O ⊆ V) (hOo : IsOpen O) : IsOpen (orbitZeroSetChartMap 𝒢 ψ y₀ '' O) := by
  obtain ⟨O', hO', hE⟩ := hch.exists_isOpen_image_eq_inter O hO hOo
  have : orbitZeroSetChartMap 𝒢 ψ y₀ '' O = Subtype.val ⁻¹' O' := by
    ext ⟨y, hy⟩
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨v, hv, hvy⟩
      have e : (orbitZeroSetChartMap 𝒢 ψ y₀ v : 𝒢.OrbitSpace) = y := congrArg Subtype.val hvy
      rw [coe_orbitZeroSetChartMap 𝒢 hch y₀ (hO hv)] at e
      have : y ∈ (fun v => 𝒢.toOrbitSpace (v.1, ψ v)) '' O := ⟨v, hv, e⟩
      rw [hE] at this; exact this.1
    · intro h
      have : y ∈ (fun v => 𝒢.toOrbitSpace (v.1, ψ v)) '' O := by rw [hE]; exact ⟨h, hy⟩
      obtain ⟨v, hv, hvy⟩ := this
      refine ⟨v, hv, Subtype.ext ?_⟩
      rw [coe_orbitZeroSetChartMap 𝒢 hch y₀ (hO hv)]; exact hvy
  rw [this]; exact isOpen_induced hO'

def chartPartialHomeomorph [Fact OrbitMapOpenSeparated] (hV : 𝒢.IsAdmissible) {r : ℕ} {V : Set (ℝ × RealCoordinateSpace r)} {ψ : ℝ × RealCoordinateSpace r → X}
    (hch : 𝒢.IsLiftedChart V ψ) (y₀ : 𝒢.orbitZeroSet) : OpenPartialHomeomorph 𝒢.orbitZeroSet (ℝ × RealCoordinateSpace r) :=
  (OpenPartialHomeomorph.ofContinuousOpenRestrict ((injOn_orbitZeroSetChartMap 𝒢 hch y₀).toPartialEquiv _ V)
    (continuousOn_orbitZeroSetChartMap 𝒢 hV hch y₀) (by
      intro U hU
      have := isOpen_image_orbitZeroSetChartMap 𝒢 hch y₀ (Subtype.coe_image_subset _ U)
        (hch.isOpen.isOpenMap_subtype_val U hU)
      rw [Set.image_image] at this
      exact this) hch.isOpen).symm

section
variable [Fact OrbitMapOpenSeparated] (hV : 𝒢.IsAdmissible) {r : ℕ} {V : Set (ℝ × RealCoordinateSpace r)} {ψ : ℝ × RealCoordinateSpace r → X}
  (hch : 𝒢.IsLiftedChart V ψ) (y₀ : 𝒢.orbitZeroSet)

theorem chartPartialHomeomorph_source : (chartPartialHomeomorph 𝒢 hV hch y₀).source = orbitZeroSetChartMap 𝒢 ψ y₀ '' V := rfl
theorem chartPartialHomeomorph_target : (chartPartialHomeomorph 𝒢 hV hch y₀).target = V := rfl
theorem coe_chartPartialHomeomorph_symm : ⇑(chartPartialHomeomorph 𝒢 hV hch y₀).symm = orbitZeroSetChartMap 𝒢 ψ y₀ := rfl
end

theorem det_fderiv_eq_det_fibreFderiv {r : ℕ} {τ : ℝ × RealCoordinateSpace r → ℝ × RealCoordinateSpace r} {W : Set (ℝ × RealCoordinateSpace r)} (hW : IsOpen W)
    (hτ : ContDiffOn ℝ ∞ τ W) (hfst : ∀ w ∈ W, (τ w).1 = w.1) {v : ℝ × RealCoordinateSpace r} (hv : v ∈ W) :
    (fderiv ℝ τ v).det = (fibreFderiv (fun w => (τ w).2) v).det := by
  have hd : DifferentiableAt ℝ τ v := (hτ.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hv)
  have h1 : fderiv ℝ (fun w => (τ w).1) v = ContinuousLinearMap.fst ℝ ℝ (RealCoordinateSpace r) := by
    have : (fun w => (τ w).1) =ᶠ[𝓝 v] Prod.fst :=
      Filter.eventually_of_mem (hW.mem_nhds hv) fun w hw => hfst w hw
    rw [this.fderiv_eq, fderiv_fst]
  have h2 : fderiv ℝ (fun w => (τ w).1) v = ContinuousLinearMap.fst ℝ ℝ (RealCoordinateSpace r) ∘L fderiv ℝ τ v :=
    (hasFDerivAt_fst.comp v hd.hasFDerivAt).fderiv
  have h3 : fderiv ℝ (fun w => (τ w).2) v = ContinuousLinearMap.snd ℝ ℝ (RealCoordinateSpace r) ∘L fderiv ℝ τ v :=
    (hasFDerivAt_snd.comp v hd.hasFDerivAt).fderiv
  rw [det_eq_det_snd_comp_inr_of_fst_eq (fderiv ℝ τ v), fibreFderiv_eq_fderiv_comp_inr (fun w => (τ w).2) v
    (hasFDerivAt_snd.comp v hd.hasFDerivAt).differentiableAt, h3]
  · rfl
  · intro p
    have := congrArg (fun f => f p) (h2.symm.trans h1)
    simpa using this

end TrivialBundleCharts
end MonopoleEquations
