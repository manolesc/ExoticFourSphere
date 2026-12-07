import MonopoleEquations.RoundFourSphere.LocalSliceExistence
open scoped Topology NNReal ContDiff
open Metric Filter Set
noncomputable section
namespace MonopoleEquations

open LocalSlice in
theorem basedGaugeSliceBoundedDilationChart_holds [Fact KerFiniteRangeClosedOfEstimate] [Fact IndexCalculus] : BasedGaugeSliceBoundedDilationChart := by
  intro X _ _ _ Y _ _ _ L _ _ _ L' _ _ _ Z _ _ _ E _ _ _ G _ _ _ 𝒢 t x₀ ev S n n' hP hF0 hT hA hinj hS
    hn hnd hnon
  set δ := 𝒢.gaugeFixing t x₀ with hδ
  set dd := 𝒢.infinitesimalAction t x₀ with hdd
  set DF := 𝒢.linearizedEquation t x₀ with hDF
  set L0 : Submodule ℝ L := ev.ker with hL0
  haveI : CompleteSpace L0 := ev.isClosed_ker.completeSpace_coe
  have hAF : IsFiniteIndex ((δ ∘L dd) ∘L L0.subtypeL) :=
    (((Fact.out : IndexCalculus) L0 L L0.subtypeL).2.2.2.2.1 L' (δ ∘L dd) (isFiniteIndex_ker_subtypeL ev) hA).1
  set A := (δ ∘L dd) ∘L L0.subtypeL with hAdef
  set R : Submodule ℝ L' := A.range with hR
  have hRc : IsClosed (R : Set L') := hAF.isClosed_range
  haveI : FiniteDimensional ℝ (L' ⧸ R) := hAF.finiteDimensional_cokernel
  haveI : CompleteSpace R := hRc.completeSpace_coe
  obtain ⟨W, hWS, hWfd, hRW⟩ := exists_finiteDimensional_isCompl_le_of_dense R S hRc hS
  have hTop : R.IsTopCompl W :=
    Submodule.IsCompl.isTopCompl_of_isClosed_of_finiteDimensional hRW hRc
  set p : L' →L[ℝ] R := R.projectionOntoL W hTop with hp
  have hp0 : ∀ y, p y = 0 ↔ y ∈ W := fun y => Submodule.projectionOntoL_apply_eq_zero_iff hTop
  have hsub : ∀ y, y - (p y : L') ∈ W := fun y => Submodule.sub_projection_mem hTop.isCompl y
  have hAmem : ∀ ξ : L0, δ (dd ξ) ∈ R := fun ξ => ⟨ξ, rfl⟩
  set H : Submodule ℝ X := DF.ker ⊓ W.comap (δ : X →ₗ[ℝ] L') with hH
  have hmemH : ∀ a, a ∈ H ↔ DF a = 0 ∧ δ a ∈ W := fun a => by
    simp [H, Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_comap]
  haveI hHfd : FiniteDimensional ℝ H := finiteDimensional_ker_inf_comap DF δ W hT.finiteDimensional_ker
  have hDFd : ∀ ξ, DF (dd ξ) = 0 := linearizedEquation_infinitesimalAction_eq_zero 𝒢 hP t x₀ hF0
  have hRW0 : ∀ y, y ∈ R → y ∈ W → y = 0 := fun y h1 h2 =>
    (Submodule.disjoint_def.1 hRW.disjoint) y h1 h2
  have hev : ∀ ξ : L0, ev ξ = 0 := fun ξ => by simpa [L0] using ξ.2
  have hinjH : ∀ ξ, ev ξ = 0 → dd ξ ∈ H → ξ = 0 := by
    intro ξ hξ hH
    exact hinj ξ hξ (hRW0 _ (hAmem ⟨ξ, by simpa [L0] using hξ⟩) ((hmemH _).1 hH).2)
  have hsurjH : ∀ z, ∃ a ∈ H, n' a = z := by
    intro z
    obtain ⟨a, ha1, ha2⟩ := hnon z
    obtain ⟨ξ, hξ⟩ : (p (δ a) : L') ∈ R := (p (δ a)).2
    refine ⟨a - dd ξ, (hmemH _).2 ⟨?_, ?_⟩, ?_⟩
    · rw [map_sub, ha1, hDFd, sub_self]
    · have : δ (a - dd ξ) = δ a - (p (δ a) : L') := by rw [map_sub, ← hξ]; rfl
      rw [this]; exact hsub _
    · rw [map_sub, ha2, hnd ξ (hev ξ), sub_zero]
  let nH : H →ₗ[ℝ] Z := (n' : X →ₗ[ℝ] Z).comp H.subtype
  have hnH : Function.Surjective nH := fun z => by
    obtain ⟨a, ha, hz⟩ := hsurjH z; exact ⟨⟨a, ha⟩, hz⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker nH
  rw [LinearMap.range_eq_top.2 hnH, finrank_top] at hrn
  set d := Module.finrank ℝ H - Module.finrank ℝ Z with hd
  have hdeq : d + Module.finrank ℝ Z = Module.finrank ℝ H := by omega
  set Ltot : X →L[ℝ] Y × R × Z := DF.prod ((p ∘L δ).prod n') with hLtot
  obtain ⟨hLk, hLc⟩ := finiteDimensional_ker_and_isClosed_range_prod_projection DF δ n' R W hTop hT
  have hLx : ∀ x, Ltot x = 0 ↔ DF x = 0 ∧ δ x ∈ W ∧ n' x = 0 := by
    intro x
    simp only [Ltot, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, Prod.mk_eq_zero,
      hp0]
  have hkerL : Module.finrank ℝ Ltot.ker ≤ d := by
    have hmap : Submodule.map H.subtype (LinearMap.ker nH) = Ltot.ker := by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      constructor
      · rintro ⟨⟨y, hy⟩, hy0, rfl⟩
        have h1 := (hmemH y).1 hy
        exact (hLx y).2 ⟨h1.1, h1.2, hy0⟩
      · intro hx
        obtain ⟨h1, h2, h3⟩ := (hLx x).1 hx
        exact ⟨⟨x, (hmemH x).2 ⟨h1, h2⟩⟩, h3, rfl⟩
    have := LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective H.subtype H.injective_subtype (LinearMap.ker nH))
    rw [hmap] at this; omega
  let Φ : X → Y × R × Z := fun x => (𝒢.fieldEquation t x, (p ∘L δ) x - (p ∘L δ) x₀, n x)
  have hΦ : HasStrictFDerivAt Φ Ltot x₀ := by
    have h1 : HasStrictFDerivAt (𝒢.fieldEquation t) DF x₀ :=
      ((contDiff_fieldEquation 𝒢 hP t).contDiffAt (x := x₀)).hasStrictFDerivAt (by simp)
    have h2 : HasStrictFDerivAt (fun x => (p ∘L δ) x - (p ∘L δ) x₀) (p ∘L δ) x₀ :=
      (p ∘L δ).hasStrictFDerivAt.sub_const _
    exact h1.prodMk (h2.prodMk hn)
  have hΦx : ∀ x, Φ x = Φ x₀ ↔ 𝒢.fieldEquation t x = 0 ∧ δ (x - x₀) ∈ W ∧ n x = n x₀ := by
    intro x
    simp only [Φ, Prod.mk.injEq, sub_self, hF0, ← map_sub, ContinuousLinearMap.comp_apply]
    rw [map_zero, map_zero, hp0]
  have hbij : Function.Bijective (p ∘L 𝒢.gaugeFixing t x₀ ∘L 𝒢.infinitesimalAction t x₀ ∘L L0.subtypeL) := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun ξ h => ?_
      have h1 : δ (dd ξ) ∈ W := (hp0 _).1 h
      exact Subtype.ext (hinj ξ (hev ξ) (hRW0 _ (hAmem ξ) h1))
    · intro r
      obtain ⟨ξ, hξ⟩ : (r : L') ∈ R := r.2
      refine ⟨ξ, ?_⟩
      have : (p ∘L 𝒢.gaugeFixing t x₀ ∘L 𝒢.infinitesimalAction t x₀ ∘L L0.subtypeL) ξ = p (r : L') := by
        rw [← hξ]; rfl
      rw [this]; exact Submodule.projectionOntoL_apply_left hTop r
  obtain ⟨ξf, hξ1, hξ2⟩ := exists_local_slice 𝒢 hP t x₀ L0 R p hbij
  refine ⟨W, H, d, hWS, hHfd, fun a ha => (hmemH a).1 ha, hinjH, hdeq, fun N₀ hN₀ => ?_⟩
  obtain ⟨U, hU, D, c, K, hUN, hDb, hlip, himg⟩ :=
    boundedDilationParametrizationOfLevelSet d X (Y × R × Z) Φ Ltot x₀ hΦ hLc hLk hkerL N₀ hN₀
  have hcD : ∀ ζ ∈ D, c ζ ∈ U ∧ Φ (c ζ) = Φ x₀ := fun ζ hζ => by
    have : c ζ ∈ c '' D := mem_image_of_mem c hζ
    rw [himg] at this; exact this
  refine ⟨D, c, K, hDb, hlip, fun ζ hζ => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hcD ζ hζ
    obtain ⟨h3, h4, -⟩ := (hΦx _).1 h2
    exact ⟨hUN h1, h3, h4⟩
  · filter_upwards [hξ1, hξ2 hU] with x hx1 hx2
    refine ⟨ξf x, hev (ξf x), (hp0 _).1 hx1, fun hF hnx => ?_⟩
    rw [himg]; exact ⟨hx2, (hΦx _).2 ⟨hF, (hp0 _).1 hx1, hnx⟩⟩

instance instFactBasedGaugeSliceBoundedDilationChart [Fact KerFiniteRangeClosedOfEstimate] [Fact IndexCalculus] :
    Fact BasedGaugeSliceBoundedDilationChart := ⟨basedGaugeSliceBoundedDilationChart_holds⟩

end MonopoleEquations
