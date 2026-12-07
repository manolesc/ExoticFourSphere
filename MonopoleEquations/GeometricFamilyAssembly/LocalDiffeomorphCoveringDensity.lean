import MonopoleEquations.GeometricFamilyAssembly.BubbleGluingConditions
import MonopoleEquations.GeometricFamilyAssembly.CoveringMeasurableSections
open scoped ContDiff Topology Manifold ENNReal
open Set MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace FrameCarryingCovering

theorem measurableSet_inter_preimage_of_continuousOn {O : Set RealFourSpace} (hO : IsOpen O) {g : RealFourSpace → RealFourSpace} (hg : ContinuousOn g O)
    {T : Set RealFourSpace} (hT : MeasurableSet T) : MeasurableSet (O ∩ g ⁻¹' T) := by
  have hc : Continuous (O.domRestrict g) := hg.domRestrict
  have h1 : MeasurableSet ((O.domRestrict g) ⁻¹' T) := hc.measurable hT
  have h2 := hO.measurableSet.subtype_image h1
  convert h2 using 1
  ext x
  constructor
  · rintro ⟨hx, hgx⟩
    exact ⟨⟨x, hx⟩, hgx, rfl⟩
  · rintro ⟨⟨y, hy⟩, hgy, rfl⟩
    exact ⟨hy, hgy⟩

variable {X : Type} [TopologicalSpace X]

theorem measurableSet_inter_preimage_image (Φ Φ' : OpenPartialHomeomorph RealFourSpace X) {ψ : RealFourSpace → X} (hψ : EqOn ψ Φ Φ.source)
    (hψ' : EqOn ψ Φ' Φ'.source) {T : Set RealFourSpace} (hT : MeasurableSet T) (hTs : T ⊆ Φ'.source) :
    MeasurableSet (Φ.source ∩ ψ ⁻¹' (ψ '' T)) := by
  have hO : IsOpen (Φ.source ∩ Φ ⁻¹' Φ'.target) := Φ.isOpen_inter_preimage Φ'.open_target
  have hg : ContinuousOn (Φ'.symm ∘ Φ) (Φ.source ∩ Φ ⁻¹' Φ'.target) :=
    Φ'.continuousOn_symm.comp (Φ.continuousOn.mono inter_subset_left) (fun x hx => hx.2)
  have := measurableSet_inter_preimage_of_continuousOn hO hg hT
  convert this using 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_image, Function.comp_apply]
  constructor
  · rintro ⟨hx, t, ht, hte⟩
    rw [hψ hx, hψ' (hTs ht)] at hte
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · rw [← hte]; exact Φ'.map_source (hTs ht)
    · rw [← hte, Φ'.left_inv (hTs ht)]; exact ht
  · rintro ⟨⟨hx, hxt⟩, ht⟩
    refine ⟨hx, _, ht, ?_⟩
    rw [hψ' (hTs ht), hψ hx, Φ'.right_inv hxt]

theorem hasMeasurableSections_of_subset_iUnion_source (Φ : ℕ → OpenPartialHomeomorph RealFourSpace X) {ψ : RealFourSpace → X} (hψ : ∀ k, EqOn ψ (Φ k) (Φ k).source)
    {B : Set RealFourSpace} (hB : B ⊆ ⋃ k, (Φ k).source) : HasMeasurableSections ψ B := by
  intro R hRB hR
  set Bk : ℕ → Set RealFourSpace := fun k => (Φ k).source ∩ R with hBk
  set D := ⋃ k, Bk k \ ψ ⁻¹' (ψ '' ⋃ j ∈ Finset.range k, Bk j) with hDdef
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · exact iUnion_subset fun k => sdiff_subset.trans inter_subset_right
  · refine MeasurableSet.iUnion fun k => ?_
    have hBkm : MeasurableSet (Bk k) := (Φ k).open_source.measurableSet.inter hR
    have : Bk k \ ψ ⁻¹' (ψ '' ⋃ j ∈ Finset.range k, Bk j) =
        Bk k \ ⋃ j ∈ Finset.range k, ((Φ k).source ∩ ψ ⁻¹' (ψ '' Bk j)) := by
      ext x
      simp only [mem_sdiff, mem_preimage, image_iUnion₂, mem_iUnion, mem_inter_iff, exists_prop]
      constructor
      · rintro ⟨hx, hn⟩
        exact ⟨hx, fun ⟨j, hj, _, h⟩ => hn ⟨j, hj, h⟩⟩
      · rintro ⟨hx, hn⟩
        exact ⟨hx, fun ⟨j, hj, h⟩ => hn ⟨j, hj, hx.1, h⟩⟩
    rw [this]
    exact hBkm.diff (Finset.measurableSet_biUnion _ fun j _ => measurableSet_inter_preimage_image (Φ k) (Φ j) (hψ k) (hψ j)
      ((Φ j).open_source.measurableSet.inter hR) inter_subset_left)
  · intro x hx y hy hxy
    simp only [hDdef, mem_iUnion] at hx hy
    obtain ⟨k, hxk, hxn⟩ := hx
    obtain ⟨l, hyl, hyn⟩ := hy
    rcases lt_trichotomy k l with h | rfl | h
    · exact absurd ⟨x, mem_iUnion₂.2 ⟨k, Finset.mem_range.2 h, hxk⟩, hxy⟩ hyn
    · exact (Φ k).injOn hxk.1 hyl.1 (by rw [← hψ k hxk.1, ← hψ k hyl.1]; exact hxy)
    · exact absurd ⟨y, mem_iUnion₂.2 ⟨l, Finset.mem_range.2 h, hyl⟩, hxy.symm⟩ hxn
  · rintro _ ⟨z, hz, rfl⟩
    have hex : ∃ k, ψ z ∈ ψ '' Bk k := by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hB (hRB hz))
      exact ⟨k, z, ⟨hk, hz⟩, rfl⟩
    classical
    obtain ⟨w, hw, hwz⟩ := Nat.find_spec hex
    refine ⟨w, mem_iUnion.2 ⟨Nat.find hex, hw, ?_⟩, hwz⟩
    rintro ⟨u, hu, huw⟩
    obtain ⟨j, hj, hu'⟩ := mem_iUnion₂.1 hu
    exact Nat.find_min hex (Finset.mem_range.1 hj) ⟨u, hu', huw.trans hwz⟩

variable [ChartedSpace RealFourSpace X]

def toOpenPartialHomeomorph (Φ : PartialDiffeomorph (𝓡 4) (𝓡 4) RealFourSpace X ∞) : OpenPartialHomeomorph RealFourSpace X where
  toPartialEquiv := Φ.toPartialEquiv
  open_source := Φ.open_source
  open_target := Φ.open_target
  continuousOn_toFun := Φ.contMDiffOn_toFun.continuousOn
  continuousOn_invFun := Φ.contMDiffOn_invFun.continuousOn

theorem exists_partialHomeomorph_cover_of_isLocalDiffeomorphAt {ψ : RealFourSpace → X} {B : Set RealFourSpace} (hBne : B.Nonempty)
    (h : ∀ x ∈ B, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ ψ x) :
    ∃ Φ : ℕ → OpenPartialHomeomorph RealFourSpace X, (∀ k, EqOn ψ (Φ k) (Φ k).source) ∧ B ⊆ ⋃ k, (Φ k).source := by
  have h' : ∀ x : B, ∃ Φ : PartialDiffeomorph (𝓡 4) (𝓡 4) RealFourSpace X ∞, x.1 ∈ Φ.source ∧ EqOn ψ Φ Φ.source :=
    fun x => h x.1 x.2
  choose Φ hxΦ hΦ using h'
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : B => (Φ x).source)
    (fun x => (Φ x).open_source)
  have hmem : ∀ x : B, x.1 ∈ ⋃ i ∈ T, (Φ i).source := fun x => by
    rw [hTU]; exact mem_iUnion.2 ⟨x, hxΦ x⟩
  obtain ⟨x0, hx0⟩ := hBne
  have hTne : T.Nonempty := by
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.1 (hmem ⟨x0, hx0⟩)
    exact ⟨i, hi⟩
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTne
  refine ⟨fun k => toOpenPartialHomeomorph (Φ (f k)), fun k => hΦ (f k), ?_⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hmem ⟨x, hx⟩)
  rw [hf] at hi
  obtain ⟨k, rfl⟩ := hi
  exact mem_iUnion.2 ⟨k, hxi⟩

theorem abs_det_le_mul_norm_pow (A : RealFourSpace →L[ℝ] RealFourSpace) : |A.det| ≤ 24 * ‖A‖ ^ 4 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have key := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := LinearMap.toMatrix b b (A : RealFourSpace →ₗ[ℝ] RealFourSpace)) (x := ‖A‖) ?_
  · rw [LinearMap.det_toMatrix] at key
    simpa [Nat.factorial] using key
  · intro i j
    rw [LinearMap.toMatrix_apply]
    simp only [AbsoluteValue.abs_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      ContinuousLinearMap.coe_coe]
    calc |A (EuclideanSpace.single j 1) i| = ‖A (EuclideanSpace.single j 1) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A (EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖A‖ * ‖(EuclideanSpace.single j 1 : RealFourSpace)‖ := A.le_opNorm _
      _ = ‖A‖ := by simp

theorem inv_le_volumeDensity_of_norm_le {e : Frame} {x : RealFourSpace} {C : ℝ} (hinv : (e x).IsInvertible) (hC : ‖e x‖ ≤ C) :
    (24 * |C| ^ 4 + 1)⁻¹ ≤ e.volumeDensity x := by
  have hd : (e x).det ≠ 0 := by
    obtain ⟨M, hM⟩ := hinv
    rw [← hM]
    exact (LinearEquiv.isUnit_det' M.toLinearEquiv).ne_zero
  have h1 : 0 < |(e x).det| := abs_pos.2 hd
  have h2 : |(e x).det| ≤ 24 * |C| ^ 4 + 1 := by
    have h3 := abs_det_le_mul_norm_pow (e x)
    have h4 : ‖e x‖ ^ 4 ≤ |C| ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (hC.trans (le_abs_self C)) 4
    linarith
  exact inv_anti₀ h1 h2

end FrameCarryingCovering
end MonopoleEquations
