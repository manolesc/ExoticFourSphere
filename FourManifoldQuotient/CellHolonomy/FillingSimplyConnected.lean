import FourManifoldQuotient.CellHolonomy.FillingTubeCharts

open Set unitInterval Metric CategoryTheory

namespace FourManifoldQuotient

namespace FillingTubeCharts

variable {Y : Type} [TopologicalSpace Y]

def ChartSource (C : Set Y) : Bool → Type
  | true => C
  | false => CircleProdCircle × ↥(ball (0 : ℂ) 1)

noncomputable instance instTopologicalSpaceChartSource (C : Set Y) : ∀ i, TopologicalSpace (ChartSource C i)
  | true => inferInstanceAs (TopologicalSpace C)
  | false => inferInstanceAs (TopologicalSpace (CircleProdCircle × ↥(ball (0 : ℂ) 1)))

def chartMap (C : Set Y) (f : C(CircleProdCircle × ↥(ball (0 : ℂ) 1), Y)) : ∀ i, C(ChartSource C i, Y)
  | true => ⟨Subtype.val, continuous_subtype_val⟩
  | false => f

end FillingTubeCharts

open FillingTubeCharts in
theorem fillingSimplyConnected : FillingSimplyConnected := by
  intro Y _ _ _ b hb hm
  obtain ⟨hpc, t0, x, μ, hμ, hgen⟩ := hm
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hh : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hx : (x : Y) = b (t0, 1 / 2) := by simpa using hμ 0
  have hjoin : ∀ y : Y, Joined (x : Y) y := by
    intro y
    by_cases hy : y ∈ (zeroSectionTorus b)ᶜ
    · exact ⟨(PathConnectedSpace.somePath x ⟨y, hy⟩).map continuous_subtype_val⟩
    · obtain ⟨t, rfl⟩ := not_not.mp hy
      have hpath : Joined (b (t, 0)) (b (t, 1 / 2)) :=
        ⟨{ toFun := fun u => tubeMap hb (t, SegmentPath.segmentMap (convex_ball (0 : ℂ) 1) ⟨0, hz⟩ ⟨1 / 2, hh⟩ u)
           continuous_toFun := (tubeMap hb).continuous.comp (continuous_const.prodMk
             (SegmentPath.continuous_segmentMap _ continuous_const continuous_const continuous_id))
           source' := by simp [tubeMap_apply]
           target' := by simp [tubeMap_apply] }⟩
      have hC : b (t, 1 / 2) ∈ (zeroSectionTorus b)ᶜ := mem_compl_zeroSectionTorus_of_ne_zero hb hh (by norm_num)
      exact Joined.trans (⟨(PathConnectedSpace.somePath x ⟨_, hC⟩).map continuous_subtype_val⟩ :
        Joined (x : Y) (b (t, 1 / 2))) hpath.symm
  have : PathConnectedSpace Y := ⟨⟨(x : Y)⟩, fun y z => (hjoin y).symm.trans (hjoin z)⟩
  have disc : ∀ (G : Type) [Group G] (H : Holonomy Y G), H.toFun (μ.map continuous_subtype_val) = 1 := by
    intro G _ H
    have hα : ∀ s : I,
        (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) ∈ ball (0 : ℂ) 1 := by
      intro s; rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp]; simp; norm_num
    let α : C(I, ↥(ball (0 : ℂ) 1)) := ⟨fun s => ⟨_, hα s⟩, Continuous.subtype_mk (by fun_prop) _⟩
    let β : C(I, ↥(ball (0 : ℂ) 1)) := ContinuousMap.const _ ⟨1 / 2, hh⟩
    let f : C(↥(ball (0 : ℂ) 1), Y) :=
      (tubeMap hb).comp ⟨fun z => (t0, z), continuous_const.prodMk continuous_id⟩
    rw [H.toFun_eq_of_factor_convex (convex_ball (0 : ℂ) 1) f α β ?_ ?_ (μ.map continuous_subtype_val)
      (Path.refl (x : Y)) ?_ ?_, H.toFun_refl]
    · exact Subtype.ext (by simp [α, β])
    · exact Subtype.ext (by simp [α, β])
    · intro s; simp [f, α, tubeMap_apply, hμ s]
    · intro s; simp [f, β, tubeMap_apply, hx]
  have loopsC : ∀ (G : Type) [Group G] (H : Holonomy Y G) (γ : Path (x : Y) (x : Y)),
      (∀ s, γ s ∈ (zeroSectionTorus b)ᶜ) → H.toFun γ = 1 := by
    intro G _ H γ hγ
    let j : C(↥(zeroSectionTorus b)ᶜ, Y) := ⟨Subtype.val, continuous_subtype_val⟩
    let γ' : Path x x :=
      { toFun := fun s => ⟨γ s, hγ s⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    have k := hgen G (H.comap j) γ'
    have hmu : (H.comap j).toFun μ = 1 := disc G H
    rw [hmu, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at k
    calc H.toFun γ = (H.comap j).toFun γ' := H.toFun_eq_of_coe_eq γ (γ'.map j.continuous) rfl
      _ = 1 := k
  have main : ∀ (G : Type) [Group G] (H : Holonomy Y G) (ℓ : Path (x : Y) (x : Y)), H.toFun ℓ = 1 := by
    intro G _ H ℓ
    classical
    let τ : ∀ y : Y, y ∈ (zeroSectionTorus b)ᶜ → Path (x : Y) y := fun y h =>
      (PathConnectedSpace.somePath x ⟨y, h⟩).map continuous_subtype_val
    have hτ : ∀ y h s, τ y h s ∈ (zeroSectionTorus b)ᶜ := fun y h s =>
      (PathConnectedSpace.somePath x ⟨y, h⟩ s).2
    let g : Y → G := fun y => if h : y ∈ (zeroSectionTorus b)ᶜ then H.toFun (τ y h) else 1
    let H' := H.gaugeTransform g
    have inC : ∀ {p q : Y} (ω : Path p q), (∀ s, ω s ∈ (zeroSectionTorus b)ᶜ) → H'.toFun ω = 1 := by
      intro p q ω hω
      have hp : p ∈ (zeroSectionTorus b)ᶜ := by simpa using hω 0
      have hq : q ∈ (zeroSectionTorus b)ᶜ := by simpa using hω 1
      have k := loopsC G H (((τ p hp).trans ω).trans (τ q hq).symm)
        (UniversalHolonomy.trans_mem_of_forall_mem (UniversalHolonomy.trans_mem_of_forall_mem (hτ p hp) hω)
          (UniversalHolonomy.symm_mem_of_forall_mem (hτ q hq)))
      rw [H.map_trans, H.map_trans, H.toFun_symm] at k
      show g p * H.toFun ω * (g q)⁻¹ = 1
      simp only [g, dif_pos hp, dif_pos hq]
      exact k
    have hW : H'.ValuedIn (⊥ : Subgroup G) (zeroSectionTorus b)ᶜ univ := by
      refine subgroupHolonomyOfLocalHomeomorphCover_holds Y G H' ⊥ (zeroSectionTorus b)ᶜ Bool (ChartSource (zeroSectionTorus b)ᶜ) (chartMap (zeroSectionTorus b)ᶜ (tubeMap hb))
        (dense_compl_zeroSectionTorus hb) ?_ ?_ ?_
      · intro i; cases i
        · exact (isOpenEmbedding_tubeMap hb).isLocalHomeomorph
        · exact (isClosed_zeroSectionTorus hb).isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      · intro y
        by_cases hy : y ∈ (zeroSectionTorus b)ᶜ
        · exact ⟨true, ⟨y, hy⟩, rfl⟩
        · obtain ⟨t, rfl⟩ := not_not.mp hy
          exact ⟨false, (t, ⟨0, hz⟩), rfl⟩
      · intro i; cases i
        · refine codimTwoHolonomyExtension_holds CircleProdCircle G (H'.comap (tubeMap hb)) ((⊥ : Subgroup G) : Set G) _ ?_ ?_
          · intro p hp h0
            apply hp
            exact ⟨p.1, show b (p.1, 0) = tubeMap hb p by rw [tubeMap_apply, h0]⟩
          · intro p q ω _ _ hω
            exact Subgroup.mem_bot.mpr (inC _ fun s => mem_compl_zeroSectionTorus_of_ne_zero hb (ω s).2.2 (hω s))
        · intro p q ω _ _ _
          exact Subgroup.mem_bot.mpr (inC _ fun s => (ω s).2)
    have k' : g x * H.toFun ℓ * (g x)⁻¹ = 1 := Subgroup.mem_bot.mp (hW ℓ x.2 x.2 (fun _ => trivial))
    calc H.toFun ℓ = (g x)⁻¹ * (g x * H.toFun ℓ * (g x)⁻¹) * g x := by group
      _ = 1 := by rw [k']; group
  refine ⟨simply_connected_iff_paths_homotopic'.mpr ⟨inferInstance, fun {a c} p1 p2 => ?_⟩, ?_⟩
  · apply homotopic_of_universalHolonomy_eq a p1 p2
    obtain ⟨α⟩ := hjoin a
    set H := UniversalHolonomy.universalHolonomy a with hH
    have k := main _ H (((α.trans p1).trans p2.symm).trans α.symm)
    rw [H.map_trans, H.map_trans, H.map_trans, H.toFun_symm, H.toFun_symm] at k
    calc H.toFun p1 = (H.toFun α)⁻¹ * (H.toFun α * H.toFun p1 * (H.toFun p2)⁻¹ * (H.toFun α)⁻¹) * H.toFun α * H.toFun p2 := by
          group
      _ = H.toFun p2 := by rw [k]; group
  · intro x'
    obtain ⟨β⟩ := PathConnectedSpace.joined x x'
    set H := UniversalHolonomy.universalHolonomy x' with hH
    refine ⟨⟨(H.toFun β)⁻¹ * H.toFun μ * (H.toFun β)⁻¹⁻¹, fun g => ?_⟩⟩
    obtain ⟨γ, rfl⟩ := UniversalHolonomy.exists_universalHolonomy_eq x' g
    have k := hgen _ H ((β.trans γ).trans β.symm)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp k
    rw [H.map_trans, H.map_trans, H.toFun_symm] at hn
    refine ⟨n, ?_⟩
    show ((H.toFun β)⁻¹ * H.toFun μ * (H.toFun β)⁻¹⁻¹) ^ n = H.toFun γ
    rw [conj_zpow, hn]; group

instance instFactFillingSimplyConnected : Fact FillingSimplyConnected := ⟨fillingSimplyConnected⟩

end FourManifoldQuotient
