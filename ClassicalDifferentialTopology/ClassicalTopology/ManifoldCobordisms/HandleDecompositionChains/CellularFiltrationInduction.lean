import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeCellularFiltrationHomology
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.SublevelRelativeHomology
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientLikeFieldExistence

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace CellularFiltration

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] {R : C}
  {X : TopCat.{w}} {G : ℕ → Set X} {hmono : ∀ n, G n ⊆ G (n + 1)}

theorem mono_levelRelHomologyInclusion_of_isZero_layerHomology (n k : ℕ) (h : IsZero (layerHomology C R G hmono n (k + 1))) : Mono (levelRelHomologyInclusion C R G hmono n k) :=
  (exact_layerConnectingHom_levelRelHomologyInclusion (hmono := hmono) n k).mono_g (h.eq_of_src _ _)

theorem epi_levelRelHomologyInclusion_of_isZero_layerHomology (n k : ℕ) (h : IsZero (layerHomology C R G hmono n k)) : Epi (levelRelHomologyInclusion C R G hmono n k) :=
  (exact_levelRelHomologyInclusion_levelToLayerHomology (hmono := hmono) n k).epi_f (h.eq_of_tgt _ _)

theorem isIso_levelRelHomologyInclusion_of_isZero_layerHomology (n k : ℕ) (h₀ : IsZero (layerHomology C R G hmono n k)) (h₁ : IsZero (layerHomology C R G hmono n (k + 1))) :
    IsIso (levelRelHomologyInclusion C R G hmono n k) :=
  have := mono_levelRelHomologyInclusion_of_isZero_layerHomology n k h₁
  have := epi_levelRelHomologyInclusion_of_isZero_layerHomology n k h₀
  isIso_of_mono_of_epi _

end CellularFiltration

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {A B X : TopCat.{w}} {i : A ⟶ B} {j : B ⟶ X} {ij : A ⟶ X} (hij : i ≫ j = ij)

theorem isIso_tripleHomologyProjection_of_isZero (hj : Function.Injective j) (m : ℕ)
    (h₁ : IsZero (relativeSingularHomology C R i (m + 1))) (h₀ : IsZero (relativeSingularHomology C R i m)) :
    IsIso (tripleHomologyProjection C R i j ij hij (m + 1)) := by
  have hm : Mono (tripleHomologyProjection C R i j ij hij (m + 1)) :=
    (exact_tripleHomologyInclusion_tripleHomologyProjection C R hij hj (m + 1)).mono_g (h₁.eq_of_src _ _)
  have he : Epi (tripleHomologyProjection C R i j ij hij (m + 1)) :=
    (exact_tripleHomologyProjection_tripleConnectingHom C R hij hj (m + 1) m rfl).epi_f (h₀.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)
  {A B X : TopCat.{0}} {i : A ⟶ B} {j : B ⟶ X} {ij : A ⟶ X} (hij : i ≫ j = ij)

theorem isIso_tripleHomologyProjection_zero_of_isZero (hj : Function.Injective j) (h₀ : IsZero (relativeSingularHomology C R i 0)) :
    IsIso (tripleHomologyProjection C R i j ij hij 0) := by
  have hm : Mono (tripleHomologyProjection C R i j ij hij 0) := (exact_tripleHomologyInclusion_tripleHomologyProjection C R hij hj 0).mono_g (h₀.eq_of_src _ _)
  have he : Epi (tripleHomologyProjection C R i j ij hij 0) := by
    have h := toRelativeSingularHomology_comp_tripleHomologyProjection C R hij 0
    have := epi_toRelativeSingularHomology_zero C R j
    exact epi_of_epi_fac h
  exact isIso_of_mono_of_epi _

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)
  {Y : Type} [TopologicalSpace Y] {A B : Set Y} (hAB : A ⊆ B)

def relativeSingularHomologyIsoPreimage (k : ℕ) :
    relativeSingularHomology C R (subspaceInclusionOfSubset (X := TopCat.of Y) hAB) k ≅
      relativeSingularHomology C R (subspaceInclusion (TopCat.of ↥B) (Subtype.val ⁻¹' A)) k := by
  let φ : ↥A ≃ₜ ↥(Subtype.val ⁻¹' A : Set ↥B) :=
    { toFun := fun a => ⟨⟨a.1, hAB a.2⟩, a.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_inclusion hAB).subtype_mk _
      continuous_invFun := continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _ }
  refine relativeSingularHomologyIsoOfIsIsoPair C R (subspaceInclusionOfSubset (X := TopCat.of Y) hAB)
    (subspaceInclusion (TopCat.of ↥B) (Subtype.val ⁻¹' A)) (TopCat.isoOfHomeo φ).hom (𝟙 _) ?_
    (Set.inclusion_injective hAB) (subspaceInclusion_injective _ _) k
  rfl

end

section

open Set ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
open scoped Manifold ContDiff

variable (Cat : Type u) [Category.{v} Cat] [Abelian Cat] [HasCoproducts.{0} Cat] (R : Cat)
  {n : ℕ} {C : ManifoldTriad.{0} n} (T : C.NondegenerateHeightFunction)

theorem _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.NondegenerateHeightFunction.nonempty_relativeSingularHomology_iso_disk_of_unique {p : C.total} (hp : p ∈ T.criticalSet) {a a' : ℝ} (ha : 0 < a) (hap : a < T.toFun p)
    (hpa' : T.toFun p < a') (ha' : a' < 1) (honly : ∀ x ∈ T.criticalSet, T.toFun x ∈ Icc a a' → x = p) (k : ℕ) :
    Nonempty (relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic a')) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic a))) k ≅
      relativeSingularHomologyDisk Cat R (T.index p hp) k) := by
  obtain ⟨ε₀, hε₀, H⟩ := T.relativeSingularHomology_crossing_criticalPoint Cat R hp
  set ε := min ε₀ (min (T.toFun p - a) (a' - T.toFun p) / 2) with hε
  have hεpos : 0 < ε := lt_min hε₀ (by have := lt_min (sub_pos.2 hap) (sub_pos.2 hpa'); positivity)
  have hεle : ε ≤ ε₀ := min_le_left _ _
  have hε2 : ε ≤ min (T.toFun p - a) (a' - T.toFun p) / 2 := min_le_right _ _
  have hlo : a ≤ T.toFun p - ε := by have := min_le_left (T.toFun p - a) (a' - T.toFun p); linarith
  have hhi : T.toFun p + ε ≤ a' := by have := min_le_right (T.toFun p - a) (a' - T.toFun p); linarith
  have honlyε : ∀ x ∈ T.criticalSet, T.toFun x ∈ Icc (T.toFun p - ε) (T.toFun p + ε) → x = p :=
    fun x hx hfx => honly x hx ⟨le_trans hlo hfx.1, le_trans hfx.2 hhi⟩
  obtain ⟨isoBand⟩ := H ε hεpos hεle honlyε k
  have hregLo : ∀ x ∈ T.criticalSet, T.toFun x ∉ Icc a (T.toFun p - ε) := by
    intro x hx hfx
    have := honly x hx ⟨hfx.1, le_trans hfx.2 (by linarith)⟩
    subst this; linarith [hfx.2]
  have hregHi : ∀ x ∈ T.criticalSet, T.toFun x ∉ Icc (T.toFun p + ε) a' := by
    intro x hx hfx
    have := honly x hx ⟨le_trans (by linarith) hfx.1, hfx.2⟩
    subst this; linarith [hfx.1]
  have hcε0 : 0 < T.toFun p - ε := lt_of_lt_of_le ha hlo
  have hcε1 : T.toFun p + ε < 1 := lt_of_le_of_lt hhi ha'
  obtain ⟨isoUp⟩ := T.nonempty_relativeSingularHomology_iso_of_no_critical_value Cat R (a₀ := a) (hlo.trans (by linarith)) (by linarith) hhi ha' hregHi k
  have hAB : T.toFun ⁻¹' Iic a ⊆ T.toFun ⁻¹' Iic (T.toFun p - ε) := fun x hx => show T.toFun x ≤ T.toFun p - ε from le_trans (mem_Iic.1 hx) hlo
  have hBX : T.toFun ⁻¹' Iic (T.toFun p - ε) ⊆ T.toFun ⁻¹' Iic (T.toFun p + ε) := fun x hx => le_trans (mem_Iic.1 hx) (show T.toFun p - ε ≤ T.toFun p + ε by linarith)
  let i := subspaceInclusionOfSubset (X := TopCat.of C.total) hAB
  let j := subspaceInclusionOfSubset (X := TopCat.of C.total) hBX
  let ij := subspaceInclusionOfSubset (X := TopCat.of C.total) (hAB.trans hBX)
  have hij : i ≫ j = ij := rfl
  have hj : Function.Injective j := Set.inclusion_injective hBX
  have hzero : ∀ m, IsZero (relativeSingularHomology Cat R i m) := fun m =>
    (T.isZero_relativeSingularHomology_of_no_critical_value Cat R ha hlo (by linarith) hregLo m).of_iso (relativeSingularHomologyIsoPreimage Cat R hAB m)
  have hproj : IsIso (tripleHomologyProjection Cat R i j ij hij k) := by
    rcases k with _ | m
    · exact isIso_tripleHomologyProjection_zero_of_isZero Cat R hij hj (hzero 0)
    · exact isIso_tripleHomologyProjection_of_isZero Cat R hij hj m (hzero (m + 1)) (hzero m)
  let isoTriple : relativeSingularHomology Cat R ij k ≅ relativeSingularHomology Cat R j k := asIso (tripleHomologyProjection Cat R i j ij hij k)
  exact ⟨isoUp.symm ≪≫ (relativeSingularHomologyIsoPreimage Cat R (hAB.trans hBX) k).symm ≪≫ isoTriple ≪≫
    relativeSingularHomologyIsoPreimage Cat R hBX k ≪≫ isoBand⟩

theorem _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.NondegenerateHeightFunction.isZero_relativeSingularHomology_of_le_index {b' : ℝ} (hb' : 0 < b') (μ : ℕ) :
    ∀ (N : ℕ) {a : ℝ}, b' ≤ a → a < 1 → (∀ x ∈ T.criticalSet, T.toFun x ≠ b' ∧ T.toFun x ≠ a) →
      (T.finite_criticalSet.toFinset.filter (fun x => b' < T.toFun x ∧ T.toFun x < a)).card ≤ N →
      (∀ x (hx : x ∈ T.criticalSet), b' < T.toFun x → T.toFun x < a → μ ≤ T.index x hx) →
      ∀ k, k < μ → IsZero (relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic a)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic b'))) k) := by
  classical
  intro N
  induction N with
  | zero =>
    intro a hba ha1 hne hcard _ k _
    have hreg : ∀ x ∈ T.criticalSet, T.toFun x ∉ Icc b' a := by
      intro x hx hfx
      have h0 := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
      have : x ∈ T.finite_criticalSet.toFinset.filter (fun x => b' < T.toFun x ∧ T.toFun x < a) := by
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨hx, lt_of_le_of_ne hfx.1 (hne x hx).1.symm, lt_of_le_of_ne hfx.2 (hne x hx).2⟩
      rw [h0] at this; exact absurd this (Finset.notMem_empty _)
    exact T.isZero_relativeSingularHomology_of_no_critical_value Cat R hb' hba ha1 hreg k
  | succ N ih =>
    intro a hba ha1 hne hcard hidx k hk
    set F := T.finite_criticalSet.toFinset.filter (fun x => b' < T.toFun x ∧ T.toFun x < a) with hF
    by_cases hFe : F = ∅
    · exact ih hba ha1 hne (by rw [← hF, hFe]; simp) hidx k hk
    obtain ⟨p, hpF, hpmax⟩ := F.exists_max_image T.toFun (Finset.nonempty_iff_ne_empty.2 hFe)
    have hpF' := hpF
    simp only [hF, Finset.mem_filter, Set.Finite.mem_toFinset] at hpF'
    obtain ⟨hp, hbp, hpa⟩ := hpF'
    set F' := F.erase p with hF'
    have hlt : ∀ x ∈ F', T.toFun x < T.toFun p := by
      intro x hx
      have hxF := Finset.mem_of_mem_erase hx
      have hxne : x ≠ p := Finset.ne_of_mem_erase hx
      have hxF' := hxF
      simp only [hF, Finset.mem_filter, Set.Finite.mem_toFinset] at hxF'
      exact lt_of_le_of_ne (hpmax x hxF) (fun h => hxne (T.injOn_criticalPoints hxF'.1 hp h))
    obtain ⟨m, hbm, hmp, hm⟩ : ∃ m : ℝ, b' ≤ m ∧ m < T.toFun p ∧ ∀ x ∈ F', T.toFun x ≤ m := by
      by_cases hF'e : F' = ∅
      · exact ⟨b', le_rfl, hbp, by simp [hF'e]⟩
      · obtain ⟨q, hq, hqmax⟩ := F'.exists_max_image T.toFun (Finset.nonempty_iff_ne_empty.2 hF'e)
        have hqF := Finset.mem_of_mem_erase hq
        simp only [hF, Finset.mem_filter, Set.Finite.mem_toFinset] at hqF
        exact ⟨T.toFun q, hqF.2.1.le, hlt q hq, hqmax⟩
    set a₁ := (m + T.toFun p) / 2 with ha₁
    have hma₁ : m < a₁ := by rw [ha₁]; linarith
    have ha₁p : a₁ < T.toFun p := by rw [ha₁]; linarith
    have hba₁ : b' ≤ a₁ := hbm.trans hma₁.le
    have ha₁1 : a₁ < 1 := ha₁p.trans (hpa.trans ha1)
    have hval : ∀ x ∈ T.criticalSet, b' < T.toFun x → T.toFun x < a → x ≠ p → T.toFun x ≤ m := by
      intro x hx h1 h2 hxp
      refine hm x (Finset.mem_erase.2 ⟨hxp, ?_⟩)
      simp only [hF, Finset.mem_filter, Set.Finite.mem_toFinset]; exact ⟨hx, h1, h2⟩
    have hne₁ : ∀ x ∈ T.criticalSet, T.toFun x ≠ b' ∧ T.toFun x ≠ a₁ := by
      intro x hx
      refine ⟨(hne x hx).1, fun h => ?_⟩
      by_cases hxp : x = p
      · subst hxp; linarith
      · rcases lt_or_ge b' (T.toFun x) with h1 | h1
        · by_cases h2 : T.toFun x < a
          · have := hval x hx h1 h2 hxp; linarith
          · rw [not_lt] at h2; linarith [hpa]
        · linarith [hma₁, hbm]
    have hcard₁ : (T.finite_criticalSet.toFinset.filter (fun x => b' < T.toFun x ∧ T.toFun x < a₁)).card ≤ N := by
      have hsub : (T.finite_criticalSet.toFinset.filter (fun x => b' < T.toFun x ∧ T.toFun x < a₁)) ⊆ F' := by
        intro x hx
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hx
        refine Finset.mem_erase.2 ⟨fun h => ?_, ?_⟩
        · subst h; linarith [hx.2.2]
        · simp only [hF, Finset.mem_filter, Set.Finite.mem_toFinset]
          exact ⟨hx.1, hx.2.1, hx.2.2.trans (ha₁p.trans hpa)⟩
      have := Finset.card_le_card hsub
      rw [hF', Finset.card_erase_of_mem hpF] at this
      omega
    have hidx₁ : ∀ x (hx : x ∈ T.criticalSet), b' < T.toFun x → T.toFun x < a₁ → μ ≤ T.index x hx :=
      fun x hx h1 h2 => hidx x hx h1 (h2.trans (ha₁p.trans hpa))
    have hA : ∀ j, j < μ → IsZero (relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic a₁))
        (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic b'))) j) := ih hba₁ ha₁1 hne₁ hcard₁ hidx₁
    have honly : ∀ x ∈ T.criticalSet, T.toFun x ∈ Icc a₁ a → x = p := by
      intro x hx hfx
      by_contra hxp
      have h1 : b' < T.toFun x := lt_of_le_of_lt hba₁ (lt_of_le_of_ne hfx.1 (hne₁ x hx).2.symm)
      have h2 : T.toFun x < a := lt_of_le_of_ne hfx.2 (hne x hx).2
      have := hval x hx h1 h2 hxp
      linarith [hfx.1]
    have hμp : μ ≤ T.index p hp := hidx p hp hbp hpa
    obtain ⟨isoL⟩ := T.nonempty_relativeSingularHomology_iso_disk_of_unique Cat R hp (lt_of_lt_of_le hb' hba₁) ha₁p hpa ha1 honly k
    have hB : IsZero (relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic a)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic a₁))) k) :=
      (isZero_relativeSingularHomologyDisk_of_ne Cat R _ k (by omega)).of_iso isoL
    have h01 : T.toFun ⁻¹' Iic b' ⊆ T.toFun ⁻¹' Iic a₁ := fun x hx => show T.toFun x ≤ a₁ from le_trans (mem_Iic.1 hx) hba₁
    have h12 : T.toFun ⁻¹' Iic a₁ ⊆ T.toFun ⁻¹' Iic a := fun x hx => show T.toFun x ≤ a from le_trans (mem_Iic.1 hx) (ha₁p.trans hpa).le
    let i := subspaceInclusionOfSubset (X := TopCat.of C.total) h01
    let j := subspaceInclusionOfSubset (X := TopCat.of C.total) h12
    let ij := subspaceInclusionOfSubset (X := TopCat.of C.total) (h01.trans h12)
    have hij : i ≫ j = ij := rfl
    have hex := exact_tripleHomologyInclusion_tripleHomologyProjection Cat R hij (Set.inclusion_injective h12) k
    have hA' : IsZero (relativeSingularHomology Cat R i k) := (hA k hk).of_iso (relativeSingularHomologyIsoPreimage Cat R h01 k)
    have hB' : IsZero (relativeSingularHomology Cat R j k) := hB.of_iso (relativeSingularHomologyIsoPreimage Cat R h12 k)
    have hmid : IsZero (relativeSingularHomology Cat R ij k) := hex.isZero_X₂ (hA'.eq_of_src _ _) (hB'.eq_of_tgt _ _)
    exact hmid.of_iso (relativeSingularHomologyIsoPreimage Cat R (h01.trans h12) k).symm

theorem _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.NondegenerateHeightFunction.nonempty_relativeSingularHomology_total_iso {b' d : ℝ} (hb'd : b' ≤ d) (hd0 : 0 < d)
    (hd1 : d < 1) (hreg : ∀ x ∈ T.criticalSet, T.toFun x < d) (k : ℕ) :
    Nonempty (relativeSingularHomology Cat R (subspaceInclusion (TopCat.of C.total) (T.toFun ⁻¹' Iic b')) k ≅
      relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic d)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic b'))) k) := by
  obtain ⟨d', hd'0, hd'd, hreg'⟩ : ∃ d', 0 < d' ∧ d' < d ∧ ∀ x ∈ T.criticalSet, T.toFun x < d' := by
    classical
    by_cases hne : T.criticalSet.Nonempty
    · obtain ⟨q, hq, hqmax⟩ := T.finite_criticalSet.exists_maximalFor T.toFun T.criticalSet hne
      refine ⟨(T.toFun q + d) / 2, by have := T.toFun_pos_of_mem_criticalSet hq; linarith, by have := hreg q hq; linarith, ?_⟩
      intro x hx
      have hxq : T.toFun x ≤ T.toFun q := not_lt.1 fun h => (lt_irrefl _ (lt_of_lt_of_le h (hqmax hx h.le)))
      have := hreg q hq; linarith
    · refine ⟨d / 2, by linarith, by linarith, fun x hx => absurd ⟨x, hx⟩ hne⟩
  have hregd : ∀ x, d' ≤ T.toFun x → mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) T.toFun x ≠ 0 :=
    fun x hx hc => absurd (hreg' x hc) (not_lt.2 hx)
  obtain ⟨K, hK0, hK1, hKfix⟩ := T.exists_deformation_into_sublevel_of_regular hd'0 hd'd hd1 hregd
  let K' : C(unitInterval × ↥(Set.univ : Set C.total), C.total) := K.comp ⟨fun q => (q.1, q.2.1), by fun_prop⟩
  have hZ : T.toFun ⁻¹' Iic d ⊆ (Set.univ : Set C.total) := Set.subset_univ _
  obtain ⟨G, hG⟩ := NondegenerateHeightFunction.homotopyEquivOfStrongDeformationRetract (X := C.total) hZ K' (fun y => hK0 y.1) (fun _ _ => Set.mem_univ _)
    (fun y => hK1 y.1) (fun t y hy => hKfix t y.1 hy)
  have hA₀ : T.toFun ⁻¹' Iic b' ⊆ T.toFun ⁻¹' Iic d := fun x hx => show T.toFun x ≤ d from le_trans (mem_Iic.1 hx) hb'd
  have iso1 := CriticalPointTheory.relativeSingularHomologyIsoOfInclusionHomotopyEquiv Cat R hA₀ (hA₀.trans hZ) G hG k
  let φ : ↥(Set.univ : Set C.total) ≃ₜ C.total := Homeomorph.Set.univ C.total
  have iso2 : relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(Set.univ : Set C.total)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic b'))) k ≅
      relativeSingularHomology Cat R (subspaceInclusion (TopCat.of C.total) (T.toFun ⁻¹' Iic b')) k := by
    refine relativeSingularHomologyIsoOfIsIsoPair Cat R _ _
      (TopCat.isoOfHomeo ((Homeomorph.Set.univ C.total).subtype (p := fun x => x ∈ Subtype.val ⁻¹' (T.toFun ⁻¹' Iic b'))
        (q := fun x => x ∈ T.toFun ⁻¹' Iic b') (fun x => Iff.rfl))).hom
      (TopCat.isoOfHomeo φ).hom ?_ (subspaceInclusion_injective _ _) (subspaceInclusion_injective _ _) k
    rfl
  exact ⟨iso2.symm ≪≫ iso1.symm⟩

theorem _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.NondegenerateHeightFunction.isZero_relativeSingularHomology_total_of_le_index {b' : ℝ} (hb'0 : 0 < b') (hb'1 : b' < 1)
    (hb'reg : ∀ x ∈ T.criticalSet, T.toFun x ≠ b') (μ : ℕ) (hidx : ∀ x (hx : x ∈ T.criticalSet), b' < T.toFun x → μ ≤ T.index x hx)
    (k : ℕ) (hk : k < μ) : IsZero (relativeSingularHomology Cat R (subspaceInclusion (TopCat.of C.total) (T.toFun ⁻¹' Iic b')) k) := by
  classical
  obtain ⟨d, hb'd, hd1, hreg, hdne⟩ : ∃ d, b' ≤ d ∧ d < 1 ∧ (∀ x ∈ T.criticalSet, T.toFun x < d) ∧ ∀ x ∈ T.criticalSet, T.toFun x ≠ d := by
    by_cases hne : T.criticalSet.Nonempty
    · obtain ⟨q, hq, hqmax⟩ := T.finite_criticalSet.exists_maximalFor T.toFun T.criticalSet hne
      have hq1 := T.toFun_lt_one_of_mem_criticalSet hq
      refine ⟨max b' ((T.toFun q + 1) / 2), le_max_left _ _, max_lt hb'1 (by linarith), fun x hx => ?_, fun x hx h => ?_⟩
      · have hxq : T.toFun x ≤ T.toFun q := not_lt.1 fun h => (lt_irrefl _ (lt_of_lt_of_le h (hqmax hx h.le)))
        exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      · have hxq : T.toFun x ≤ T.toFun q := not_lt.1 fun h' => (lt_irrefl _ (lt_of_lt_of_le h' (hqmax hx h'.le)))
        have : T.toFun x < max b' ((T.toFun q + 1) / 2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        exact absurd h this.ne
    · exact ⟨b', le_rfl, hb'1, fun x hx => absurd ⟨x, hx⟩ hne, fun x hx => absurd ⟨x, hx⟩ hne⟩
  obtain ⟨isoTop⟩ := T.nonempty_relativeSingularHomology_total_iso Cat R hb'd (lt_of_lt_of_le hb'0 hb'd) hd1 hreg k
  refine IsZero.of_iso ?_ isoTop
  exact T.isZero_relativeSingularHomology_of_le_index Cat R hb'0 μ _ hb'd hd1 (fun x hx => ⟨hb'reg x hx, hdne x hx⟩) le_rfl
    (fun x hx h1 _ => hidx x hx h1) k hk

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
