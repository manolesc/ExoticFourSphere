import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.SublevelCellAttachment
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.CellularFiltrationInduction
import Mathlib.Algebra.Category.ModuleCat.Free

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

section

open Set ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
open scoped Manifold ContDiff

variable (Cat : Type u) [Category.{v} Cat] [Abelian Cat] [HasCoproducts.{0} Cat] (R : Cat)
  {n : ℕ} {C : ManifoldTriad.{0} n} (T : C.NondegenerateHeightFunction)

theorem _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.NondegenerateHeightFunction.isZero_relativeSingularHomology_of_index_ne {b' : ℝ} (hb' : 0 < b') (k : ℕ) :
    ∀ (N : ℕ) {a : ℝ}, b' ≤ a → a < 1 → (∀ x ∈ T.criticalSet, T.toFun x ≠ b' ∧ T.toFun x ≠ a) →
      (T.finite_criticalSet.toFinset.filter (fun x => b' < T.toFun x ∧ T.toFun x < a)).card ≤ N →
      (∀ x (hx : x ∈ T.criticalSet), b' < T.toFun x → T.toFun x < a → T.index x hx ≠ k) →
      IsZero (relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic a)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic b'))) k) := by
  classical
  intro N
  induction N with
  | zero =>
    intro a hba ha1 hne hcard _
    have hreg : ∀ x ∈ T.criticalSet, T.toFun x ∉ Icc b' a := by
      intro x hx hfx
      have h0 := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
      have : x ∈ T.finite_criticalSet.toFinset.filter (fun x => b' < T.toFun x ∧ T.toFun x < a) := by
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨hx, lt_of_le_of_ne hfx.1 (hne x hx).1.symm, lt_of_le_of_ne hfx.2 (hne x hx).2⟩
      rw [h0] at this; exact absurd this (Finset.notMem_empty _)
    exact T.isZero_relativeSingularHomology_of_no_critical_value Cat R hb' hba ha1 hreg k
  | succ N ih =>
    intro a hba ha1 hne hcard hidx
    set F := T.finite_criticalSet.toFinset.filter (fun x => b' < T.toFun x ∧ T.toFun x < a) with hF
    by_cases hFe : F = ∅
    · exact ih hba ha1 hne (by rw [← hF, hFe]; simp) hidx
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
    have hidx₁ : ∀ x (hx : x ∈ T.criticalSet), b' < T.toFun x → T.toFun x < a₁ → T.index x hx ≠ k :=
      fun x hx h1 h2 => hidx x hx h1 (h2.trans (ha₁p.trans hpa))
    have hA : IsZero (relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic a₁))
        (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic b'))) k) := ih hba₁ ha₁1 hne₁ hcard₁ hidx₁
    have honly : ∀ x ∈ T.criticalSet, T.toFun x ∈ Icc a₁ a → x = p := by
      intro x hx hfx
      by_contra hxp
      have h1 : b' < T.toFun x := lt_of_le_of_lt hba₁ (lt_of_le_of_ne hfx.1 (hne₁ x hx).2.symm)
      have h2 : T.toFun x < a := lt_of_le_of_ne hfx.2 (hne x hx).2
      have := hval x hx h1 h2 hxp
      linarith [hfx.1]
    have hkp : T.index p hp ≠ k := hidx p hp hbp hpa
    obtain ⟨isoL⟩ := T.nonempty_relativeSingularHomology_iso_disk_of_unique Cat R hp (lt_of_lt_of_le hb' hba₁) ha₁p hpa ha1 honly k
    have hB : IsZero (relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic a)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic a₁))) k) :=
      (isZero_relativeSingularHomologyDisk_of_ne Cat R _ k (fun h => hkp h.symm)).of_iso isoL
    have h01 : T.toFun ⁻¹' Iic b' ⊆ T.toFun ⁻¹' Iic a₁ := fun x hx => show T.toFun x ≤ a₁ from le_trans (mem_Iic.1 hx) hba₁
    have h12 : T.toFun ⁻¹' Iic a₁ ⊆ T.toFun ⁻¹' Iic a := fun x hx => show T.toFun x ≤ a from le_trans (mem_Iic.1 hx) (ha₁p.trans hpa).le
    let i := subspaceInclusionOfSubset (X := TopCat.of C.total) h01
    let j := subspaceInclusionOfSubset (X := TopCat.of C.total) h12
    let ij := subspaceInclusionOfSubset (X := TopCat.of C.total) (h01.trans h12)
    have hij : i ≫ j = ij := rfl
    have hex := exact_tripleHomologyInclusion_tripleHomologyProjection Cat R hij (Set.inclusion_injective h12) k
    have hA' : IsZero (relativeSingularHomology Cat R i k) := hA.of_iso (relativeSingularHomologyIsoPreimage Cat R h01 k)
    have hB' : IsZero (relativeSingularHomology Cat R j k) := hB.of_iso (relativeSingularHomologyIsoPreimage Cat R h12 k)
    have hmid : IsZero (relativeSingularHomology Cat R ij k) := hex.isZero_X₂ (hA'.eq_of_src _ _) (hB'.eq_of_tgt _ _)
    exact hmid.of_iso (relativeSingularHomologyIsoPreimage Cat R (h01.trans h12) k).symm

def _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.NondegenerateHeightFunction.sublevelInclusion {b b' : ℝ} (h : b ≤ b') :
    C(↥(T.toFun ⁻¹' Iic b), ↥(T.toFun ⁻¹' Iic b')) :=
  ⟨Set.inclusion fun x hx => show T.toFun x ≤ b' from le_trans (mem_Iic.1 hx) h, continuous_inclusion _⟩

def _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.NondegenerateHeightFunction.sublevelWithinHomeomorph {s t : ℝ} (hst : s ≤ t) :
    ↥(Subtype.val ⁻¹' (T.toFun ⁻¹' Iic s) : Set ↥(T.toFun ⁻¹' Iic t)) ≃ₜ ↥(T.toFun ⁻¹' Iic s) where
  toFun x := ⟨x.1.1, show T.toFun x.1.1 ≤ s from x.2⟩
  invFun y := ⟨⟨y.1, show T.toFun y.1 ≤ t from le_trans (mem_Iic.1 y.2) hst⟩, show T.toFun y.1 ≤ s from y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

@[simp] lemma _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.NondegenerateHeightFunction.sublevelSubsetHomeomorph_apply_coe {s t : ℝ} (hst : s ≤ t)
    (x : ↥(Subtype.val ⁻¹' (T.toFun ⁻¹' Iic s) : Set ↥(T.toFun ⁻¹' Iic t))) : ((T.sublevelWithinHomeomorph hst x : ↥(T.toFun ⁻¹' Iic s)) : C.total) = x.1.1 := rfl

end

namespace CellularFiltration

open Submodule

variable {Λ : Type} [Ring Λ] {X : TopCat.{0}} {G : ℕ → Set X} {hmono : ∀ n, G n ⊆ G (n + 1)}

abbrev homologyMapOfLE (Cat : Type u) [Category.{v} Cat] [Abelian Cat] [HasCoproducts.{0} Cat] (R : Cat) {m N : ℕ} (h : m ≤ N) (k : ℕ) :
    levelRelHomology Cat R G hmono m k ⟶ levelRelHomology Cat R G hmono N k :=
  tripleHomologyInclusion Cat R (bottomInclusion G hmono m) (subspaceInclusionOfSubset (X := X) (monotone_nat_of_le_succ hmono h)) (bottomInclusion G hmono N) rfl k

lemma homologyMapOfLE_refl (Cat : Type u) [Category.{v} Cat] [Abelian Cat] [HasCoproducts.{0} Cat] (R : Cat) (m k : ℕ) :
    homologyMapOfLE Cat R (G := G) (hmono := hmono) (le_refl m) k = 𝟙 _ := by
  show relativeSingularHomologyMap Cat R _ _ (𝟙 _) _ _ k = _
  exact relativeSingularHomologyMap_id Cat R _ _ k

lemma homologyMapOfLE_comp (Cat : Type u) [Category.{v} Cat] [Abelian Cat] [HasCoproducts.{0} Cat] (R : Cat) {m N N' : ℕ} (h : m ≤ N) (h' : N ≤ N') (k : ℕ) :
    homologyMapOfLE Cat R (G := G) (hmono := hmono) h k ≫ homologyMapOfLE Cat R h' k = homologyMapOfLE Cat R (h.trans h') k := by
  show relativeSingularHomologyMap Cat R _ _ _ _ _ k ≫ relativeSingularHomologyMap Cat R _ _ _ _ _ k = relativeSingularHomologyMap Cat R _ _ _ _ _ k
  rw [relativeSingularHomologyMap_comp]
  · exact relativeSingularHomologyMap_congr Cat R _ _ (Category.comp_id _) rfl _ _ k
  · rfl

lemma homologyMapOfLE_succ (Cat : Type u) [Category.{v} Cat] [Abelian Cat] [HasCoproducts.{0} Cat] (R : Cat) (N k : ℕ) :
    homologyMapOfLE Cat R (G := G) (hmono := hmono) (Nat.le_succ N) k = levelRelHomologyInclusion Cat R G hmono N k := rfl

theorem exists_basis_levelRelHomology_of_layers (R : ModuleCat.{0} Λ) (lam : ℕ) (J : ℕ → Prop) [DecidablePred J]
    (htriv : ∀ m, ¬ J m → ∀ k, IsZero (layerHomology (ModuleCat.{0} Λ) R G hmono m k))
    (hcrit : ∀ m, J m → ∀ k, k ≠ lam → IsZero (layerHomology (ModuleCat.{0} Λ) R G hmono m k))
    (e : ∀ m, J m → ↑(levelRelHomology (ModuleCat.{0} Λ) R G hmono (m + 1) lam))
    (hgen : ∀ m (hm : J m), ∃ b : Module.Basis Unit Λ ↑(layerHomology (ModuleCat.{0} Λ) R G hmono m lam), b () = (levelToLayerHomology (ModuleCat.{0} Λ) R G hmono m lam) (e m hm)) :
    ∀ N : ℕ, ∃ B : Module.Basis {m : Fin N // J m} Λ ↑(levelRelHomology (ModuleCat.{0} Λ) R G hmono N lam),
      ∀ m : {m : Fin N // J m}, B m = (homologyMapOfLE (ModuleCat.{0} Λ) R (G := G) (hmono := hmono) (Nat.succ_le_of_lt m.1.2) lam) (e m.1 m.2) := by
  intro N
  induction N with
  | zero =>
    have h0 : IsZero (levelRelHomology (ModuleCat.{0} Λ) R G hmono 0 lam) := isZero_levelRelHomology_zero lam
    have : Subsingleton ↑(levelRelHomology (ModuleCat.{0} Λ) R G hmono 0 lam) := (ModuleCat.isZero_iff_subsingleton.1 h0)
    have : IsEmpty {m : Fin 0 // J m} := ⟨fun m => Fin.elim0 m.1⟩
    exact ⟨Module.Basis.empty _, fun m => Fin.elim0 m.1⟩
  | succ N ih =>
    obtain ⟨B, hB⟩ := ih
    let Sx : ShortComplex (ModuleCat.{0} Λ) := ShortComplex.mk (levelRelHomologyInclusion (ModuleCat.{0} Λ) R G hmono N lam) (levelToLayerHomology (ModuleCat.{0} Λ) R G hmono N lam)
      (tripleHomologyInclusion_comp_tripleHomologyProjection (ModuleCat.{0} Λ) R _ lam)
    have hex : Sx.Exact := exact_levelRelHomologyInclusion_levelToLayerHomology (C := ModuleCat.{0} Λ) (R := R) (hmono := hmono) N lam
    have hmonoN : Mono (levelRelHomologyInclusion (ModuleCat.{0} Λ) R G hmono N lam) := by
      by_cases hJ : J N
      · exact mono_levelRelHomologyInclusion_of_isZero_layerHomology N lam (hcrit N hJ (lam + 1) (by omega))
      · exact mono_levelRelHomologyInclusion_of_isZero_layerHomology N lam (htriv N hJ (lam + 1))
    by_cases hJ : J N
    · obtain ⟨b, hb⟩ := hgen N hJ
      let u : {m : Fin N // J m} ⊕ Unit → ↑(levelRelHomology (ModuleCat.{0} Λ) R G hmono (N + 1) lam) :=
        Sum.elim (fun m => (levelRelHomologyInclusion (ModuleCat.{0} Λ) R G hmono N lam) (B m)) (fun _ => e N hJ)
      have huv : u ∘ Sum.inl = (levelRelHomologyInclusion (ModuleCat.{0} Λ) R G hmono N lam) ∘ B := rfl
      have hli : LinearIndependent Λ u := by
        refine ModuleCat.linearIndependent_leftExact (S := Sx) hex B.linearIndependent ?_ hmonoN huv
        have : (Sx.g ∘ u ∘ Sum.inr) = fun _ => b () := by
          funext x; simp [u, Sx, hb]
        rw [this]
        exact b.linearIndependent.comp (fun _ => ()) (fun _ _ _ => Subsingleton.elim _ _)
      have hsp : ⊤ ≤ Submodule.span Λ (Set.range u) := by
        refine ModuleCat.span_exact (S := Sx) hex huv (le_of_eq B.span_eq.symm) ?_
        have : (Sx.g ∘ u ∘ Sum.inr) = fun _ => b () := by
          funext x; simp [u, Sx, hb]
        rw [this]
        have hr : Set.range (fun _ : Unit => b ()) = Set.range b := by
          ext y; constructor <;> rintro ⟨x, rfl⟩ <;> exact ⟨(), by cases x; rfl⟩
        rw [hr, b.span_eq]
      let B' : Module.Basis ({m : Fin N // J m} ⊕ Unit) Λ ↑(levelRelHomology (ModuleCat.{0} Λ) R G hmono (N + 1) lam) := Module.Basis.mk hli hsp
      let σ : {m : Fin (N + 1) // J m} ≃ {m : Fin N // J m} ⊕ Unit :=
        { toFun := fun m => if h : (m.1 : ℕ) < N then Sum.inl ⟨⟨m.1, h⟩, m.2⟩ else Sum.inr ()
          invFun := Sum.elim (fun m => ⟨m.1.castSucc, m.2⟩) (fun _ => ⟨Fin.last N, hJ⟩)
          left_inv := fun m => by
            by_cases h : (m.1 : ℕ) < N
            · simp [h]
            · have : m.1 = Fin.last N := Fin.eq_of_val_eq (by simp; omega)
              simp [h]; exact Subtype.ext this.symm
          right_inv := fun x => by
            rcases x with m | u
            · simp [m.1.2]
            · simp }
      refine ⟨B'.reindex σ.symm, fun m => ?_⟩
      rw [Module.Basis.reindex_apply, Equiv.symm_symm]
      by_cases h : (m.1 : ℕ) < N
      · have hσ : σ m = Sum.inl ⟨⟨m.1, h⟩, m.2⟩ := dif_pos h
        rw [hσ, Module.Basis.mk_apply]
        show (levelRelHomologyInclusion (ModuleCat.{0} Λ) R G hmono N lam) (B ⟨⟨m.1, h⟩, m.2⟩) = _
        rw [hB ⟨⟨m.1, h⟩, m.2⟩, ← homologyMapOfLE_succ, ← ModuleCat.comp_apply, homologyMapOfLE_comp]
      · have hσ : σ m = Sum.inr () := dif_neg h
        rw [hσ, Module.Basis.mk_apply]
        have hm : (m.1 : ℕ) = N := by have := m.1.2; omega
        show e N hJ = _
        have : ∀ (m' : ℕ) (hm' : J m') (hle : m' + 1 ≤ N + 1) (heq : m' = N),
            (homologyMapOfLE (ModuleCat.{0} Λ) R (G := G) (hmono := hmono) hle lam) (e m' hm') = e N hJ := by
          intro m' hm' hle heq; subst heq; rw [homologyMapOfLE_refl]; rfl
        exact (this m.1 m.2 _ hm).symm
    · have hiso : IsIso (levelRelHomologyInclusion (ModuleCat.{0} Λ) R G hmono N lam) := isIso_levelRelHomologyInclusion_of_isZero_layerHomology N lam (htriv N hJ lam) (htriv N hJ (lam + 1))
      let eqv : ↑(levelRelHomology (ModuleCat.{0} Λ) R G hmono N lam) ≃ₗ[Λ] ↑(levelRelHomology (ModuleCat.{0} Λ) R G hmono (N + 1) lam) := (asIso (levelRelHomologyInclusion (ModuleCat.{0} Λ) R G hmono N lam)).toLinearEquiv
      let σ : {m : Fin (N + 1) // J m} ≃ {m : Fin N // J m} :=
        { toFun := fun m => ⟨⟨m.1, by
            have := m.1.2
            rcases Nat.lt_succ_iff_lt_or_eq.1 this with h | h
            · exact h
            · exact absurd (h ▸ m.2 : J N) hJ⟩, m.2⟩
          invFun := fun m => ⟨m.1.castSucc, m.2⟩
          left_inv := fun m => by ext; simp
          right_inv := fun m => by ext; simp }
      refine ⟨(B.map eqv).reindex σ.symm, fun m => ?_⟩
      rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.map_apply, hB]
      show (levelRelHomologyInclusion (ModuleCat.{0} Λ) R G hmono N lam) _ = _
      rw [← homologyMapOfLE_succ, ← ModuleCat.comp_apply, homologyMapOfLE_comp]
      rfl

end CellularFiltration

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
