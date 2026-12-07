import FourManifoldQuotient.CellHolonomy.AlternatingRankSum
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.OpenCoverRankSum
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.TorusFiniteHomology
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SingularChainComplex
import ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupPushout.PushoutOfSubset

open scoped ContinuousMap
open CategoryTheory CategoryTheory.Limits Set ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.HomologyAndMappingTori

noncomputable section

namespace FourManifoldQuotient

namespace ArgPreimageHomology

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

theorem truncatedAlternatingRankSum_eq_of_hasAlternatingRankSum {c : ℤ} {d : ℕ} (h : HasAlternatingRankSum Y c) (hd : FiniteHomologyVanishingAbove Y d) : truncatedAlternatingRankSum Y (d + 1) = c := by
  obtain ⟨d', hd', rfl⟩ := h
  rcases le_total d d' with hle | hle
  · exact hd.truncatedAlternatingRankSum_eq_of_lt (by omega) (by omega)
  · exact hd'.truncatedAlternatingRankSum_eq_of_lt (by omega) (by omega)

theorem hasAlternatingRankSum_of_finiteHomologyVanishingAbove {d : ℕ} (hd : FiniteHomologyVanishingAbove Y d) : HasAlternatingRankSum Y (truncatedAlternatingRankSum Y (d + 1)) := ⟨d, hd, rfl⟩

theorem hasAlternatingRankSum_of_homotopyEquiv {c : ℤ} (e : Y ≃ₕ Z) (h : HasAlternatingRankSum Y c) : HasAlternatingRankSum Z c := by
  obtain ⟨d, hd, rfl⟩ := h
  exact ⟨d, hd.of_homotopyEquiv e, (truncatedAlternatingRankSum_congr_homotopyEquiv e _).symm⟩

theorem hasAlternatingRankSum_of_homeomorph {c : ℤ} (e : Y ≃ₜ Z) (h : HasAlternatingRankSum Y c) : HasAlternatingRankSum Z c :=
  hasAlternatingRankSum_of_homotopyEquiv e.toHomotopyEquiv h

theorem hasFiniteHomology_of_homeomorph (e : Y ≃ₜ Z) (h : HasFiniteHomology Y) : HasFiniteHomology Z :=
  let ⟨d, hd⟩ := h; ⟨d, hd.of_homeomorph e⟩

theorem isZero_integralHomology_of_isEmpty [IsEmpty Y] (k : ℕ) : IsZero (integralHomology Y k) := by
  have hε : IsEmpty (SingularSimplex.Simplex (TopCat.of Y) k) :=
    ⟨fun σ => IsEmpty.false (σ.toContinuousMap (Classical.arbitrary _))⟩
  have hX : IsZero ((singularChains (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of Y)).X k) :=
    (IsZero.iff_id_eq_zero _).mpr (singularChains_hom_ext _ _ fun σ => isEmptyElim σ)
  have : (singularChains (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of Y)).ExactAt k :=
    ShortComplex.exact_of_isZero_X₂ _ hX
  exact this.isZero_homology

theorem hasAlternatingRankSum_of_isEmpty [IsEmpty Y] : HasAlternatingRankSum Y 0 := by
  have hs : ∀ k, Subsingleton (integralHomology Y k) := fun k => ModuleCat.subsingleton_of_isZero (isZero_integralHomology_of_isEmpty k)
  refine ⟨0, ⟨fun k => ?_, fun k _ => hs k⟩, ?_⟩
  · have := hs k
    exact Module.Finite.of_injective (0 : integralHomology Y k →ₗ[ℤ] ℤ) (fun a b _ => Subsingleton.elim a b)
  · have := hs 0
    simp [truncatedAlternatingRankSum, Module.finrank_zero_of_subsingleton]

theorem hasAlternatingRankSum_pi_fin_zero : HasAlternatingRankSum (Fin 0 → AddCircle (1 : ℝ)) 1 :=
  ⟨0, TorusFiniteHomology.finiteHomologyVanishingAbove_torus 0, by simp [truncatedAlternatingRankSum, TorusIntegralHomology.finrank_integralHomology]⟩

theorem hasAlternatingRankSum_of_contractible [ContractibleSpace Y] : HasAlternatingRankSum Y 1 := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit Y
  let e' : Unit ≃ₜ (Fin 0 → AddCircle (1 : ℝ)) := Homeomorph.homeomorphOfUnique _ _
  exact hasAlternatingRankSum_of_homotopyEquiv (e.trans e'.toHomotopyEquiv).symm hasAlternatingRankSum_pi_fin_zero

end ArgPreimageHomology

open ArgPreimageHomology in
theorem alternatingRankSumBasicProperties_holds : AlternatingRankSumBasicProperties := by
  refine ⟨fun Y _ ⟨d, hd⟩ => ⟨_, hasAlternatingRankSum_of_finiteHomologyVanishingAbove hd⟩, fun Y _ c c' h h' => ?_,
    fun Y _ c d h hd => truncatedAlternatingRankSum_eq_of_hasAlternatingRankSum h hd, fun Y Z _ _ c e h => hasAlternatingRankSum_of_homotopyEquiv e h,
    fun Y _ _ => hasAlternatingRankSum_of_contractible, fun Y _ _ => hasAlternatingRankSum_of_isEmpty⟩
  obtain ⟨d, hd, rfl⟩ := h
  exact truncatedAlternatingRankSum_eq_of_hasAlternatingRankSum h' hd

instance instFactAlternatingRankSumBasicProperties : Fact AlternatingRankSumBasicProperties := ⟨alternatingRankSumBasicProperties_holds⟩

namespace ArgPreimageHomology

theorem surjective_and_injective_of_comp_eq_id {M N : ModuleCat.{0} ℤ} (i : M ⟶ N) (r : N ⟶ M) (h : i ≫ r = 𝟙 M) :
    Function.Surjective r.hom ∧ Function.Injective i.hom := by
  have h' : ∀ x, r.hom (i.hom x) = x := fun x => by
    simpa using congrArg (fun φ : M ⟶ M => φ.hom x) h
  exact ⟨fun x => ⟨i.hom x, h' x⟩, fun a b hab => by rw [← h' a, ← h' b, hab]⟩

theorem finiteHomologyVanishingAbove_of_isOpen_cover {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) :
    (∀ dX dI : ℕ, FiniteHomologyVanishingAbove X dX → FiniteHomologyVanishingAbove ↥(U ∩ V) dI → FiniteHomologyVanishingAbove ↥U (max dX dI) ∧ FiniteHomologyVanishingAbove ↥V (max dX dI)) ∧
    (∀ dX dU dV : ℕ, FiniteHomologyVanishingAbove X dX → FiniteHomologyVanishingAbove ↥U dU → FiniteHomologyVanishingAbove ↥V dV → FiniteHomologyVanishingAbove ↥(U ∩ V) (max dX (max dU dV))) := by
  let X' : TopCat.{0} := TopCat.of X
  let ZC : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  have hq := quasiIso_smallChainsInclusion_pairCover (X := X') U V (ModuleCat.{0} ℤ) ZC hU hV hUV
  let A : ℕ → ModuleCat.{0} ℤ := fun k => singularHomology (ModuleCat.{0} ℤ) ZC (TopCat.of ↥(U ∩ V)) k
  let B : ℕ → ModuleCat.{0} ℤ := fun k =>
    singularHomology (ModuleCat.{0} ℤ) ZC (TopCat.of ↥U) k ⊞ singularHomology (ModuleCat.{0} ℤ) ZC (TopCat.of ↥V) k
  let C' : ℕ → ModuleCat.{0} ℤ := fun k => singularHomology (ModuleCat.{0} ℤ) ZC X' k
  let f : ∀ k, A k ⟶ B k := fun k => interHomologyToBiprod (ModuleCat.{0} ℤ) ZC (X := X') U V k
  let g : ∀ k, B k ⟶ C' k := fun k => biprodHomologyToHomology (ModuleCat.{0} ℤ) ZC X' U V k
  let δ : ∀ k, C' (k + 1) ⟶ A k := fun k => coverConnectingHom (ModuleCat.{0} ℤ) ZC X' U V (k + 1) k rfl
  have exfg : ∀ k, LinearMap.range (f k).hom = LinearMap.ker (g k).hom := fun k =>
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (homology_exact_at_biprod (ModuleCat.{0} ℤ) ZC X' U V k)
  have exdf : ∀ k, LinearMap.range (δ k).hom = LinearMap.ker (f k).hom := fun k =>
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (homology_exact_at_inter (ModuleCat.{0} ℤ) ZC X' U V (k + 1) k rfl)
  constructor
  · intro dX dI hX hI
    have finB : ∀ k, Module.Finite ℤ (B k) := fun k => by
      have := hI.module_finite k; have := hX.module_finite k
      exact ExactSequenceRank.finite_middle_of_exact_of_wellFoundedSubmodules (f k).hom (g k).hom (exfg k)
    have zeroB : ∀ k, max dX dI < k → Subsingleton (B k) := fun k hk => by
      have : Subsingleton (A k) := hI.subsingleton_of_lt k (by omega)
      have : Subsingleton (C' k) := hX.subsingleton_of_lt k (by omega)
      exact ExactSequenceRank.subsingleton_of_exact (f k).hom (g k).hom (exfg k)
    have r1 : ∀ k, Function.Surjective (biprod.fst : B k ⟶ _).hom ∧ Function.Injective (biprod.inl : _ ⟶ B k).hom :=
      fun k => surjective_and_injective_of_comp_eq_id _ _ biprod.inl_fst
    have r2 : ∀ k, Function.Surjective (biprod.snd : B k ⟶ _).hom ∧ Function.Injective (biprod.inr : _ ⟶ B k).hom :=
      fun k => surjective_and_injective_of_comp_eq_id _ _ biprod.inr_snd
    refine ⟨⟨fun k => ?_, fun k hk => ?_⟩, ⟨fun k => ?_, fun k hk => ?_⟩⟩
    · have := finB k
      exact Module.Finite.of_surjective _ (r1 k).1
    · have := zeroB k hk
      exact (r1 k).2.subsingleton
    · have := finB k
      exact Module.Finite.of_surjective _ (r2 k).1
    · have := zeroB k hk
      exact (r2 k).2.subsingleton
  · intro dX dU dV hX hU' hV'
    refine ⟨fun k => ?_, fun k hk => ?_⟩
    · have := hX.module_finite (k + 1); have := hU'.module_finite k; have := hV'.module_finite k
      have : Module.Finite ℤ (B k) := ExactSequenceRank.finite_biprod _ _
      exact ExactSequenceRank.finite_middle_of_exact_of_wellFoundedSubmodules (δ k).hom (f k).hom (exdf k)
    · have : Subsingleton (C' (k + 1)) := hX.subsingleton_of_lt (k + 1) (by omega)
      have := hU'.subsingleton_of_lt k (by omega); have := hV'.subsingleton_of_lt k (by omega)
      have : Subsingleton (B k) := (ModuleCat.biprodIsoProd _ _).toLinearEquiv.injective.subsingleton
      exact ExactSequenceRank.subsingleton_of_exact (δ k).hom (f k).hom (exdf k)

end ArgPreimageHomology

open ArgPreimageHomology in
theorem alternatingRankSumOpenUnionFormula_holds : AlternatingRankSumOpenUnionFormula := by
  intro Y _ U V hU hV
  let X := ↥(U ∪ V)
  let U' : Set X := Subtype.val ⁻¹' U
  let V' : Set X := Subtype.val ⁻¹' V
  have hU' : IsOpen U' := hU.preimage continuous_subtype_val
  have hV' : IsOpen V' := hV.preimage continuous_subtype_val
  have hUV' : U' ∪ V' = univ := by
    ext x; exact ⟨fun _ => trivial, fun _ => x.2⟩
  let eU : ↥U' ≃ₜ ↥U := ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion.preimageValHomeomorph subset_union_left
  let eV : ↥V' ≃ₜ ↥V := ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion.preimageValHomeomorph subset_union_right
  let eI : ↥(U' ∩ V') ≃ₜ ↥(U ∩ V) :=
    ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion.preimageValHomeomorph (S := U ∩ V) (Y := U ∪ V)
      (inter_subset_left.trans subset_union_left)
  obtain ⟨F1, F2⟩ := finiteHomologyVanishingAbove_of_isOpen_cover hU' hV' hUV'
  refine ⟨fun a b c ha hb hc => ?_, fun ⟨dX, hX⟩ ⟨dI, hI⟩ => ?_, fun ⟨dX, hX⟩ ⟨dU, hUb⟩ ⟨dV, hVb⟩ => ?_⟩
  · obtain ⟨dU, hUb, -⟩ := id ha; obtain ⟨dV, hVb, -⟩ := id hb; obtain ⟨dI, hIb, -⟩ := id hc
    let d := max dU (max dV dI)
    have h1 : FiniteHomologyVanishingAbove ↥U' d := (hUb.mono (by omega)).of_homeomorph eU.symm
    have h2 : FiniteHomologyVanishingAbove ↥V' d := (hVb.mono (by omega)).of_homeomorph eV.symm
    have h3 : FiniteHomologyVanishingAbove ↥(U' ∩ V') d := (hIb.mono (by omega)).of_homeomorph eI.symm
    obtain ⟨hXb, hχ⟩ := truncatedAlternatingRankSum_openCover_succ hU' hV' hUV' h1 h2 h3
    refine ⟨d + 1, hXb, ?_⟩
    rw [hχ, truncatedAlternatingRankSum_congr_homeomorph eU, truncatedAlternatingRankSum_congr_homeomorph eV, truncatedAlternatingRankSum_congr_homeomorph eI,
      truncatedAlternatingRankSum_eq_of_hasAlternatingRankSum ha (hUb.mono (by omega)), truncatedAlternatingRankSum_eq_of_hasAlternatingRankSum hb (hVb.mono (by omega)), truncatedAlternatingRankSum_eq_of_hasAlternatingRankSum hc (hIb.mono (by omega))]
  · obtain ⟨h1, h2⟩ := F1 dX dI hX (hI.of_homeomorph eI.symm)
    exact ⟨⟨_, h1.of_homeomorph eU⟩, ⟨_, h2.of_homeomorph eV⟩⟩
  · exact ⟨_, (F2 dX dU dV hX (hUb.of_homeomorph eU.symm) (hVb.of_homeomorph eV.symm)).of_homeomorph eI⟩

instance instFactAlternatingRankSumOpenUnionFormula : Fact AlternatingRankSumOpenUnionFormula := ⟨alternatingRankSumOpenUnionFormula_holds⟩

end FourManifoldQuotient
