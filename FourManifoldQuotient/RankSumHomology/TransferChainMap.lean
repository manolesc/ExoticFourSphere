import FourManifoldQuotient.RankSumHomology.ModTwoReductionChains

open CategoryTheory Simplicial Opposite
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SingularSimplex ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace FourManifoldQuotient
namespace DoubleCoverTransfer

variable {Y B : Type} [TopologicalSpace Y] [TopologicalSpace B] {p : Y → B}
  (hp : IsCoveringMap p) (hfib : ∀ b, (p ⁻¹' {b}).ncard = 2)

noncomputable def transferChains (n : ℕ) : ModTwoChain B n →ₗ[ℤ] ModTwoChain Y n :=
  Finsupp.lsum ℤ (fun σ => ∑ s ∈ simplexFiberFinset hp hfib σ, Finsupp.lsingle (R := ℤ) s)

noncomputable def projectChains (n : ℕ) : ModTwoChain Y n →ₗ[ℤ] ModTwoChain B n :=
  Finsupp.lmapDomain (ZMod 2) ℤ (mapSimplex hp (n := n))

theorem transferChains_single {n : ℕ} (σ : Simplex (topCatObj B) n) (a : ZMod 2) :
    transferChains hp hfib n (Finsupp.single σ a) = ∑ s ∈ simplexFiberFinset hp hfib σ, Finsupp.single s a := by
  simp [transferChains]

theorem projectChains_single {n : ℕ} (s : Simplex (topCatObj Y) n) (a : ZMod 2) :
    projectChains hp n (Finsupp.single s a) = Finsupp.single (mapSimplex hp s) a := by
  simp [projectChains, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem transferChains_apply {n : ℕ} (c : ModTwoChain B n) (s : Simplex (topCatObj Y) n) : transferChains hp hfib n c s = c (mapSimplex hp s) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single σ a =>
    rw [transferChains_single, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    by_cases h : mapSimplex hp s = σ
    · simp [h, mem_simplexFiberFinset]
    · simp [h, Ne.symm h, mem_simplexFiberFinset]

theorem projectChains_apply {n : ℕ} (c : ModTwoChain Y n) (σ : Simplex (topCatObj B) n) :
    projectChains hp n c σ = ∑ s ∈ simplexFiberFinset hp hfib σ, c s := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb, Finset.sum_add_distrib]
  | single s a =>
    rw [projectChains_single]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq]
    by_cases h : mapSimplex hp s = σ
    · simp [h, mem_simplexFiberFinset]
    · simp [h, mem_simplexFiberFinset]

theorem modTwoBoundary_comp_transferChains (n : ℕ) : modTwoBoundary Y n ∘ₗ transferChains hp hfib (n + 1) = transferChains hp hfib n ∘ₗ modTwoBoundary B n := by
  apply Finsupp.lhom_ext
  intro σ a
  simp only [LinearMap.coe_comp, Function.comp_apply, transferChains_single, map_sum, modTwoBoundary_single, map_zsmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum]
  congr 1
  have hb := bijOn_face_simplexFiberFinset hp hfib i σ
  exact Finset.sum_nbij _ (fun s hs => hb.mapsTo hs) hb.injOn hb.surjOn (fun _ _ => rfl)

theorem modTwoBoundary_comp_projectChains (n : ℕ) : modTwoBoundary B n ∘ₗ projectChains hp (n + 1) = projectChains hp n ∘ₗ modTwoBoundary Y n := by
  apply Finsupp.lhom_ext
  intro s a
  simp only [LinearMap.coe_comp, Function.comp_apply, projectChains_single, modTwoBoundary_single, map_sum, map_zsmul,
    mapSimplex_face]

theorem projectChains_transferChains {n : ℕ} (c : ModTwoChain B n) : projectChains hp n (transferChains hp hfib n c) = 0 := by
  ext σ
  rw [projectChains_apply hp hfib, Finsupp.coe_zero, Pi.zero_apply]
  rw [Finset.sum_congr rfl (fun s hs => by rw [transferChains_apply, (mem_simplexFiberFinset hp hfib σ s).1 hs])]
  rw [Finset.sum_const, card_simplexFiberFinset, two_nsmul]
  exact CharTwo.add_self_eq_zero _

include hfib in
theorem apply_eq_of_projectChains_eq_zero {n : ℕ} (c : ModTwoChain Y n) (hc : projectChains hp n c = 0) {s s' : Simplex (topCatObj Y) n}
    (h : mapSimplex hp s = mapSimplex hp s') : c s = c s' := by
  classical
  by_cases hne : s = s'
  · rw [hne]
  have hsub : ({s, s'} : Finset _) ⊆ simplexFiberFinset hp hfib (mapSimplex hp s) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_simplexFiberFinset]
    rcases hx with rfl | rfl
    · rfl
    · exact h.symm
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_simplexFiberFinset, Finset.card_pair hne])
  have h0 := congrArg (fun x => x (mapSimplex hp s)) hc
  simp only [Finsupp.coe_zero, Pi.zero_apply] at h0
  rw [projectChains_apply hp hfib, ← heq, Finset.sum_pair hne] at h0
  rw [eq_neg_of_add_eq_zero_left h0, ZMod.neg_eq_self_mod_two]

theorem transferChains_injective (n : ℕ) : Function.Injective (transferChains hp hfib n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  ext σ
  obtain ⟨s, rfl⟩ := mapSimplex_surjective hp hfib n σ
  rw [← transferChains_apply hp hfib, hc]; rfl

include hfib in
theorem projectChains_surjective (n : ℕ) : Function.Surjective (projectChains hp n) :=
  Finsupp.mapDomain_surjective (mapSimplex_surjective hp hfib n)

theorem range_transferChains_eq_ker_projectChains (n : ℕ) : LinearMap.range (transferChains hp hfib n) = LinearMap.ker (projectChains hp n) := by
  ext c
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨b, rfl⟩; exact projectChains_transferChains hp hfib b
  · intro hc
    choose ch hch using mapSimplex_surjective hp hfib n
    have hinj : Function.Injective ch := fun σ σ' h => by rw [← hch σ, ← hch σ', h]
    refine ⟨Finsupp.comapDomain ch c hinj.injOn, ?_⟩
    ext s
    rw [transferChains_apply, Finsupp.comapDomain_apply]
    exact apply_eq_of_projectChains_eq_zero hp hfib c hc (hch _)

noncomputable def transferChainMap : modTwoChainComplex B ⟶ modTwoChainComplex Y :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (transferChains hp hfib n)) (fun n => by
    rw [modTwoChainComplex_d, modTwoChainComplex_d]; ext1; exact (modTwoBoundary_comp_transferChains hp hfib n))

noncomputable def projectionChainMap : modTwoChainComplex Y ⟶ modTwoChainComplex B :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (projectChains hp n)) (fun n => by
    rw [modTwoChainComplex_d, modTwoChainComplex_d]; ext1; exact (modTwoBoundary_comp_projectChains hp n))

noncomputable def transferShortComplex : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  ShortComplex.mk (transferChainMap hp hfib) (projectionChainMap hp) (by
    ext n : 1
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
    exact projectChains_transferChains hp hfib c)

theorem transferShortComplex_map_eval_shortExact (n : ℕ) :
    ((transferShortComplex hp hfib).map (HomologicalComplex.eval _ _ n)).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact range_transferChains_eq_ker_projectChains hp hfib n
  · rw [ModuleCat.mono_iff_injective]
    exact transferChains_injective hp hfib n
  · rw [ModuleCat.epi_iff_surjective]
    exact projectChains_surjective hp hfib n

theorem transferShortComplex_shortExact : (transferShortComplex hp hfib).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ (transferShortComplex_map_eval_shortExact hp hfib)

end DoubleCoverTransfer
end FourManifoldQuotient
