import FourManifoldQuotient.RankSumHomology.SimplexLiftsThroughCover
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

open CategoryTheory Simplicial Opposite
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SingularSimplex ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace FourManifoldQuotient
namespace DoubleCoverTransfer

section
variable (X : Type) [TopologicalSpace X]

abbrev ModTwoChain (n : ℕ) : Type := Simplex (topCatObj X) n →₀ ZMod 2

noncomputable def modTwoBoundary (n : ℕ) : ModTwoChain X (n + 1) →ₗ[ℤ] ModTwoChain X n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    Finsupp.lmapDomain (ZMod 2) ℤ ((TopCat.toSSet.obj (topCatObj X)).δ i)

noncomputable def reduceModTwo (n : ℕ) : Chain (topCatObj X) n →ₗ[ℤ] ModTwoChain X n :=
  Finsupp.mapRange.linearMap (Int.castAddHom (ZMod 2)).toIntLinearMap

theorem reduceModTwo_single {n : ℕ} (σ : Simplex (topCatObj X) n) (k : ℤ) :
    reduceModTwo X n (Finsupp.single σ k) = Finsupp.single σ (k : ZMod 2) := by
  simp [reduceModTwo]

theorem modTwoBoundary_single {n : ℕ} (σ : Simplex (topCatObj X) (n + 1)) (a : ZMod 2) :
    modTwoBoundary X n (Finsupp.single σ a) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single ((TopCat.toSSet.obj (topCatObj X)).δ i σ) a := by
  simp [modTwoBoundary, LinearMap.sum_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem reduceModTwo_surjective (n : ℕ) : Function.Surjective (reduceModTwo X n) := by
  intro c
  refine ⟨Finsupp.mapRange (fun a : ZMod 2 => (a.val : ℤ)) (by simp) c, ?_⟩
  ext i; simp [reduceModTwo]

theorem reduceModTwo_comp_boundary (n : ℕ) : reduceModTwo X n ∘ₗ boundary (topCatObj X) n = modTwoBoundary X n ∘ₗ reduceModTwo X (n + 1) := by
  apply Finsupp.lhom_ext
  intro σ k
  simp only [LinearMap.coe_comp, Function.comp_apply, boundary_single, reduceModTwo_single, modTwoBoundary_single, map_sum,
    map_zsmul]

theorem modTwoBoundary_comp_modTwoBoundary (n : ℕ) : modTwoBoundary X n ∘ₗ modTwoBoundary X (n + 1) = 0 := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨c, rfl⟩ := reduceModTwo_surjective X (n + 2) c
  have h1 := congrArg (fun f => f c) (reduceModTwo_comp_boundary X (n + 1))
  have h2 := congrArg (fun f => f (boundary (topCatObj X) (n + 1) c)) (reduceModTwo_comp_boundary X n)
  simp only [LinearMap.coe_comp, Function.comp_apply] at h1 h2
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply]
  rw [← h1, ← h2]
  have := congrArg (fun f => f c) (boundary_comp_boundary (X := topCatObj X) n)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply] at this
  rw [this, map_zero]

theorem reduceModTwo_add_self {n : ℕ} (c : Chain (topCatObj X) n) : reduceModTwo X n (c + c) = 0 := by
  ext σ
  simp only [reduceModTwo, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Finsupp.add_apply,
    Finsupp.coe_zero, Pi.zero_apply]
  simp only [AddMonoidHom.coe_toIntLinearMap, Int.coe_castAddHom, Int.cast_add]
  exact CharTwo.add_self_eq_zero _

theorem exists_add_self_eq_of_reduceModTwo_eq_zero {n : ℕ} (c : Chain (topCatObj X) n) (h : reduceModTwo X n c = 0) : ∃ d, d + d = c := by
  refine ⟨Finsupp.mapRange (fun a : ℤ => a / 2) (by simp) c, ?_⟩
  ext σ
  have hi : ((c σ : ℤ) : ZMod 2) = 0 := by
    have := congrArg (fun x => x σ) h
    simpa [reduceModTwo] using this
  have h2 : (2 : ℤ) ∣ c σ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hi
  simp only [Finsupp.add_apply, Finsupp.mapRange_apply]
  omega

noncomputable def modTwoChainComplex : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℤ (ModTwoChain X n)) (fun n => ModuleCat.ofHom (modTwoBoundary X n))
    (fun n => by ext : 1; exact modTwoBoundary_comp_modTwoBoundary X n)

@[simp] lemma modTwoChainComplex_d (n : ℕ) : (modTwoChainComplex X).d (n + 1) n = ModuleCat.ofHom (modTwoBoundary X n) := by
  simp [modTwoChainComplex]

noncomputable abbrev twoMulChainMap : finsuppChainComplex X ⟶ finsuppChainComplex X := 𝟙 _ + 𝟙 _

noncomputable def reduceModTwoChainMap : finsuppChainComplex X ⟶ modTwoChainComplex X :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (reduceModTwo X n)) (fun n => by
    rw [finsuppChainComplex_d, modTwoChainComplex_d]; ext1; exact (reduceModTwo_comp_boundary X n).symm)

noncomputable def reduceModTwoShortComplex : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  ShortComplex.mk (twoMulChainMap X) (reduceModTwoChainMap X) (by
    ext n : 1
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
    exact reduceModTwo_add_self X c)

theorem reduceModTwoShortComplex_f_apply (n : ℕ) (c : Chain (topCatObj X) n) : ((reduceModTwoShortComplex X).f.f n).hom c = c + c := by
  simp [reduceModTwoShortComplex]; rfl

theorem reduceModTwoShortComplex_g_apply (n : ℕ) (c : Chain (topCatObj X) n) : ((reduceModTwoShortComplex X).g.f n).hom c = reduceModTwo X n c := rfl

theorem reduceModTwoShortComplex_eval_shortExact (n : ℕ) :
    ((reduceModTwoShortComplex X).map (HomologicalComplex.eval _ _ n)).ShortExact := by
  have hf : ∀ c : Chain (topCatObj X) n, (((reduceModTwoShortComplex X).map (HomologicalComplex.eval _ _ n)).f).hom c = c + c :=
    reduceModTwoShortComplex_f_apply X n
  have hg : ∀ c : Chain (topCatObj X) n, (((reduceModTwoShortComplex X).map (HomologicalComplex.eval _ _ n)).g).hom c = reduceModTwo X n c :=
    fun _ => rfl
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    ext c
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨d, rfl⟩
      exact (hg _).trans ((congrArg (reduceModTwo X n) (hf d)).trans (reduceModTwo_add_self X d))
    · intro h
      obtain ⟨d, hd⟩ := exists_add_self_eq_of_reduceModTwo_eq_zero X c h
      exact ⟨d, by rw [hf]; exact hd⟩
  · rw [ModuleCat.mono_iff_injective]
    intro (c : Chain (topCatObj X) n) (c' : Chain (topCatObj X) n) h
    have h' : (c + c : Chain (topCatObj X) n) = c' + c' := (hf c).symm.trans (h.trans (hf c'))
    refine Finsupp.ext fun σ => ?_
    have := congrArg (fun x => x σ) h'
    simp only [Finsupp.add_apply] at this
    omega
  · rw [ModuleCat.epi_iff_surjective]
    intro c
    obtain ⟨d, hd⟩ := reduceModTwo_surjective X n c
    exact ⟨d, hd⟩

theorem reduceModTwoShortComplex_shortExact : (reduceModTwoShortComplex X).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ (reduceModTwoShortComplex_eval_shortExact X)

end

end DoubleCoverTransfer
end FourManifoldQuotient
