import ClassicalDifferentialTopology.ClassicalTopology.CoveringSpace.DeckTransformation
import ClassicalDifferentialTopology.ClassicalTopology.CoveringSpace.FundamentalGroupProduct
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section

open Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace

variable {F : Type*} [TopologicalSpace F] (φ : F ≃ₜ F)

def deckGenerator : Equiv.Perm (F × ℝ) where
  toFun p := (φ.symm p.1, p.2 + 1)
  invFun p := (φ p.1, p.2 - 1)
  left_inv p := by simp
  right_inv p := by simp

@[simp] lemma deckGenerator_apply (p : F × ℝ) : deckGenerator φ p = (φ.symm p.1, p.2 + 1) := rfl
@[simp] lemma deckGenerator_symm_apply (p : F × ℝ) : (deckGenerator φ).symm p = (φ p.1, p.2 - 1) := rfl

lemma continuous_deckGenerator : Continuous (deckGenerator φ) := by
  change Continuous fun p : F × ℝ => (φ.symm p.1, p.2 + 1); fun_prop

lemma continuous_deckGenerator_symm : Continuous (deckGenerator φ).symm := by
  change Continuous fun p : F × ℝ => (φ p.1, p.2 - 1); fun_prop

lemma continuous_deckGenerator_pow : ∀ n : ℕ, Continuous ⇑(deckGenerator φ ^ n)
  | 0 => by simpa using continuous_id
  | n + 1 => by
    rw [pow_succ, Equiv.Perm.coe_mul]
    exact (continuous_deckGenerator_pow n).comp (continuous_deckGenerator φ)

lemma continuous_deckGenerator_inv_pow : ∀ n : ℕ, Continuous ⇑((deckGenerator φ)⁻¹ ^ n)
  | 0 => by simpa using continuous_id
  | n + 1 => by
    rw [pow_succ, Equiv.Perm.coe_mul]
    exact (continuous_deckGenerator_inv_pow n).comp (continuous_deckGenerator_symm φ)

lemma continuous_deckGenerator_zpow (n : ℤ) : Continuous ⇑(deckGenerator φ ^ n) := by
  cases n with
  | ofNat n => simpa using continuous_deckGenerator_pow φ n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact continuous_deckGenerator_inv_pow φ (n + 1)

lemma deckGenerator_pow_apply_snd : ∀ (n : ℕ) (p : F × ℝ), ((deckGenerator φ ^ n) p).2 = p.2 + n
  | 0, p => by simp
  | n + 1, p => by
    rw [pow_succ, Equiv.Perm.coe_mul, Function.comp_apply, deckGenerator_pow_apply_snd n]
    simp; ring

lemma deckGenerator_inv_pow_apply_snd : ∀ (n : ℕ) (p : F × ℝ), (((deckGenerator φ)⁻¹ ^ n) p).2 = p.2 - n
  | 0, p => by simp
  | n + 1, p => by
    rw [pow_succ, Equiv.Perm.coe_mul, Function.comp_apply, deckGenerator_inv_pow_apply_snd n]
    simp; ring

lemma deckGenerator_zpow_apply_snd (n : ℤ) (p : F × ℝ) : ((deckGenerator φ ^ n) p).2 = p.2 + n := by
  cases n with
  | ofNat n => simpa using deckGenerator_pow_apply_snd φ n p
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, deckGenerator_inv_pow_apply_snd]
    simp [Int.negSucc_eq]; ring

def ProductCoveringSpace (φ : F ≃ₜ F) : Type _ := F × ℝ

def toCover (p : F × ℝ) : ProductCoveringSpace φ := p

@[simp] lemma coe_toCover (p : F × ℝ) : (toCover φ p : F × ℝ) = p := rfl

instance instTopologicalSpaceMappingTorusCover : TopologicalSpace (ProductCoveringSpace φ) :=
  inferInstanceAs (TopologicalSpace (F × ℝ))

instance instAddActionIntMappingTorusCover : AddAction ℤ (ProductCoveringSpace φ) where
  vadd n p := (deckGenerator φ ^ n) p
  zero_vadd p := by change (deckGenerator φ ^ (0 : ℤ)) p = p; rw [zpow_zero]; rfl
  add_vadd m n p := by
    change (deckGenerator φ ^ (m + n)) p = (deckGenerator φ ^ m) ((deckGenerator φ ^ n) p)
    rw [zpow_add]; rfl

lemma vadd_eq_deckGenerator_zpow_apply (n : ℤ) (p : ProductCoveringSpace φ) : n +ᵥ p = (deckGenerator φ ^ n) p := rfl

@[simp] lemma one_vadd_toCover (x : F) (t : ℝ) : (1 : ℤ) +ᵥ toCover φ (x, t) = toCover φ (φ.symm x, t + 1) := by
  rw [vadd_eq_deckGenerator_zpow_apply, zpow_one]; rfl

@[simp] lemma neg_one_vadd_toCover (x : F) (t : ℝ) :
    (-1 : ℤ) +ᵥ toCover φ (x, t) = toCover φ (φ x, t - 1) := by
  rw [vadd_eq_deckGenerator_zpow_apply, zpow_neg, zpow_one]; rfl

lemma coe_vadd_snd (n : ℤ) (p : ProductCoveringSpace φ) : (n +ᵥ p : F × ℝ).2 = (p : F × ℝ).2 + n :=
  deckGenerator_zpow_apply_snd φ n p

instance instContinuousConstVAddIntMappingTorusCover : ContinuousConstVAdd ℤ (ProductCoveringSpace φ) :=
  ⟨fun n => continuous_deckGenerator_zpow φ n⟩

def TwistedProductQuotient (φ : F ≃ₜ F) : Type _ := Quotient (AddAction.orbitRel ℤ (ProductCoveringSpace φ))

instance instTopologicalSpaceMappingTorus : TopologicalSpace (TwistedProductQuotient φ) :=
  inferInstanceAs (TopologicalSpace (Quotient _))

def TwistedProductQuotient.mk (p : ProductCoveringSpace φ) : TwistedProductQuotient φ := Quotient.mk _ p

lemma TwistedProductQuotient.continuous_mk : Continuous (TwistedProductQuotient.mk φ) := continuous_quotient_mk'

lemma TwistedProductQuotient.mk_eq_mk_iff {p q : ProductCoveringSpace φ} :
    TwistedProductQuotient.mk φ p = TwistedProductQuotient.mk φ q ↔ ∃ n : ℤ, n +ᵥ q = p :=
  Quotient.eq''.trans AddAction.orbitRel_apply

lemma TwistedProductQuotient.mk_toCover_apply_sub_one (x : F) (t : ℝ) :
    TwistedProductQuotient.mk φ (toCover φ (φ x, t - 1)) = TwistedProductQuotient.mk φ (toCover φ (x, t)) :=
  (TwistedProductQuotient.mk_eq_mk_iff φ).mpr ⟨-1, neg_one_vadd_toCover φ x t⟩

theorem TwistedProductQuotient.isAddQuotientCoveringMap_mk :
    IsAddQuotientCoveringMap (TwistedProductQuotient.mk φ : ProductCoveringSpace φ → TwistedProductQuotient φ) ℤ where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_vadd := ContinuousConstVAdd.continuous_const_vadd
  apply_eq_iff_mem_orbit := TwistedProductQuotient.mk_eq_mk_iff φ
  disjoint e := by
    refine ⟨{p : ProductCoveringSpace φ | (p : F × ℝ).2 ∈ Set.Ioo ((e : F × ℝ).2 - 2⁻¹) ((e : F × ℝ).2 + 2⁻¹)}, ?_, ?_⟩
    · exact (isOpen_Ioo.preimage (continuous_snd : Continuous fun p : F × ℝ => p.2)).mem_nhds
        (by constructor <;> norm_num)
    · rintro n ⟨p, ⟨q, hq, rfl⟩, hp⟩
      simp only [Set.mem_setOf_eq, Set.mem_Ioo, coe_vadd_snd] at hq hp
      have h1 : ((n : ℤ) : ℝ) < 1 := by linarith [hq.1, hp.2]
      have h2 : (-1 : ℝ) < n := by linarith [hq.2, hp.1]
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : -1 < n := by exact_mod_cast h2
      omega

section

variable (x₀ : F) (hx : φ x₀ = x₀)

def fibreInclusion (c : ℝ) : C(F, TwistedProductQuotient φ) :=
  ⟨fun x => TwistedProductQuotient.mk φ (toCover φ (x, c)), (TwistedProductQuotient.continuous_mk φ).comp (by
    change Continuous fun x : F => ((x, c) : F × ℝ); fun_prop)⟩

@[simp] lemma fibreInclusion_apply (c : ℝ) (x : F) :
    fibreInclusion φ c x = TwistedProductQuotient.mk φ (toCover φ (x, c)) := rfl

lemma fibreInclusion_one_apply (x : F) : fibreInclusion φ 1 x = fibreInclusion φ 0 (φ x) := by
  simp only [fibreInclusion_apply]
  rw [← TwistedProductQuotient.mk_toCover_apply_sub_one φ x 1, sub_self]

def fibreInclusionHomotopy : ContinuousMap.Homotopy (fibreInclusion φ 0) (fibreInclusion φ 1) where
  toFun p := TwistedProductQuotient.mk φ (toCover φ (p.2, (p.1 : ℝ)))
  continuous_toFun := (TwistedProductQuotient.continuous_mk φ).comp (by
    change Continuous fun p : unitInterval × F => ((p.2, (p.1 : ℝ)) : F × ℝ); fun_prop)
  map_zero_left x := rfl
  map_one_left x := rfl

def basePoint : TwistedProductQuotient φ := fibreInclusion φ 0 x₀

include hx in
lemma fibreInclusion_one_eq_basePoint : fibreInclusion φ 1 x₀ = basePoint φ x₀ := by
  rw [fibreInclusion_one_apply, hx]; rfl

def baseLoop : Path (basePoint φ x₀) (basePoint φ x₀) :=
  ((fibreInclusionHomotopy φ).evalAt x₀).cast rfl (fibreInclusion_one_eq_basePoint φ x₀ hx).symm

lemma baseLoop_apply (t : unitInterval) :
    baseLoop φ x₀ hx t = TwistedProductQuotient.mk φ (toCover φ (x₀, (t : ℝ))) := rfl

include hx in
lemma symm_apply_basepoint_eq : φ.symm x₀ = x₀ := by
  nth_rewrite 1 [← hx]; exact φ.symm_apply_apply x₀

def fundamentalGroupMulEquiv : FundamentalGroup F x₀ ≃* FundamentalGroup F x₀ :=
  MonoidHom.toMulEquiv (FundamentalGroup.mapOfEq (φ : C(F, F)) hx)
    (FundamentalGroup.mapOfEq (φ.symm : C(F, F)) (symm_apply_basepoint_eq φ x₀ hx))
    (by
      ext p
      induction p using Path.Homotopic.Quotient.ind with | mk γ =>
      rw [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
      change _ = Path.Homotopic.Quotient.mk γ
      simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      congr 1; ext t; simp)
    (by
      ext p
      induction p using Path.Homotopic.Quotient.ind with | mk γ =>
      rw [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
      change _ = Path.Homotopic.Quotient.mk γ
      simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      congr 1; ext t; simp)

end

end ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace
