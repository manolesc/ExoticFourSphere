import Mathlib.RingTheory.Length
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Isomorphisms
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.ExactSequenceRank

namespace FourManifoldQuotient
namespace DoubleCoverTransfer
open Module LinearMap

noncomputable def intLength (M : Type) [AddCommGroup M] : ℕ∞ := @Module.length ℤ M _ _ (AddCommGroup.toIntModule M)

theorem moduleLength_eq_intLength (M : Type) [AddCommGroup M] (inst : Module ℤ M) :
    @Module.length ℤ M _ _ inst = intLength M := by
  unfold intLength; congr 1; exact Subsingleton.elim _ _

section
attribute [-instance] AddCommGroup.toIntModule

noncomputable def intLengthToInt (M : Type) [AddCommGroup M] : ℤ := ((intLength M).toNat : ℤ)

def HasFiniteIntLength (M : Type) [AddCommGroup M] : Prop := intLength M ≠ ⊤

variable {M N P : Type} [AddCommGroup M] {iM : Module ℤ M} [AddCommGroup N] {iN : Module ℤ N}
  [AddCommGroup P] {iP : Module ℤ P}

theorem intLength_congr (e : M ≃ₗ[ℤ] N) : intLength M = intLength N := by
  rw [← moduleLength_eq_intLength M iM, ← moduleLength_eq_intLength N iN, e.length_eq]

theorem intLengthToInt_congr (e : M ≃ₗ[ℤ] N) : intLengthToInt M = intLengthToInt N := by unfold intLengthToInt; rw [intLength_congr e]

theorem hasFiniteIntLength_congr (e : M ≃ₗ[ℤ] N) : HasFiniteIntLength M ↔ HasFiniteIntLength N := by unfold HasFiniteIntLength; rw [intLength_congr e]

theorem intLengthToInt_nonneg : 0 ≤ intLengthToInt M := by unfold intLengthToInt; positivity

theorem hasFiniteIntLength_and_intLengthToInt_add_of_exact (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] P) (hf : Function.Injective f)
    (hg : Function.Surjective g) (H : Function.Exact f g) :
    (HasFiniteIntLength N ↔ HasFiniteIntLength M ∧ HasFiniteIntLength P) ∧ (HasFiniteIntLength N → intLengthToInt N = intLengthToInt M + intLengthToInt P) := by
  have h := Module.length_eq_add_of_exact f g hf hg H
  rw [moduleLength_eq_intLength, moduleLength_eq_intLength, moduleLength_eq_intLength] at h
  unfold HasFiniteIntLength intLengthToInt
  rw [h]
  refine ⟨⟨fun hN => ⟨fun h' => hN (by rw [h', top_add]), fun h' => hN (by rw [h', add_top])⟩,
    fun ⟨hM, hP⟩ => WithTop.add_ne_top.2 ⟨hM, hP⟩⟩, fun hN => ?_⟩
  have hM : intLength M ≠ ⊤ := fun h' => hN (by rw [h', top_add])
  have hP : intLength P ≠ ⊤ := fun h' => hN (by rw [h', add_top])
  rw [ENat.toNat_add hM hP]; push_cast; rfl

theorem hasFiniteIntLength_and_intLengthToInt_submodule_quotient (S : Submodule ℤ M) :
    (HasFiniteIntLength M ↔ HasFiniteIntLength S ∧ HasFiniteIntLength (M ⧸ S)) ∧ (HasFiniteIntLength M → intLengthToInt M = intLengthToInt S + intLengthToInt (M ⧸ S)) :=
  hasFiniteIntLength_and_intLengthToInt_add_of_exact S.subtype S.mkQ (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ S)

theorem hasFiniteIntLength_and_intLengthToInt_ker_range (f : M →ₗ[ℤ] N) :
    (HasFiniteIntLength M ↔ HasFiniteIntLength (ker f) ∧ HasFiniteIntLength (range f)) ∧ (HasFiniteIntLength M → intLengthToInt M = intLengthToInt (ker f) + intLengthToInt (range f)) := by
  have h := hasFiniteIntLength_and_intLengthToInt_submodule_quotient (ker f)
  rw [hasFiniteIntLength_congr f.quotKerEquivRange, intLengthToInt_congr f.quotKerEquivRange] at h
  exact h

theorem intLengthToInt_ker_eq_intLengthToInt_coker (f : M →ₗ[ℤ] M) (hM : HasFiniteIntLength M) :
    HasFiniteIntLength (ker f) ∧ HasFiniteIntLength (M ⧸ range f) ∧ intLengthToInt (ker f) = intLengthToInt (M ⧸ range f) := by
  have h1 := hasFiniteIntLength_and_intLengthToInt_ker_range f
  have h2 := hasFiniteIntLength_and_intLengthToInt_submodule_quotient (range f)
  refine ⟨(h1.1.1 hM).1, (h2.1.1 hM).2, ?_⟩
  have := h1.2 hM; have := h2.2 hM
  linarith

abbrev mulTwo (M : Type) [AddCommGroup M] [iM : Module ℤ M] : M →ₗ[ℤ] M := (2 : ℤ) • LinearMap.id

theorem hasFiniteIntLength_of_finite (M : Type) [AddCommGroup M] [Finite M] : HasFiniteIntLength M := by
  letI := AddCommGroup.toIntModule M
  have : IsArtinian ℤ M := isArtinian_of_finite
  unfold HasFiniteIntLength; rw [← moduleLength_eq_intLength M ‹_›]
  exact Module.length_ne_top

theorem intLength_zmod_two : intLength (ZMod 2) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← moduleLength_eq_intLength _ inferInstance,
    Module.length_eq_of_surjective (S := ℤ) (R := ZMod 2) (M := ZMod 2) (ZMod.intCast_surjective)]
  exact Module.length_eq_one (ZMod 2) (ZMod 2)

theorem intLength_quotient_mulTwo_finsupp_eq (r : ℕ) :
    HasFiniteIntLength ((Fin r →₀ ℤ) ⧸ range (mulTwo (Fin r →₀ ℤ))) ∧ intLengthToInt ((Fin r →₀ ℤ) ⧸ range (mulTwo (Fin r →₀ ℤ))) = r := by
  let red : (Fin r →₀ ℤ) →ₗ[ℤ] (Fin r →₀ ZMod 2) :=
    Finsupp.mapRange.linearMap (Int.castAddHom (ZMod 2)).toIntLinearMap
  have hs : Function.Surjective red := by
    intro c
    refine ⟨Finsupp.mapRange (fun a : ZMod 2 => (a.val : ℤ)) (by simp) c, ?_⟩
    ext i; simp [red]
  have hk : ker red = range (mulTwo (Fin r →₀ ℤ)) := by
    ext c
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h
      refine ⟨Finsupp.mapRange (fun a : ℤ => a / 2) (by simp) c, ?_⟩
      ext i
      have hi : ((c i : ℤ) : ZMod 2) = 0 := by
        have := congrArg (fun x => x i) h
        simpa [red] using this
      have h2 : (2 : ℤ) ∣ c i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hi
      simp [Int.mul_ediv_cancel' h2]
    · rintro ⟨d, rfl⟩
      ext i
      simp [red]
      left; rfl
  have e := (Submodule.quotEquivOfEq _ _ hk.symm).trans (LinearMap.quotKerEquivOfSurjective red hs)
  rw [hasFiniteIntLength_congr e, intLengthToInt_congr e]
  have hl : intLength (Fin r →₀ ZMod 2) = r := by
    rw [← moduleLength_eq_intLength _ inferInstance, Module.length_finsupp, moduleLength_eq_intLength, intLength_zmod_two]
    simp
  unfold HasFiniteIntLength intLengthToInt; rw [hl]; simp

theorem intLength_quotient_mulTwo_congr (e : M ≃ₗ[ℤ] N) :
    (HasFiniteIntLength (M ⧸ range (mulTwo M)) ↔ HasFiniteIntLength (N ⧸ range (mulTwo N))) ∧ intLengthToInt (M ⧸ range (mulTwo M)) = intLengthToInt (N ⧸ range (mulTwo N)) := by
  have e' := Submodule.Quotient.equiv (range (mulTwo M)) (range (mulTwo N)) e (by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨e y, by simp⟩
    · rintro ⟨y, rfl⟩; exact ⟨_, ⟨e.symm y, rfl⟩, by simp⟩)
  exact ⟨hasFiniteIntLength_congr e', intLengthToInt_congr e'⟩

theorem intLength_quotient_mulTwo_eq_finrank_add_ker (H : Type) [AddCommGroup H] [iH : Module ℤ H] [Module.Finite ℤ H] :
    HasFiniteIntLength (ker (mulTwo H)) ∧ HasFiniteIntLength (H ⧸ range (mulTwo H)) ∧
      intLengthToInt (H ⧸ range (mulTwo H)) = (finrank ℤ H : ℤ) + intLengthToInt (ker (mulTwo H)) := by
  classical
  obtain rfl : iH = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  letI : Module ℤ H := AddCommGroup.toIntModule H
  set T := Submodule.torsion ℤ H with hTdef
  have hTtors : Module.IsTorsion ℤ T := Submodule.torsion_isTorsion
  have hTfin : Finite T := Module.finite_of_fg_torsion T hTtors
  have hT : HasFiniteIntLength T := hasFiniteIntLength_of_finite T
  have two_mem : (2 : ℤ) ∈ nonZeroDivisors ℤ := mem_nonZeroDivisors_of_ne_zero two_ne_zero
  have hker : ∀ x : H, x ∈ ker (mulTwo H) → x ∈ T := fun x hx => by
    have h2 := LinearMap.mem_ker.1 hx
    simp only [mulTwo, LinearMap.smul_apply, LinearMap.id_apply] at h2
    exact (Submodule.mem_torsion_iff x).2 ⟨⟨2, two_mem⟩, by rw [Submonoid.smul_def]; exact h2⟩
  have e1 : ker (mulTwo T) ≃ₗ[ℤ] ker (mulTwo H) := by
    have hinj : Function.Injective (T.subtype ∘ₗ (ker (mulTwo T)).subtype) :=
      (Submodule.subtype_injective _).comp (Submodule.subtype_injective _)
    refine (LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ ?_)
    ext x
    simp only [LinearMap.mem_range, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨⟨y, hy⟩, hy2⟩, rfl⟩
      have := congrArg Subtype.val (LinearMap.mem_ker.1 hy2)
      simpa using this
    · intro hx
      refine ⟨⟨⟨x, hker x (LinearMap.mem_ker.2 hx)⟩, LinearMap.mem_ker.2 ?_⟩, rfl⟩
      ext; simpa using hx
  have hkc := intLengthToInt_ker_eq_intLengthToInt_coker (mulTwo T) hT
  set S := range (mulTwo H)
  let g : T →ₗ[ℤ] H ⧸ S := S.mkQ ∘ₗ T.subtype
  have hkg : ker g = range (mulTwo T) := by
    ext t
    rw [LinearMap.mem_ker]
    change S.mkQ (t : H) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    simp only [S, LinearMap.mem_range]
    constructor
    · rintro ⟨h, hh⟩
      have hh' := hh
      simp only [mulTwo, LinearMap.smul_apply, LinearMap.id_apply] at hh'
      have hhT : h ∈ T := by
        obtain ⟨⟨a, ha⟩, hat⟩ := (Submodule.mem_torsion_iff (t : H)).1 t.2
        rw [Submonoid.smul_def] at hat
        refine (Submodule.mem_torsion_iff h).2 ⟨⟨a * 2, Submonoid.mul_mem _ ha two_mem⟩, ?_⟩
        rw [Submonoid.smul_def]
        change (a * 2) • h = 0
        rw [mul_smul, hh']; exact hat
      refine ⟨⟨h, hhT⟩, ?_⟩
      ext; exact hh
    · rintro ⟨s, rfl⟩
      exact ⟨s, rfl⟩
  have hrg := hasFiniteIntLength_and_intLengthToInt_ker_range g
  rw [hkg] at hrg
  have hsq := hasFiniteIntLength_and_intLengthToInt_submodule_quotient (range (mulTwo T))
  have hg1 : HasFiniteIntLength (range g) ∧ intLengthToInt (range g) = intLengthToInt (ker (mulTwo H)) := by
    refine ⟨(hrg.1.1 hT).2, ?_⟩
    have := hrg.2 hT; have := hsq.2 hT
    rw [← intLengthToInt_congr e1]; linarith [hkc.2.2]
  have hrgT : range g = T.map S.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hmap : S.map T.mkQ = range (mulTwo (H ⧸ T)) := by
    symm
    calc range (mulTwo (H ⧸ T)) = range (mulTwo (H ⧸ T) ∘ₗ T.mkQ) :=
          (LinearMap.range_comp_of_range_eq_top _ (Submodule.range_mkQ T)).symm
      _ = range (T.mkQ ∘ₗ mulTwo H) := by congr 1
      _ = S.map T.mkQ := LinearMap.range_comp _ _
  have e2 : ((H ⧸ S) ⧸ LinearMap.range g) ≃ₗ[ℤ] ((H ⧸ T) ⧸ range (mulTwo (H ⧸ T))) := by
    refine (Submodule.quotEquivOfEq _ _ hrgT).trans
      ((Submodule.quotientQuotientEquivQuotientSup S T).trans
        ((Submodule.quotEquivOfEq _ _ (sup_comm S T)).trans
          ((Submodule.quotientQuotientEquivQuotientSup T S).symm.trans
            (Submodule.quotEquivOfEq _ _ hmap))))
  have hF := intLength_quotient_mulTwo_congr (Module.finBasis ℤ (H ⧸ T)).repr
  have hF2 := intLength_quotient_mulTwo_finsupp_eq (finrank ℤ (H ⧸ T))
  have hrank : finrank ℤ H = finrank ℤ (H ⧸ T) := by
    have h := ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.ExactSequenceRank.finrank_range_add_finrank_ker T.mkQ
    rw [Submodule.range_mkQ, Submodule.ker_mkQ, finrank_top] at h
    have h0 : finrank ℤ T = 0 := (Module.finrank_eq_zero_iff_isTorsion).2 hTtors
    omega
  have hQ := hasFiniteIntLength_and_intLengthToInt_submodule_quotient (range g)
  have hq2 : HasFiniteIntLength ((H ⧸ S) ⧸ LinearMap.range g) ∧ intLengthToInt ((H ⧸ S) ⧸ LinearMap.range g) = finrank ℤ H := by
    rw [hasFiniteIntLength_congr e2, intLengthToInt_congr e2, hF.1, hF.2, hrank]; exact hF2
  have hQfl : HasFiniteIntLength (H ⧸ S) := hQ.1.2 ⟨hg1.1, hq2.1⟩
  refine ⟨(hasFiniteIntLength_congr e1).1 hkc.1, hQfl, ?_⟩
  rw [hQ.2 hQfl, hg1.2, hq2.2]; ring

end
end DoubleCoverTransfer
end FourManifoldQuotient
