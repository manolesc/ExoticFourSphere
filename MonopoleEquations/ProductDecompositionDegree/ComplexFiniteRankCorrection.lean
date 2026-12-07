import MonopoleEquations.ProductDecompositionDegree.OrientedDegreeHomotopyProperties
import MonopoleEquations.ProductDecompositionDegree.ComplexModuleOfComplexStructure
noncomputable section
namespace MonopoleEquations
namespace ComplexStructureModule
open Module

theorem exists_retraction_commute_complexStructure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (J : E →L[ℝ] E)
    (hJ : ∀ x, J (J x) = -x) (N : Submodule ℝ E) [FiniteDimensional ℝ N] (hN : ∀ x ∈ N, J x ∈ N) :
    ∃ q : E →L[ℝ] N, (∀ x : N, q x = x) ∧ ∀ x, q (J x) = ⟨J (q x), hN _ (q x).2⟩ := by
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional N
  let JN : N →ₗ[ℝ] N := (J : E →ₗ[ℝ] E).restrict hN
  let Jc : N →L[ℝ] N := LinearMap.toContinuousLinearMap JN
  have hJc : ∀ y : N, (Jc y : E) = J y := fun y => rfl
  refine ⟨(1 / 2 : ℝ) • (p - Jc ∘L p ∘L J), ?_, ?_⟩
  · intro x
    apply Subtype.ext
    have h1 : p (J x) = ⟨J x, hN _ x.2⟩ := hp ⟨J x, hN _ x.2⟩
    simp only [smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, Submodule.coe_smul, Submodule.coe_sub, hp, h1, hJc, hJ]
    rw [sub_neg_eq_add, ← two_smul ℝ (x : E), smul_smul]; norm_num
  · intro x
    apply Subtype.ext
    simp only [smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, Submodule.coe_smul, Submodule.coe_sub, hJc, hJ, map_neg,
      map_smul, map_sub, Submodule.coe_neg]
    congr 1; abel

end ComplexStructureModule
open ComplexStructureModule Module

theorem exists_complexFiniteRankCorrection : ExistsComplexFiniteRankCorrection := by
  intro E _ _ _ F _ _ _ J J' T hJJ hJJ' hTJ hT hind
  have hJ : ∀ x, J (J x) = -x := fun x => by
    simpa using congrArg (fun A : E →L[ℝ] E => A x) hJJ
  have hJ' : ∀ y, J' (J' y) = -y := fun y => by
    simpa using congrArg (fun A : F →L[ℝ] F => A y) hJJ'
  have hTJx : ∀ x, T (J x) = J' (T x) := fun x => by
    simpa using congrArg (fun A : E →L[ℝ] F => A x) hTJ
  set N : Submodule ℝ E := T.ker with hNdef
  set R : Submodule ℝ F := T.range with hRdef
  haveI : FiniteDimensional ℝ N := hT.finiteDimensional_ker
  haveI : FiniteDimensional ℝ (F ⧸ R) := hT.finiteDimensional_cokernel
  have hN : ∀ x ∈ N, J x ∈ N := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    change T (J x) = 0; rw [hTJx, show T x = 0 from hx, map_zero]
  have hR : R ≤ R.comap (J' : F →ₗ[ℝ] F) := by
    rintro _ ⟨x, rfl⟩; exact ⟨J x, hTJx x⟩
  obtain ⟨q, hq1, hq2⟩ := exists_retraction_commute_complexStructure J hJ N hN
  let JN : N →ₗ[ℝ] N := (J : E →ₗ[ℝ] E).restrict hN
  have hJN : ∀ v, JN (JN v) = -v := fun v => Subtype.ext (hJ v)
  let JQ : (F ⧸ R) →ₗ[ℝ] (F ⧸ R) := R.mapQ R (J' : F →ₗ[ℝ] F) hR
  have hJQ : ∀ y, JQ (JQ y) = -y := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | _ z => simp [JQ, Submodule.mapQ_apply, hJ']
  obtain ⟨s, hs1, hs2⟩ := exists_section_mkQ_commute_complexStructure (J' : F →ₗ[ℝ] F) hJ' R hR
  have hd : finrank ℝ N = finrank ℝ (F ⧸ R) + 2 := by
    have h0 : (finrank ℝ N : ℤ) - finrank ℝ (F ⧸ R) = 2 := hind
    omega
  obtain ⟨k, φ, hk1, hk2, hφ, hk3⟩ := exists_surjective_complexLinear_ker_complexLine JN hJN JQ hJQ hd
  let L : N →ₗ[ℝ] F := s ∘ₗ k
  let K : E →L[ℝ] F := LinearMap.toContinuousLinearMap L ∘L q
  have hK : ∀ x, K x = s (k (q x)) := fun x => rfl
  have hTq : ∀ y : N, T y = 0 := fun y => y.2
  refine ⟨K, (φ : E), ?_, ?_, ?_, ?_, ?_⟩
  · show FiniteDimensional ℝ K.range
    have : K.range ≤ LinearMap.range L := by
      rintro _ ⟨x, rfl⟩; exact ⟨q x, rfl⟩
    exact Submodule.finiteDimensional_of_le this
  · ext x
    simp only [ContinuousLinearMap.comp_apply, hK, hq2]
    show s (k (JN (q x))) = J' (s (k (q x)))
    rw [hk1]; exact hs2 _
  · intro y
    obtain ⟨n, hn⟩ := hk2 (R.mkQ y)
    have hmem : y - s (R.mkQ y) ∈ R := by
      rw [← Submodule.Quotient.mk_eq_zero]
      rw [Submodule.Quotient.mk_sub]
      change R.mkQ y - R.mkQ (s (R.mkQ y)) = 0; rw [hs1, sub_self]
    obtain ⟨e, he0⟩ := hmem
    have he : T e = y - s (R.mkQ y) := he0
    refine ⟨e - q e + n, ?_⟩
    have hqq : q (q e : E) = q e := hq1 (q e)
    have hqn : q (n : E) = n := hq1 n
    simp only [add_apply, hK, map_add, map_sub, hqq, hqn, hTq, sub_self,
      zero_add, sub_zero, hn]
    rw [he]; abel
  · intro h; apply hφ; exact Subtype.ext h
  · intro x
    constructor
    · intro h
      simp only [add_apply, hK] at h
      have h2 : k (q x) = 0 := by
        have := congrArg R.mkQ h
        rw [map_add, hs1, map_zero] at this
        have hTx : R.mkQ (T x) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨x, rfl⟩
        rw [hTx, zero_add] at this; exact this
      rw [h2, map_zero, add_zero] at h
      have hx : x ∈ N := h
      have h3 : q x = ⟨x, hx⟩ := hq1 ⟨x, hx⟩
      rw [h3] at h2
      obtain ⟨a, b, hab⟩ := (hk3 _).1 h2
      exact ⟨a, b, congrArg Subtype.val hab⟩
    · rintro ⟨a, b, rfl⟩
      have hx : a • (φ : E) + b • J φ ∈ N :=
        N.add_mem (N.smul_mem a φ.2) (N.smul_mem b (hN _ φ.2))
      have h3 : q (a • (φ : E) + b • J φ) = a • φ + b • JN φ := by
        rw [hq1 ⟨_, hx⟩]; rfl
      have h4 : k (a • φ + b • JN φ) = 0 := (hk3 _).2 ⟨a, b, rfl⟩
      simp only [add_apply, hK, h3, h4, map_zero, add_zero]
      exact hx

instance instFactExistsComplexFiniteRankCorrection : Fact ExistsComplexFiniteRankCorrection := ⟨exists_complexFiniteRankCorrection⟩

end MonopoleEquations
