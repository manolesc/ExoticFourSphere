import Mathlib
import MonopoleEquations.RadialAndCylinderGauges.IsotropyCubeActionKernel
open scoped Quaternion ContDiff
noncomputable section
namespace MonopoleEquations
namespace IsotropyCubeCriterion
open PlanarFieldEquations

lemma exists_unitary_conj_eq_typeIsotropy (h : GaugeAmbientAlgebra 2 2) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    ∃ p ∈ unitary (GaugeAmbientAlgebra 2 2), ∃ y, InAlcove y ∧ p * h * star p = typeIsotropy y := by
  obtain ⟨hq, hz⟩ := (mem_unitary_gaugeAmbientAlgebra_iff h).1 hh
  obtain ⟨p0, hp0, a0, ha0, e0⟩ := exists_conj_eq_quaternionExpJ_of_normSq_eq_one (h.1 0) (hq 0)
  obtain ⟨p1, hp1, a1, ha1, e1⟩ := exists_conj_eq_quaternionExpJ_of_normSq_eq_one (h.1 1) (hq 1)
  obtain ⟨t2, e2⟩ := exists_eq_cexp_pi_mul_I_of_norm_eq_one (h.2 0) (hz 0)
  obtain ⟨t3, e3⟩ := exists_eq_cexp_pi_mul_I_of_norm_eq_one (h.2 1) (hz 1)
  refine ⟨(![p0, p1], ![1, 1]), ?_, ![a0, a1, t2, t3], ⟨by simpa using ha0, by simpa using ha1⟩, ?_⟩
  · rw [mem_unitary_gaugeAmbientAlgebra_iff]
    refine ⟨fun i => ?_, fun k => ?_⟩
    · fin_cases i <;> simpa
    · fin_cases k <;> simp
  · rw [typeIsotropy_eq]
    refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
    · fin_cases i
      · simpa using e0
      · simpa using e1
    · fin_cases k
      · simpa using e2
      · simpa using e3

lemma torusExp_mul (y y' : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ * torusExp y' θ = torusExp (y + y') θ := by
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
  · fin_cases i <;> simp [torusExp, quaternionExpJ_mul_quaternionExpJ, mul_add]
  · fin_cases k <;> simp [torusExp, ← Complex.exp_add] <;> ring_nf

lemma star_torusExp (y : Fin 4 → ℝ) (θ : ℝ) : star (torusExp y θ) = torusExp y (-θ) := by
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
  · fin_cases i <;> simp [torusExp, star_quaternionExpJ]
  · fin_cases k <;> simp [torusExp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

lemma torusExp_smul (y : Fin 4 → ℝ) (θ a : ℝ) : torusExp (a • y) θ = torusExp y (a * θ) := by
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
  · fin_cases i <;> simp [torusExp] <;> ring_nf
  · fin_cases k <;> simp [torusExp] <;> ring_nf

lemma torusExp_zero (y : Fin 4 → ℝ) : torusExp y 0 = 1 := by
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
  · fin_cases i <;> simp [torusExp, quaternionExpJ_zero]
  · fin_cases k <;> simp [torusExp]

lemma quaternionExpJ_eq (a : ℝ) : quaternionExpJ a = Real.cos a • (1 : ℍ) + Real.sin a • imaginaryUnits 1 := by
  ext <;> simp [quaternionExpJ, imaginaryUnits]

lemma contDiff_torusExp (y : Fin 4 → ℝ) : ContDiff ℝ ∞ (torusExp y) := by
  have hq : ∀ c : ℝ, ContDiff ℝ ∞ (fun θ : ℝ => quaternionExpJ (θ * c)) := by
    intro c
    simp only [quaternionExpJ_eq]
    fun_prop
  have hc : ∀ c : ℝ, ContDiff ℝ ∞ (fun θ : ℝ => Complex.exp (θ * c * Complex.I)) := by
    intro c
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.mul contDiff_const).mul contDiff_const)
  refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) (contDiff_pi.2 fun k => ?_)
  · fin_cases i
    · exact hq (y 0)
    · exact hq (y 1)
  · fin_cases k
    · exact hc (y 2)
    · exact hc (y 3)

lemma torusExp_evenLatticeShift (y : Fin 4 → ℝ) (a b : ℤ) (θ : ℝ) :
    torusExp (evenLatticeShift y a b) θ = torusExp ![0, 0, 2 * a, 2 * b] θ * torusExp y θ := by
  rw [torusExp_mul]
  congr 1
  funext i; fin_cases i <;> simp [evenLatticeShift] <;> ring

lemma torusExp_evenLattice_pi_eq_one (a b : ℤ) : torusExp ![0, 0, 2 * a, 2 * b] Real.pi = 1 := by
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
  · fin_cases i <;> simp [torusExp, quaternionExpJ_zero]
  · fin_cases k
    · show Complex.exp (Real.pi * ((2 * a : ℝ) : ℂ) * Complex.I) = 1
      rw [show (Real.pi * ((2 * a : ℝ) : ℂ) * Complex.I : ℂ) = a * (2 * Real.pi * Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I a
    · show Complex.exp (Real.pi * ((2 * b : ℝ) : ℂ) * Complex.I) = 1
      rw [show (Real.pi * ((2 * b : ℝ) : ℂ) * Complex.I : ℂ) = b * (2 * Real.pi * Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I b

lemma evenLatticeShift_mem_allTypes (y : Fin 4 → ℝ) (a b : ℤ) (hy : y ∈ allTypes) : evenLatticeShift y a b ∈ allTypes := by
  obtain ⟨h | h, h1⟩ := hy
  · obtain ⟨h0, k, l, hk, hl⟩ := h
    refine ⟨Or.inl ⟨by simpa [evenLatticeShift] using h0, k + 3 * a, l + 3 * b, ?_, ?_⟩, by simpa [evenLatticeShift] using h1⟩
    · simp [evenLatticeShift, hk]; ring
    · simp [evenLatticeShift, hl]; ring
  · obtain ⟨h0, k, l, hk, hl⟩ := h
    refine ⟨Or.inr ⟨by simpa [evenLatticeShift] using h0, k + 3 * a, l + 3 * b, ?_, ?_⟩, by simpa [evenLatticeShift] using h1⟩
    · simp [evenLatticeShift, hk]; ring
    · simp [evenLatticeShift, hl]; ring

lemma inAlcove_of_mem_allTypes {y : Fin 4 → ℝ} (hy : y ∈ allTypes) : InAlcove y := by
  obtain ⟨-, h0, h1⟩ := parity_and_values_of_mem_allTypes hy
  constructor
  · rw [abs_le]; rcases h0 with h | h | h | h <;> rw [h] <;> norm_num
  · rw [abs_le]; rcases h1 with h | h | h | h <;> rw [h] <;> norm_num

lemma isSign_typeClassSign (y : Fin 4 → ℝ) : IsSign (typeClassSign y) := by
  unfold typeClassSign; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma typeIsotropy_pow_three_fst_one_eq_neg_typeClassSign {y : Fin 4 → ℝ} (hy : y ∈ allTypes) : (typeIsotropy y ^ 3).1 1 = ((-typeClassSign y : ℝ) : ℍ) := by
  have hA := inAlcove_of_mem_allTypes hy
  obtain ⟨-, -, h1⟩ := parity_and_values_of_mem_allTypes hy
  rw [typeIsotropy_pow_three_eq]
  show quaternionExpJ (3 * (Real.pi * y 1 - Real.pi / 2)) = _
  rcases h1 with h | h | h | h
  · have hw : typeClassSign y = 1 := by simp [typeClassSign, h]
    rw [hw]; exact (quaternionExpJ_three_mul_eq_ofReal_iff hA.2 _).2 (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))
  · have hw : typeClassSign y = 1 := by simp [typeClassSign, h]
    rw [hw]; exact (quaternionExpJ_three_mul_eq_ofReal_iff hA.2 _).2 (Or.inl ⟨h, rfl⟩)
  · have hw : typeClassSign y = -1 := by simp [typeClassSign, h]; norm_num
    rw [hw, neg_neg]; exact (quaternionExpJ_three_mul_eq_ofReal_iff hA.2 _).2 (Or.inr (Or.inl ⟨h, rfl⟩))
  · have hw : typeClassSign y = -1 := by simp [typeClassSign, h]; norm_num
    rw [hw, neg_neg]; exact (quaternionExpJ_three_mul_eq_ofReal_iff hA.2 _).2 (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩)))

lemma mem_positiveClassTypes_iff_typeClassSign_eq_one {y : Fin 4 → ℝ} (hy : y ∈ allTypes) : y ∈ positiveClassTypes ↔ typeClassSign y = 1 := by
  constructor
  · intro h; unfold typeClassSign; rw [if_pos h.2]
  · intro hw
    refine ⟨hy.1, ?_⟩
    by_contra hc
    simp only [typeClassSign, if_neg hc] at hw
    norm_num at hw

lemma eq_of_sin_pi_mul_eq_sin_pi_mul (a b : ℝ) (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2)
    (h : Real.sin (Real.pi * a) = Real.sin (Real.pi * b)) : a = b := by
  have hpi := Real.pi_pos
  have mem : ∀ c : ℝ, |c| ≤ 1 / 2 → Real.pi * c ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro c hc
    obtain ⟨h1, h2⟩ := abs_le.1 hc
    constructor <;> nlinarith
  have := Real.injOn_sin (mem a ha) (mem b hb) h
  exact mul_left_cancel₀ hpi.ne' this

end IsotropyCubeCriterion
open PlanarFieldEquations IsotropyCubeCriterion

theorem typeClassificationProperties_of_kernel [Fact BifundamentalDoubletFirstRepKernel] : TypeClassificationProperties := by
  have hK : BifundamentalDoubletFirstRepKernel := Fact.out
  refine ⟨exists_unitary_conj_eq_typeIsotropy, fun y => ⟨typeIsotropy_mem_unitary y, typeIsotropy_pow_three_mul_mem_actionKernel_iff hK y, fun a b => ⟨?_, evenLatticeShift_mem_allTypes y a b, torusExp_evenLatticeShift y a b⟩⟩,
    fun y hy => ⟨inAlcove_of_mem_allTypes hy, admissibleExponentsAt_zero_of_mem_allTypes hy, isSign_typeClassSign y, typeIsotropy_pow_three_fst_one_eq_neg_typeClassSign hy, mem_positiveClassTypes_iff_typeClassSign_eq_one hy⟩, ?_,
    fun y y' θ => ⟨torusExp_mul y y' θ, star_torusExp y θ, fun a => torusExp_smul y θ a⟩,
    fun y => ⟨contDiff_torusExp y, torusExp_zero y⟩, eq_of_sin_pi_mul_eq_sin_pi_mul⟩
  · simp only [typeIsotropy]
    rw [torusExp_evenLatticeShift, torusExp_evenLattice_pi_eq_one, one_mul]
  · rintro y ⟨h, h1⟩
    exact ⟨h, by rcases h1 with h1 | h1 <;> simp [h1]⟩

instance instFactTypeClassificationProperties [Fact BifundamentalDoubletFirstRepKernel] : Fact TypeClassificationProperties := ⟨typeClassificationProperties_of_kernel⟩

end MonopoleEquations
