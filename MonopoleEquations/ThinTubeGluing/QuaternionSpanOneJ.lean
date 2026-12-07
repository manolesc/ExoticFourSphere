import MonopoleEquations.ThinTubeGluing.CutoffModelSolutions
import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SlitPlaneSeedPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem toGaugeAlgebra_fst (ξ : InfinitesimalGaugeAlgebra 2 2) (a : Fin 2) :
    (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 a = imaginaryQuaternion fun k => ξ (.inl (a, k)) := rfl
theorem toGaugeAlgebra_snd (ξ : InfinitesimalGaugeAlgebra 2 2) (b : Fin 2) : (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 b = ⟨0, ξ (.inr b)⟩ := rfl
theorem ofGaugeAlgebra_inl (g : GaugeAmbientAlgebra 2 2) (a : Fin 2) (k : Fin 3) :
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra g (.inl (a, k)) = imCoords (g.1 a) k := rfl
theorem ofGaugeAlgebra_inr (g : GaugeAmbientAlgebra 2 2) (b : Fin 2) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra g (.inr b) = (g.2 b).im := rfl

theorem ofGaugeAlgebra_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra 2 2) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ξ := by
  ext (⟨a, k⟩ | b)
  · rw [ofGaugeAlgebra_inl, toGaugeAlgebra_fst]; fin_cases k <;> simp [imCoords, imaginaryQuaternion, quaternionMk]
  · rw [ofGaugeAlgebra_inr, toGaugeAlgebra_snd]

theorem quaternionExpJ_zero : quaternionExpJ 0 = 1 := by ext <;> simp [quaternionExpJ, quaternionMk]

theorem rotationLift_zero (h : GaugeAmbientAlgebra 2 2) : rotationLift 0 h = (1, 1, h) := by
  simp [rotationLift, quaternionExpJ_zero]

theorem leftRightMulCLM_one_one (y : RealFourSpace) : leftRightMulCLM 1 1 y = y := by
  ext m
  simp [leftRightMulCLM, leftRightMulMatrix, Fin.sum_univ_four]
  fin_cases m <;> simp [quaternionCoords, quaternionBasis, coordsToQuaternion, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]

theorem fieldSymmetryAction_one_one_fst (g : GaugeAmbientAlgebra 2 2) (v : FieldSpace) (i : Fin 4) :
    (fieldSymmetryAction (1, 1, g) v).fst i = InfinitesimalGaugeAlgebra.adjointAction g (v.fst i) := by
  simp only [fieldSymmetryAction, orthogonalSumProd, orthogonalSumFst, star_one]
  simp [pullbackTensorMap, leftRightMulCLM_one_one, PiLp.single_apply]

def InSpanOneJ (g : GaugeAmbientAlgebra 2 2) : Prop := ∀ a, (g.1 a).imI = 0 ∧ (g.1 a).imK = 0

theorem toGaugeAlgebra_torusVector_fst (y : Fin 4 → ℝ) (a : Fin 2) : (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)).1 a = quaternionMk 0 0 (![y 0, y 1] a) 0 := by
  rw [toGaugeAlgebra_fst]
  fin_cases a <;> simp [torusVector, imaginaryQuaternion, quaternionMk, InfinitesimalGaugeAlgebra.basisVector] <;> rfl

theorem quaternionMk_j_mul_comm_of_imI_imK_eq_zero (q : ℍ) (h1 : q.imI = 0) (h2 : q.imK = 0) (c : ℝ) : quaternionMk 0 0 c 0 * q = q * quaternionMk 0 0 c 0 := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [quaternionMk, h1, h2] <;> ring

theorem toGaugeAlgebra_torusVector_mul_comm_of_inSpanOneJ (g : GaugeAmbientAlgebra 2 2) (hg : InSpanOneJ g) (y : Fin 4 → ℝ) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * g = g * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · show (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)).1 a * g.1 a = g.1 a * (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)).1 a
    rw [toGaugeAlgebra_torusVector_fst]; exact quaternionMk_j_mul_comm_of_imI_imK_eq_zero _ (hg a).1 (hg a).2 _
  · exact mul_comm _ _

theorem inSpanOneJ_mul (g h : GaugeAmbientAlgebra 2 2) (hg : InSpanOneJ g) (hh : InSpanOneJ h) : InSpanOneJ (g * h) := by
  intro a
  show (g.1 a * h.1 a).imI = 0 ∧ (g.1 a * h.1 a).imK = 0
  simp [(hg a).1, (hg a).2, (hh a).1, (hh a).2]

theorem inSpanOneJ_star (g : GaugeAmbientAlgebra 2 2) (hg : InSpanOneJ g) : InSpanOneJ (star g) := by
  intro a
  show (star (g.1 a)).imI = 0 ∧ (star (g.1 a)).imK = 0
  simp [(hg a).1, (hg a).2]

theorem inSpanOneJ_torusExp (y : Fin 4 → ℝ) (θ : ℝ) : InSpanOneJ (torusExp y θ) := by
  intro a; fin_cases a <;> simp [torusExp, quaternionExpJ, quaternionMk]

theorem inSpanOneJ_imaginaryUnitGauge : InSpanOneJ imaginaryUnitGauge := by
  intro a; fin_cases a <;> simp [imaginaryUnitGauge, imaginaryUnits, quaternionMk]

theorem adjointAction_torusVector_of_inSpanOneJ (g : GaugeAmbientAlgebra 2 2) (hu : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (hg : InSpanOneJ g) (y : Fin 4 → ℝ) :
    InfinitesimalGaugeAlgebra.adjointAction g (torusVector y) = torusVector y := by
  have h1 : g * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * star g = InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) := by
    rw [← toGaugeAlgebra_torusVector_mul_comm_of_inSpanOneJ g hg, mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one]
  show InfinitesimalGaugeAlgebra.ofGaugeAlgebra (ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra 2 2) g (star g) (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y))) = torusVector y
  rw [ContinuousLinearMap.mulLeftRight_apply, h1, ofGaugeAlgebra_toGaugeAlgebra]

theorem adjointAction_smul_torusVector_of_inSpanOneJ (g : GaugeAmbientAlgebra 2 2) (hu : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (hg : InSpanOneJ g) (c : ℝ) (y : Fin 4 → ℝ) :
    InfinitesimalGaugeAlgebra.adjointAction g (c • torusVector y) = c • torusVector y := by
  rw [map_smul, adjointAction_torusVector_of_inSpanOneJ g hu hg]

theorem quaternionExpJ_mul_j (α : ℝ) : quaternionExpJ α * imaginaryUnits 1 = quaternionMk (-Real.sin α) 0 (Real.cos α) 0 := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [quaternionExpJ, imaginaryUnits, quaternionMk]

theorem cexp_two_pi_neg_three_halves_even_eq_one (k : ℤ) : Complex.exp ((2 * Real.pi : ℝ) * ((-(3 / 2 : ℝ)) * (2 * k / 3) : ℝ) * Complex.I) = 1 := by
  have : ((2 * Real.pi : ℝ) : ℂ) * (((-(3 / 2 : ℝ)) * (2 * k / 3) : ℝ) : ℂ) * Complex.I =
      ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem cexp_two_pi_neg_three_halves_odd_eq_neg_one (k : ℤ) :
    Complex.exp ((2 * Real.pi : ℝ) * ((-(3 / 2 : ℝ)) * (1 / 3 + 2 * k / 3) : ℝ) * Complex.I) = -1 := by
  have : ((2 * Real.pi : ℝ) : ℂ) * (((-(3 / 2 : ℝ)) * (1 / 3 + 2 * k / 3) : ℝ) : ℂ) * Complex.I =
      ((-k - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

theorem fieldSymmetryAction_one_one_snd [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (g : GaugeAmbientAlgebra 2 2) (v : FieldSpace) :
    (fieldSymmetryAction (1, 1, g) v).snd = bifundamentalDoubletFirstRep.groupAction g v.snd := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  simp [fieldSymmetryAction, orthogonalSumProd, QuaternionicRepresentation.positiveAction, hV.quaternionMul_one, orthogonalSumFst, orthogonalSumSnd]

theorem cexp_two_pi_mul_eq_one_of_eq_neg_three_halves_even (r : ℝ) (k : ℤ) (h : r = -(3 / 2) * (2 * k / 3)) :
    Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (r : ℂ) * Complex.I) = 1 := by
  subst h; exact cexp_two_pi_neg_three_halves_even_eq_one k

theorem cexp_two_pi_mul_eq_neg_one_of_eq_neg_three_halves_odd (r : ℝ) (k : ℤ) (h : r = -(3 / 2) * (1 / 3 + 2 * k / 3)) :
    Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (r : ℂ) * Complex.I) = -1 := by
  subst h; exact cexp_two_pi_neg_three_halves_odd_eq_neg_one k

theorem quaternionExpJ_mul_j_eq_coe_of_cos_eq_zero (α ε : ℝ) (hs : Real.sin α = -ε) (hc : Real.cos α = 0) : quaternionExpJ α * imaginaryUnits 1 = (ε : ℍ) := by
  rw [quaternionExpJ_mul_j, hs, hc]; ext <;> simp [quaternionMk]

theorem torusExp_mul_imaginaryUnitGauge_fst (Y : Fin 4 → ℝ) (θ : ℝ) (a : Fin 2) : (torusExp Y θ * imaginaryUnitGauge).1 a = quaternionExpJ (θ * ![Y 0, Y 1] a) * imaginaryUnits 1 := by
  fin_cases a <;> rfl

theorem torusExp_mul_imaginaryUnitGauge_snd_zero (Y : Fin 4 → ℝ) (θ : ℝ) : (torusExp Y θ * imaginaryUnitGauge).2 0 = Complex.exp ((θ : ℂ) * (Y 2 : ℂ) * Complex.I) := by
  simp [torusExp, imaginaryUnitGauge]

theorem torusExp_mul_imaginaryUnitGauge_snd_one (Y : Fin 4 → ℝ) (θ : ℝ) : (torusExp Y θ * imaginaryUnitGauge).2 1 = Complex.exp ((θ : ℂ) * (Y 3 : ℂ) * Complex.I) := by
  simp [torusExp, imaginaryUnitGauge]

theorem sin_eq_neg_one_and_cos_eq_zero_of_neg_three_halves (y0 : ℝ) (h : y0 = 1 / 6 ∨ y0 = -1 / 2) :
    Real.sin (2 * Real.pi * (-(3 / 2) * y0)) = -1 ∧ Real.cos (2 * Real.pi * (-(3 / 2) * y0)) = 0 := by
  rcases h with rfl | rfl
  · have e : 2 * Real.pi * (-(3 / 2) * (1 / 6 : ℝ)) = -(Real.pi / 2) := by ring
    rw [e, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two]; simp
  · have e : 2 * Real.pi * (-(3 / 2) * (-1 / 2 : ℝ)) = Real.pi / 2 + Real.pi := by ring
    rw [e, Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]; simp

theorem sin_eq_one_and_cos_eq_zero_of_neg_three_halves (y0 : ℝ) (h : y0 = -1 / 6 ∨ y0 = 1 / 2) :
    Real.sin (2 * Real.pi * (-(3 / 2) * y0)) = 1 ∧ Real.cos (2 * Real.pi * (-(3 / 2) * y0)) = 0 := by
  rcases h with rfl | rfl
  · have e : 2 * Real.pi * (-(3 / 2) * (-1 / 6 : ℝ)) = Real.pi / 2 := by ring
    rw [e, Real.sin_pi_div_two, Real.cos_pi_div_two]; simp
  · have e : 2 * Real.pi * (-(3 / 2) * (1 / 2 : ℝ)) = -(Real.pi / 2 + Real.pi) := by ring
    rw [e, Real.sin_neg, Real.cos_neg, Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_two,
      Real.cos_pi_div_two]; simp

theorem exists_torusExp_mul_imaginaryUnitGauge_eq_centralElement (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes) : ∃ ε : ℝ, IsSign ε ∧
    torusExp (-(3 / 2 : ℝ) • y) (2 * Real.pi) * imaginaryUnitGauge = centralElement ![ε, 1] ![(ε : ℂ), (ε : ℂ)] := by
  obtain ⟨h0, h1⟩ := hy
  have t1 := sin_eq_neg_one_and_cos_eq_zero_of_neg_three_halves (y 1) h1
  rcases h0 with ⟨h0, k, l, hk, hl⟩ | ⟨h0, k, l, hk, hl⟩
  · have t0 := sin_eq_neg_one_and_cos_eq_zero_of_neg_three_halves (y 0) h0
    refine ⟨1, Or.inl rfl, Prod.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
      (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))⟩
    · rw [torusExp_mul_imaginaryUnitGauge_fst]; exact quaternionExpJ_mul_j_eq_coe_of_cos_eq_zero _ _ t0.1 t0.2
    · rw [torusExp_mul_imaginaryUnitGauge_fst]; exact quaternionExpJ_mul_j_eq_coe_of_cos_eq_zero _ _ t1.1 t1.2
    · rw [torusExp_mul_imaginaryUnitGauge_snd_zero, cexp_two_pi_mul_eq_one_of_eq_neg_three_halves_even _ k (by simp [hk])]; simp [centralElement]
    · rw [torusExp_mul_imaginaryUnitGauge_snd_one, cexp_two_pi_mul_eq_one_of_eq_neg_three_halves_even _ l (by simp [hl])]; simp [centralElement]
  · have t0 := sin_eq_one_and_cos_eq_zero_of_neg_three_halves (y 0) h0
    refine ⟨-1, Or.inr rfl, Prod.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
      (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))⟩
    · rw [torusExp_mul_imaginaryUnitGauge_fst]
      exact quaternionExpJ_mul_j_eq_coe_of_cos_eq_zero (2 * Real.pi * (-(3 / 2) * y 0)) (-1) (by rw [t0.1]; ring) t0.2
    · rw [torusExp_mul_imaginaryUnitGauge_fst]; exact quaternionExpJ_mul_j_eq_coe_of_cos_eq_zero _ _ t1.1 t1.2
    · rw [torusExp_mul_imaginaryUnitGauge_snd_zero, cexp_two_pi_mul_eq_neg_one_of_eq_neg_three_halves_odd _ k (by simp [hk])]; simp [centralElement]
    · rw [torusExp_mul_imaginaryUnitGauge_snd_one, cexp_two_pi_mul_eq_neg_one_of_eq_neg_three_halves_odd _ l (by simp [hl])]; simp [centralElement]

theorem centralElement_mem_unitary (e : Fin 2 → ℝ) (z : Fin 2 → ℂ) (he : ∀ a, IsSign (e a)) (hz : ∀ b, z b = 1 ∨ z b = -1) :
    centralElement e z ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  have hs : star (centralElement e z) = centralElement e z := by
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · simp [centralElement]
    · rcases hz b with h | h <;> simp [centralElement, h]
  have hq : centralElement e z * centralElement e z = 1 := by
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · rcases he a with h | h <;> simp [centralElement, h]
    · rcases hz b with h | h <;> simp [centralElement, h]
  rw [Unitary.mem_iff, hs, hq]; exact ⟨rfl, rfl⟩

theorem torusExp_mul_imaginaryUnitGauge_mem_actionKernel [Fact BifundamentalDoubletFirstRepKernel] (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes) :
    torusExp (-(3 / 2 : ℝ) • y) (2 * Real.pi) * imaginaryUnitGauge ∈ PlanarFieldEquations.actionKernel := by
  obtain ⟨ε, hε, he⟩ := exists_torusExp_mul_imaginaryUnitGauge_eq_centralElement y hy
  have hu : centralElement ![ε, 1] ![(ε : ℂ), (ε : ℂ)] ∈ unitary (GaugeAmbientAlgebra 2 2) := by
    refine centralElement_mem_unitary _ _ (fun a => ?_) (fun b => ?_)
    · fin_cases a
      · exact hε
      · exact Or.inl rfl
    · fin_cases b <;> rcases hε with h | h <;> simp [h]
  rw [he]
  refine ⟨hu, ((Fact.out : BifundamentalDoubletFirstRepKernel) _ hu).2 ⟨ε, 1, hε, Or.inl rfl, rfl⟩⟩

end SlitPlaneSeedPullback
end MonopoleEquations
