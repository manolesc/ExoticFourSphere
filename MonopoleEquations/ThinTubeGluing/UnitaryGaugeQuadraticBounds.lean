import MonopoleEquations.ThinTubeGluing.NormalizedModelSolutions
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientationAndChargeInstances
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace SliceEquationEstimates
open PlanarFieldEquations DeckPeriodicTubeSolutions

lemma normSq_quaternionExpJ (a : ℝ) : Quaternion.normSq (quaternionExpJ a) = 1 := by
  rw [Quaternion.normSq_def']; simp [quaternionExpJ]

lemma quaternion_star_mul_self_eq_one_iff (q : ℍ) : star q * q = 1 ↔ Quaternion.normSq q = 1 := by
  rw [Quaternion.star_mul_self]
  constructor
  · intro h; simpa using congrArg (fun p : ℍ => p.re) h
  · intro h; rw [h]; simp

lemma quaternion_mul_star_self_eq_one_iff (q : ℍ) : q * star q = 1 ↔ Quaternion.normSq q = 1 := by
  rw [Quaternion.self_mul_star]
  constructor
  · intro h; simpa using congrArg (fun p : ℍ => p.re) h
  · intro h; rw [h]; simp

lemma complex_star_mul_self_eq_one_iff (z : ℂ) : star z * z = 1 ↔ ‖z‖ = 1 := by
  rw [Complex.star_def, Complex.conj_mul']
  constructor
  · intro h
    have h' : ‖z‖ ^ 2 = 1 := by exact_mod_cast h
    have := norm_nonneg z
    nlinarith
  · intro h; rw [h]; norm_num

lemma complex_mul_star_self_eq_one_iff (z : ℂ) : z * star z = 1 ↔ ‖z‖ = 1 := by
  rw [mul_comm]; exact complex_star_mul_self_eq_one_iff z

lemma mem_unitary_iff_normSq_eq_one_and_norm_eq_one (g : GaugeAmbientAlgebra 2 2) : g ∈ unitary (GaugeAmbientAlgebra 2 2) ↔
    (∀ i, Quaternion.normSq (g.1 i) = 1) ∧ ∀ k, ‖g.2 k‖ = 1 := by
  rw [Unitary.mem_iff]
  constructor
  · rintro ⟨h1, -⟩
    refine ⟨fun i => ?_, fun k => ?_⟩
    · have := congrArg (fun g : GaugeAmbientAlgebra 2 2 => g.1 i) h1
      simp only [Prod.fst_mul, Prod.fst_star, Pi.mul_apply, Pi.star_apply, Prod.fst_one,
        Pi.one_apply] at this
      exact (quaternion_star_mul_self_eq_one_iff _).1 this
    · have := congrArg (fun g : GaugeAmbientAlgebra 2 2 => g.2 k) h1
      simp only [Prod.snd_mul, Prod.snd_star, Pi.mul_apply, Pi.star_apply, Prod.snd_one,
        Pi.one_apply] at this
      exact (complex_star_mul_self_eq_one_iff _).1 this
  · rintro ⟨h1, h2⟩
    refine ⟨Prod.ext (funext fun i => ?_) (funext fun k => ?_), Prod.ext (funext fun i => ?_) (funext fun k => ?_)⟩
    · exact (quaternion_star_mul_self_eq_one_iff _).2 (h1 i)
    · exact (complex_star_mul_self_eq_one_iff _).2 (h2 k)
    · exact (quaternion_mul_star_self_eq_one_iff _).2 (h1 i)
    · exact (complex_mul_star_self_eq_one_iff _).2 (h2 k)

lemma norm_exp_ofReal_mul_ofReal_mul_I (a b : ℝ) : ‖Complex.exp (↑a * ↑b * Complex.I)‖ = 1 := by
  rw [show (↑a * ↑b * Complex.I : ℂ) = ↑(a * b) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma torusExp_mem_unitary (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [mem_unitary_iff_normSq_eq_one_and_norm_eq_one]
  refine ⟨fun i => ?_, fun k => ?_⟩
  · fin_cases i <;> simp [torusExp, normSq_quaternionExpJ]
  · fin_cases k <;> simp [torusExp, norm_exp_ofReal_mul_ofReal_mul_I]

lemma imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [mem_unitary_iff_normSq_eq_one_and_norm_eq_one]
  refine ⟨fun i => ?_, fun k => ?_⟩
  · fin_cases i <;> simp [imaginaryUnitGauge, imaginaryUnits, Quaternion.normSq_def']
  · simp [imaginaryUnitGauge]

lemma typeIsotropy_mem_unitary (y : Fin 4 → ℝ) : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2) :=
  Submonoid.mul_mem _ (torusExp_mem_unitary y _) (Unitary.star_mem imaginaryUnitGauge_mem_unitary)

theorem norm_sub_sub_fderiv_le_of_segment {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) {a h : E} {C : ℝ}
    (hseg : segment ℝ a (a + h) ⊆ s) (hC : ∀ p ∈ segment ℝ a (a + h), ‖iteratedFDeriv ℝ 2 f p‖ ≤ C) :
    ‖f (a + h) - f a - fderiv ℝ f a h‖ ≤ C * ‖h‖ ^ 2 := by
  have hd1 : ∀ p ∈ s, DifferentiableAt ℝ f p := fun p hp =>
    ((hf.differentiableOn (by norm_num)) p hp).differentiableAt (hs.mem_nhds hp)
  have hf' : ContDiffOn ℝ 1 (fderiv ℝ f) s := hf.fderiv_of_isOpen hs (by norm_num)
  have hd2 : ∀ p ∈ s, DifferentiableAt ℝ (fderiv ℝ f) p := fun p hp =>
    ((hf'.differentiableOn one_ne_zero) p hp).differentiableAt (hs.mem_nhds hp)
  have hsegc : Convex ℝ (segment ℝ a (a + h)) := convex_segment _ _
  have ha : a ∈ segment ℝ a (a + h) := left_mem_segment ℝ a (a + h)
  have hb : a + h ∈ segment ℝ a (a + h) := right_mem_segment ℝ a (a + h)
  have step1 : ∀ p ∈ segment ℝ a (a + h), ‖fderiv ℝ f p - fderiv ℝ f a‖ ≤ C * ‖h‖ := by
    intro p hp
    have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC a ha)
    have h1 := hsegc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ f) (C := C)
      (fun q hq => hd2 q (hseg hq)) (fun q hq => by
        have e1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := q) (n := 1)
        rw [norm_iteratedFDeriv_one] at e1
        rw [e1]; exact hC q hq) ha hp
    have hpa : ‖p - a‖ ≤ ‖h‖ := by
      rw [segment_eq_image'] at hp
      obtain ⟨t, ht, rfl⟩ := hp
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      rw [abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    calc ‖fderiv ℝ f p - fderiv ℝ f a‖ ≤ C * ‖p - a‖ := h1
      _ ≤ C * ‖h‖ := mul_le_mul_of_nonneg_left hpa hC0
  have h2 := hsegc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun w => f w - fderiv ℝ f a w) (C := C * ‖h‖)
    (fun q hq => (hd1 q (hseg hq)).sub (fderiv ℝ f a).differentiableAt) (fun q hq => by
      rw [fderiv_fun_sub (hd1 q (hseg hq)) (fderiv ℝ f a).differentiableAt, ContinuousLinearMap.fderiv]
      exact step1 q hq) ha hb
  simp only [map_add, add_sub_cancel_left] at h2
  calc ‖f (a + h) - f a - fderiv ℝ f a h‖ = ‖f (a + h) - (fderiv ℝ f a a + fderiv ℝ f a h) - (f a - fderiv ℝ f a a)‖ := by
        congr 1; abel
    _ ≤ C * ‖h‖ * ‖h‖ := h2
    _ = C * ‖h‖ ^ 2 := by ring

theorem exists_norm_equationQuadraticPart_le : ∃ C, 0 ≤ C ∧ ∀ u : FieldSpace, ‖bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings u u‖ ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨L, -, hL⟩, -⟩ :=
    (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  refine ⟨‖L firstRepCouplings‖, norm_nonneg _, fun u => ?_⟩
  rw [← hL]
  calc ‖L firstRepCouplings u u‖ ≤ ‖L firstRepCouplings‖ * ‖u‖ * ‖u‖ := (L firstRepCouplings).le_opNorm₂ u u
    _ = ‖L firstRepCouplings‖ * ‖u‖ ^ 2 := by ring

end SliceEquationEstimates
end MonopoleEquations
