import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties

open scoped Manifold ContDiff Topology
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient

namespace DeckInvolutionSymmetry

lemma contDiffAt_div {f g : ComplexTwoSpace → ℂ} {x : ComplexTwoSpace} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hx : g x ≠ 0) : ContDiffAt ℝ ∞ (fun v => f v / g v) x := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul (hg.inv hx)

lemma isOpen_genericLocus : IsOpen genericLocus := by
  have h1 : Continuous (fun u : ComplexTwoSpace => u.1) := continuous_fst
  have h2 : Continuous (fun u : ComplexTwoSpace => u.2) := continuous_snd
  exact (isOpen_ne_fun h1 continuous_const).inter ((isOpen_ne_fun h2 continuous_const).inter
    ((isOpen_ne_fun (h1.mul h2) continuous_const).inter
      (isOpen_ne_fun ((continuous_const.add h1).mul h2) continuous_const)))

lemma complex_sub_ne_zero {a b : ℂ} (h : a ≠ b) : a - b ≠ 0 := sub_ne_zero.mpr h

lemma mapsTo_deckInvolution_genericLocus : MapsTo deckInvolution genericLocus genericLocus := by
  rintro ⟨x, s⟩ ⟨hx, hs, hxs, h1s⟩
  simp only at hx hs hxs h1s
  have hd : (1 + x) * s - 1 ≠ 0 := complex_sub_ne_zero h1s
  refine ⟨hx, ?_, ?_, ?_⟩ <;> simp only [deckInvolution] <;> intro h
  · have := (div_eq_one_iff_eq hd).1 h
    exact hxs (by linear_combination -this)
  · rw [mul_div_assoc', div_eq_one_iff_eq hd] at h
    exact hs (by linear_combination -h)
  · rw [mul_div_assoc', div_eq_one_iff_eq hd] at h
    exact zero_ne_one (α := ℂ) (by linear_combination -h)

lemma mapsTo_negationSymmetry_genericLocus : MapsTo negationSymmetry genericLocus genericLocus := by
  rintro ⟨x, s⟩ ⟨hx, hs, hxs, h1s⟩
  simp only at hx hs hxs h1s
  have he : 1 - x * s ≠ 0 := complex_sub_ne_zero (Ne.symm hxs)
  refine ⟨neg_ne_zero.2 hx, ?_, ?_, ?_⟩ <;> simp only [negationSymmetry] <;> intro h
  · have := (div_eq_one_iff_eq he).1 h
    exact h1s (by linear_combination this)
  · rw [mul_div_assoc', div_eq_one_iff_eq he] at h
    exact zero_ne_one (α := ℂ) (by linear_combination h)
  · rw [mul_div_assoc', div_eq_one_iff_eq he] at h
    exact hs (by linear_combination h)

lemma mapsTo_inversionSymmetry_genericLocus : MapsTo inversionSymmetry genericLocus genericLocus := by
  rintro ⟨x, s⟩ ⟨hx, hs, hxs, h1s⟩
  simp only at hx hs hxs h1s
  refine ⟨inv_ne_zero hx, hxs, ?_, ?_⟩ <;> simp only [inversionSymmetry]
  · rwa [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
  · have : (1 + x⁻¹) * (x * s) = (1 + x) * s := by field_simp; ring
    rwa [this]

lemma factors_ne_zero_of_mem_genericLocus {x s : ℂ} (h : (x, s) ∈ genericLocus) : x ≠ 0 ∧ s - 1 ≠ 0 ∧ 1 - x * s ≠ 0 ∧ (1 + x) * s - 1 ≠ 0 ∧
    1 - s ≠ 0 ∧ x * s - 1 ≠ 0 := by
  obtain ⟨hx, hs, hxs, h1s⟩ := h
  exact ⟨hx, complex_sub_ne_zero hs, complex_sub_ne_zero (Ne.symm hxs), complex_sub_ne_zero h1s, complex_sub_ne_zero (Ne.symm hs), complex_sub_ne_zero hxs⟩

lemma deckInvolution_one_add_mul_sub_one {x s : ℂ} (hd : (1 + x) * s - 1 ≠ 0) :
    (1 + x) * (s / ((1 + x) * s - 1)) - 1 = 1 / ((1 + x) * s - 1) := by
  field_simp; ring
lemma deckInvolution_sub_one {x s : ℂ} (hd : (1 + x) * s - 1 ≠ 0) :
    s / ((1 + x) * s - 1) - 1 = (1 - x * s) / ((1 + x) * s - 1) := by
  rw [div_sub_one hd]; congr 1; ring
lemma deckInvolution_mul_sub_one {x s : ℂ} (hd : (1 + x) * s - 1 ≠ 0) :
    x * (s / ((1 + x) * s - 1)) - 1 = (1 - s) / ((1 + x) * s - 1) := by
  rw [mul_div_assoc', div_sub_one hd]; congr 1; ring
lemma deckInvolution_one_sub_mul {x s : ℂ} (hd : (1 + x) * s - 1 ≠ 0) :
    1 - x * (s / ((1 + x) * s - 1)) = (s - 1) / ((1 + x) * s - 1) := by
  rw [mul_div_assoc', one_sub_div hd]; congr 1; ring
lemma negationSymmetry_one_sub_mul {x s : ℂ} (he : 1 - x * s ≠ 0) :
    1 - -x * (s / (1 - x * s)) = 1 / (1 - x * s) := by
  field_simp; ring
lemma negationSymmetry_one_add_mul_sub_one {x s : ℂ} (he : 1 - x * s ≠ 0) :
    (1 + -x) * (s / (1 - x * s)) - 1 = (s - 1) / (1 - x * s) := by
  field_simp; ring
lemma negationSymmetry_sub_one {x s : ℂ} (he : 1 - x * s ≠ 0) :
    s / (1 - x * s) - 1 = ((1 + x) * s - 1) / (1 - x * s) := by
  rw [div_sub_one he]; congr 1; ring
lemma neg_mul_div_one_sub_mul_sub_one {x s : ℂ} (he : 1 - x * s ≠ 0) :
    -x * (s / (1 - x * s)) - 1 = -1 / (1 - x * s) := by
  field_simp; ring
lemma one_add_inv_mul_mul_eq {x s : ℂ} (hx : x ≠ 0) : (1 + x⁻¹) * (x * s) = (1 + x) * s := by
  field_simp; ring
lemma inv_mul_mul_cancel_left {x s : ℂ} (hx : x ≠ 0) : x⁻¹ * (x * s) = s := by
  field_simp
lemma one_add_neg_inv_mul_div_sub_one {x s : ℂ} (hx : x ≠ 0) (he : 1 - x * s ≠ 0) :
    (1 + (-x)⁻¹) * (-x * (s / (1 - x * s))) - 1 = (s - 1) / (1 - x * s) := by
  field_simp; ring

lemma deckInvolution_deckInvolution {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : deckInvolution (deckInvolution u) = u := by
  obtain ⟨x, s⟩ := u
  obtain ⟨hx, hs, he, hd, hs', hxs⟩ := factors_ne_zero_of_mem_genericLocus hu
  refine Prod.ext rfl ?_
  simp only [deckInvolution]
  rw [deckInvolution_one_add_mul_sub_one hd, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hd]

lemma negationSymmetry_negationSymmetry {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : negationSymmetry (negationSymmetry u) = u := by
  obtain ⟨x, s⟩ := u
  obtain ⟨hx, hs, he, hd, hs', hxs⟩ := factors_ne_zero_of_mem_genericLocus hu
  refine Prod.ext (neg_neg x) ?_
  simp only [negationSymmetry]
  rw [negationSymmetry_one_sub_mul he, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ he]

lemma inversionSymmetry_inversionSymmetry {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : inversionSymmetry (inversionSymmetry u) = u := by
  obtain ⟨x, s⟩ := u
  obtain ⟨hx, hs, he, hd, hs', hxs⟩ := factors_ne_zero_of_mem_genericLocus hu
  refine Prod.ext (inv_inv x) ?_
  simp only [inversionSymmetry]
  exact inv_mul_mul_cancel_left hx

lemma deckInvolution_inversionSymmetry_comm {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : deckInvolution (inversionSymmetry u) = inversionSymmetry (deckInvolution u) := by
  obtain ⟨x, s⟩ := u
  obtain ⟨hx, hs, he, hd, hs', hxs⟩ := factors_ne_zero_of_mem_genericLocus hu
  refine Prod.ext rfl ?_
  simp only [deckInvolution, inversionSymmetry]
  rw [one_add_inv_mul_mul_eq hx, mul_div_assoc']

lemma deckInvolution_negationSymmetry_comm {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : deckInvolution (negationSymmetry u) = negationSymmetry (deckInvolution u) := by
  obtain ⟨x, s⟩ := u
  obtain ⟨hx, hs, he, hd, hs', hxs⟩ := factors_ne_zero_of_mem_genericLocus hu
  refine Prod.ext rfl ?_
  simp only [deckInvolution, negationSymmetry]
  rw [negationSymmetry_one_add_mul_sub_one he, deckInvolution_one_sub_mul hd, div_div_div_cancel_right₀ he, div_div_div_cancel_right₀ hd]

lemma negationSymmetry_inversionSymmetry_eq {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : negationSymmetry (inversionSymmetry u) = deckInvolution (inversionSymmetry (negationSymmetry u)) := by
  obtain ⟨x, s⟩ := u
  obtain ⟨hx, hs, he, hd, hs', hxs⟩ := factors_ne_zero_of_mem_genericLocus hu
  refine Prod.ext (by simp [negationSymmetry, inversionSymmetry, deckInvolution]) ?_
  simp only [deckInvolution, negationSymmetry, inversionSymmetry]
  rw [one_add_neg_inv_mul_div_sub_one hx he, inv_mul_mul_cancel_left hx]; field_simp; ring

lemma secondFibration_ne_zero {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : secondFibration u ≠ 0 := by
  obtain ⟨x, s⟩ := u
  obtain ⟨hx, hs, he, hd, hs', hxs⟩ := factors_ne_zero_of_mem_genericLocus hu
  simp only [secondFibration]
  exact div_ne_zero (neg_ne_zero.2 hd) (mul_ne_zero hs hxs)

lemma secondFibration_deckInvolution {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : secondFibration (deckInvolution u) = secondFibration u := by
  obtain ⟨x, s⟩ := u
  obtain ⟨hx, hs, he, hd, hs', hxs⟩ := factors_ne_zero_of_mem_genericLocus hu
  simp only [secondFibration, deckInvolution]
  rw [deckInvolution_one_add_mul_sub_one hd, deckInvolution_sub_one hd, deckInvolution_mul_sub_one hd]; field_simp; ring

lemma secondFibration_inversionSymmetry {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : secondFibration (inversionSymmetry u) = secondFibration u := by
  obtain ⟨x, s⟩ := u
  obtain ⟨hx, hs, he, hd, hs', hxs⟩ := factors_ne_zero_of_mem_genericLocus hu
  simp only [secondFibration, inversionSymmetry]
  rw [one_add_inv_mul_mul_eq hx, inv_mul_mul_cancel_left hx, mul_comm (x * s - 1)]

lemma secondFibration_negationSymmetry {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : secondFibration (negationSymmetry u) = (secondFibration u)⁻¹ := by
  obtain ⟨x, s⟩ := u
  obtain ⟨hx, hs, he, hd, hs', hxs⟩ := factors_ne_zero_of_mem_genericLocus hu
  simp only [secondFibration, negationSymmetry]
  rw [negationSymmetry_one_add_mul_sub_one he, negationSymmetry_sub_one he, neg_mul_div_one_sub_mul_sub_one he]; field_simp; ring

lemma contDiffAt_deckInvolution {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : ContDiffAt ℝ ∞ deckInvolution u := by
  obtain ⟨x, s⟩ := u
  obtain ⟨hx, hs, he, hd, hs', hxs⟩ := factors_ne_zero_of_mem_genericLocus hu
  have h1 : ContDiffAt ℝ ∞ (fun v : ComplexTwoSpace => v.1) (x, s) := contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun v : ComplexTwoSpace => v.2) (x, s) := contDiffAt_snd
  exact h1.prodMk (contDiffAt_div h2 (((contDiffAt_const.add h1).mul h2).sub contDiffAt_const) hd)

lemma contDiffAt_negationSymmetry {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : ContDiffAt ℝ ∞ negationSymmetry u := by
  obtain ⟨x, s⟩ := u
  obtain ⟨hx, hs, he, hd, hs', hxs⟩ := factors_ne_zero_of_mem_genericLocus hu
  have h1 : ContDiffAt ℝ ∞ (fun v : ComplexTwoSpace => v.1) (x, s) := contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun v : ComplexTwoSpace => v.2) (x, s) := contDiffAt_snd
  exact h1.neg.prodMk (contDiffAt_div h2 (contDiffAt_const.sub (h1.mul h2)) he)

lemma contDiffAt_inversionSymmetry {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : ContDiffAt ℝ ∞ inversionSymmetry u := by
  obtain ⟨x, s⟩ := u
  obtain ⟨hx, hs, he, hd, hs', hxs⟩ := factors_ne_zero_of_mem_genericLocus hu
  have h1 : ContDiffAt ℝ ∞ (fun v : ComplexTwoSpace => v.1) (x, s) := contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun v : ComplexTwoSpace => v.2) (x, s) := contDiffAt_snd
  exact (h1.inv hx).prodMk (h1.mul h2)

lemma isSmoothLocalDiffeomorphAt_of_involutive (h : LocalDiffeomorphCriteria) (φ : ComplexTwoSpace → ComplexTwoSpace) (hm : MapsTo φ genericLocus genericLocus)
    (hc : ∀ v ∈ genericLocus, ContDiffAt ℝ ∞ φ v) (hi : ∀ v ∈ genericLocus, φ (φ v) = v) :
    ∀ u ∈ genericLocus, IsSmoothLocalDiffeomorphAt φ u := fun u hu =>
  h.2.1 φ φ u (Filter.eventually_of_mem (isOpen_genericLocus.mem_nhds hu) fun v hv => ⟨hc v hv, hi v hv⟩)
    (Filter.eventually_of_mem (isOpen_genericLocus.mem_nhds (hm hu)) hc)

lemma isSmoothLocalDiffeomorphAt_negSnd (h : LocalDiffeomorphCriteria) (p : ComplexTwoSpace) : IsSmoothLocalDiffeomorphAt negSnd p := by
  have hc : ContDiff ℝ ∞ negSnd := contDiff_fst.prodMk contDiff_snd.neg
  exact h.2.1 negSnd negSnd p (Filter.Eventually.of_forall fun v =>
    ⟨hc.contDiffAt, by simp [negSnd]⟩) (Filter.Eventually.of_forall fun _ => hc.contDiffAt)

end DeckInvolutionSymmetry

open DeckInvolutionSymmetry in
theorem genericLocusSymmetries [Fact LocalDiffeomorphCriteria] : GenericLocusSymmetries where
  mapsTo_genericLocus := ⟨mapsTo_deckInvolution_genericLocus, mapsTo_inversionSymmetry_genericLocus, mapsTo_negationSymmetry_genericLocus⟩
  involutive := fun _ hu => ⟨deckInvolution_deckInvolution hu, inversionSymmetry_inversionSymmetry hu, negationSymmetry_negationSymmetry hu⟩
  symmetries_commute := fun _ hu => ⟨deckInvolution_inversionSymmetry_comm hu, deckInvolution_negationSymmetry_comm hu, negationSymmetry_inversionSymmetry_eq hu⟩
  isSmoothLocalDiffeomorphAt := fun u hu =>
    ⟨isSmoothLocalDiffeomorphAt_of_involutive Fact.out deckInvolution mapsTo_deckInvolution_genericLocus (fun _ hv => contDiffAt_deckInvolution hv) (fun _ hv => deckInvolution_deckInvolution hv) u hu,
     isSmoothLocalDiffeomorphAt_of_involutive Fact.out inversionSymmetry mapsTo_inversionSymmetry_genericLocus (fun _ hv => contDiffAt_inversionSymmetry hv) (fun _ hv => inversionSymmetry_inversionSymmetry hv) u hu,
     isSmoothLocalDiffeomorphAt_of_involutive Fact.out negationSymmetry mapsTo_negationSymmetry_genericLocus (fun _ hv => contDiffAt_negationSymmetry hv) (fun _ hv => negationSymmetry_negationSymmetry hv) u hu⟩
  secondFibration_ne_zero_and_invariant := fun _ hu => ⟨secondFibration_ne_zero hu, secondFibration_deckInvolution hu, secondFibration_inversionSymmetry hu, secondFibration_negationSymmetry hu⟩
  isOpen_genericLocus := isOpen_genericLocus
  isSmoothLocalDiffeomorphAt_negSnd := isSmoothLocalDiffeomorphAt_negSnd Fact.out

instance instFactGenericLocusSymmetries [Fact LocalDiffeomorphCriteria] : Fact GenericLocusSymmetries := ⟨genericLocusSymmetries⟩

end FourManifoldQuotient
