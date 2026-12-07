import MonopoleEquations.QuotientGluingModel.NonposHeightPreimages
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.SectorChartSurjectivity

theorem contDiffAt_div {f g : ComplexTwoSpace → ℂ} {v : ComplexTwoSpace} (hf : ContDiffAt ℝ ∞ f v) (hg : ContDiffAt ℝ ∞ g v)
    (h : g v ≠ 0) : ContDiffAt ℝ ∞ (fun x => f x / g x) v := by
  simp only [div_eq_mul_inv]; exact hf.mul (hg.inv h)
theorem contDiffAt_conj {f : ComplexTwoSpace → ℂ} {v : ComplexTwoSpace} (hf : ContDiffAt ℝ ∞ f v) :
    ContDiffAt ℝ ∞ (fun x => conj (f x)) v :=
  Complex.conjCLE.contDiff.contDiffAt.comp v hf
attribute [local fun_prop] contDiffAt_div contDiffAt_conj

theorem isSmoothLocalDiffeomorphAt_of_leftInverse [Fact FourManifoldQuotient.LocalDiffeomorphCriteria] (F G : ComplexTwoSpace → ComplexTwoSpace) (p : ComplexTwoSpace) (O O' : Set ComplexTwoSpace) (hO : IsOpen O)
    (hO' : IsOpen O') (hp : p ∈ O) (hFp : F p ∈ O') (hF : ∀ v ∈ O, ContDiffAt ℝ ∞ F v)
    (hGF : ∀ v ∈ O, G (F v) = v) (hG : ∀ w ∈ O', ContDiffAt ℝ ∞ G w) : IsSmoothLocalDiffeomorphAt F p :=
  (Fact.out : FourManifoldQuotient.LocalDiffeomorphCriteria).2.1 F G p
    (Filter.eventually_of_mem (hO.mem_nhds hp) fun v hv => ⟨hF v hv, hGF v hv⟩)
    (Filter.eventually_of_mem (hO'.mem_nhds hFp) hG)

theorem add_one_ne_zero_of_localCoordAtOne_ne_zero {w : ℂ} (h : localCoordAtOne w ≠ 0) : w + 1 ≠ 0 := by
  intro h'; apply h; unfold localCoordAtOne; rw [h', div_zero]
theorem ne_zero_and_two_sub_ne_zero_of_transitionAtZero_ne_zero {w : ℂ} (h : transitionAtZero w ≠ 0) : w ≠ 0 ∧ 2 - w ≠ 0 := by
  constructor
  · intro h'; apply h; unfold transitionAtZero; rw [h']; simp
  · intro h'; apply h; unfold transitionAtZero; rw [h', div_zero]
theorem two_mul_sub_one_ne_zero_of_transitionAtInfinity_ne_zero {w : ℂ} (h : transitionAtInfinity w ≠ 0) : 2 * w - 1 ≠ 0 := by
  intro h'; apply h; unfold transitionAtInfinity; rw [h', div_zero]
theorem two_sub_localCoordAtOne_eq_four_div (w : ℂ) (h : w + 1 ≠ 0) : 2 - localCoordAtOne w = 4 / (w + 1) := by
  unfold localCoordAtOne; field_simp; ring
theorem two_add_localCoordAtOne_div_two_sub (w : ℂ) (h : w + 1 ≠ 0) : (2 + localCoordAtOne w) / (2 - localCoordAtOne w) = w := by
  rw [two_sub_localCoordAtOne_eq_four_div w h]; unfold localCoordAtOne; field_simp; ring
theorem two_add_transitionAtZero (w : ℂ) (h : 2 - w ≠ 0) : 2 + transitionAtZero w = 4 / (2 - w) := by
  unfold transitionAtZero; field_simp; ring
theorem two_mul_transitionAtZero_div_two_add (w : ℂ) (h : 2 - w ≠ 0) : 2 * transitionAtZero w / (2 + transitionAtZero w) = w := by
  rw [two_add_transitionAtZero w h]; unfold transitionAtZero; field_simp; ring
theorem two_add_transitionAtInfinity_div_two_mul (w : ℂ) (h : 2 * w - 1 ≠ 0) : (2 + transitionAtInfinity w) / (2 * transitionAtInfinity w) = w := by
  unfold transitionAtInfinity; field_simp; ring
theorem ofReal_mul_div_ofReal {Q : ℝ} (x : ℂ) (h : (Q : ℂ) ≠ 0) : (Q : ℂ) * (x / Q) = x := by field_simp

theorem isSmoothLocalDiffeomorphAt_div_localCoordAtOne [Fact FourManifoldQuotient.LocalDiffeomorphCriteria] (Q : ℝ) (hQ : (Q : ℂ) ≠ 0) (p : ComplexTwoSpace) (hp : localCoordAtOne p.2 ≠ 0) :
    IsSmoothLocalDiffeomorphAt (fun p : ComplexTwoSpace => (p.1 / (Q : ℂ), localCoordAtOne p.2 / (Q : ℂ))) p := by
  have hp1 : p.2 + 1 ≠ 0 := add_one_ne_zero_of_localCoordAtOne_ne_zero hp
  refine isSmoothLocalDiffeomorphAt_of_leftInverse _ (fun κ : ComplexTwoSpace => ((Q : ℂ) * κ.1, (2 + Q * κ.2) / (2 - Q * κ.2))) p
    {v | v.2 + 1 ≠ 0} {κ | 2 - (Q : ℂ) * κ.2 ≠ 0} (isOpen_ne_fun (by fun_prop) (by fun_prop))
    (isOpen_ne_fun (by fun_prop) (by fun_prop)) hp1 ?_ ?_ ?_ ?_
  · show 2 - (Q : ℂ) * (localCoordAtOne p.2 / Q) ≠ 0
    rw [ofReal_mul_div_ofReal _ hQ, two_sub_localCoordAtOne_eq_four_div _ hp1]; exact div_ne_zero (by norm_num) hp1
  · intro v hv; have hv' : v.2 + 1 ≠ 0 := hv
    unfold localCoordAtOne; fun_prop (disch := assumption)
  · intro v hv; have hv' : v.2 + 1 ≠ 0 := hv
    simp only; rw [ofReal_mul_div_ofReal _ hQ, ofReal_mul_div_ofReal _ hQ, two_add_localCoordAtOne_div_two_sub _ hv']
  · intro w hw; have hw' : 2 - (Q : ℂ) * w.2 ≠ 0 := hw
    fun_prop (disch := assumption)

theorem isOpen_setOf_ne_zero_ne_zero_two_sub_ne_zero : IsOpen {v : ComplexTwoSpace | v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ 2 - v.2 ≠ 0} :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun continuous_snd continuous_const).inter
      (isOpen_ne_fun (by fun_prop) continuous_const))
theorem transitionAtZero_ne_zero {w : ℂ} (h2 : w ≠ 0) (h3 : 2 - w ≠ 0) : transitionAtZero w ≠ 0 := by
  unfold transitionAtZero; exact div_ne_zero (mul_ne_zero two_ne_zero h2) h3
theorem neg_div_mul_neg_div_mul {q Q : ℝ} (hq : (q : ℂ) ≠ 0) (hQ : (Q : ℂ) ≠ 0) {x : ℂ} (hx : x ≠ 0) :
    -(q : ℂ) / (Q * (-(q : ℂ) / (Q * x))) = x := by field_simp

theorem isSmoothLocalDiffeomorphAt_monomialChart_transitionAtZero [Fact FourManifoldQuotient.LocalDiffeomorphCriteria] (q Q : ℝ) (hq : (q : ℂ) ≠ 0) (hQ : (Q : ℂ) ≠ 0) (p : ComplexTwoSpace)
    (hk1 : -(q : ℂ) / (Q * p.1) ≠ 0) (hk2 : (q : ℂ) ^ 2 / (Q * p.1 ^ 2 * transitionAtZero p.2) ≠ 0) :
    IsSmoothLocalDiffeomorphAt (fun p : ComplexTwoSpace => (-(q : ℂ) / (Q * p.1), (q : ℂ) ^ 2 / (Q * p.1 ^ 2 * transitionAtZero p.2))) p := by
  have hp1 : p.1 ≠ 0 := by intro h; apply hk1; simp [h]
  have hv : transitionAtZero p.2 ≠ 0 := by intro h; apply hk2; simp [h]
  obtain ⟨hp2, hp3⟩ := ne_zero_and_two_sub_ne_zero_of_transitionAtZero_ne_zero hv
  have key : ∀ v : ComplexTwoSpace, v.1 ≠ 0 → transitionAtZero v.2 ≠ 0 →
      (Q : ℂ) * (-(q : ℂ) / (Q * v.1)) ^ 2 / ((q : ℂ) ^ 2 / (Q * v.1 ^ 2 * transitionAtZero v.2)) = transitionAtZero v.2 := by
    intro v h1 h2; field_simp
  refine isSmoothLocalDiffeomorphAt_of_leftInverse _ (fun κ : ComplexTwoSpace => (-(q : ℂ) / (Q * κ.1),
      2 * (Q * κ.1 ^ 2 / κ.2) / (2 + Q * κ.1 ^ 2 / κ.2))) p
    {v | v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ 2 - v.2 ≠ 0} {κ | κ.1 ≠ 0 ∧ κ.2 ≠ 0 ∧ 2 * κ.2 + Q * κ.1 ^ 2 ≠ 0}
    isOpen_setOf_ne_zero_ne_zero_two_sub_ne_zero ((isOpen_ne_fun continuous_fst continuous_const).inter
      ((isOpen_ne_fun continuous_snd continuous_const).inter
        (isOpen_ne_fun (by fun_prop) continuous_const))) ⟨hp1, hp2, hp3⟩ ?_ ?_ ?_ ?_
  · refine ⟨hk1, hk2, ?_⟩
    show 2 * ((q : ℂ) ^ 2 / (Q * p.1 ^ 2 * transitionAtZero p.2)) + Q * (-(q : ℂ) / (Q * p.1)) ^ 2 ≠ 0
    have e : 2 * ((q : ℂ) ^ 2 / (Q * p.1 ^ 2 * transitionAtZero p.2)) + Q * (-(q : ℂ) / (Q * p.1)) ^ 2 =
        ((q : ℂ) ^ 2 / (Q * p.1 ^ 2 * transitionAtZero p.2)) * (2 + transitionAtZero p.2) := by field_simp
    rw [e, two_add_transitionAtZero _ hp3]; exact mul_ne_zero hk2 (div_ne_zero (by norm_num) hp3)
  · intro v hv; obtain ⟨h1, h2, h3⟩ := hv
    have h5 : (Q : ℂ) * v.1 ≠ 0 := mul_ne_zero hQ h1
    have h6 : (Q : ℂ) * v.1 ^ 2 * (2 * v.2 / (2 - v.2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hQ (pow_ne_zero 2 h1)) (transitionAtZero_ne_zero h2 h3)
    unfold transitionAtZero; fun_prop (disch := assumption)
  · intro v hv; obtain ⟨h1, h2, h3⟩ := hv
    refine Prod.ext ?_ ?_
    · exact neg_div_mul_neg_div_mul hq hQ h1
    · show 2 * _ / (2 + _) = v.2
      rw [key v h1 (transitionAtZero_ne_zero h2 h3), two_mul_transitionAtZero_div_two_add _ h3]
  · intro w hw; obtain ⟨h1, h2, h3⟩ := hw
    have h5 : (Q : ℂ) * w.1 ≠ 0 := mul_ne_zero hQ h1
    have h6 : 2 + (Q : ℂ) * w.1 ^ 2 / w.2 ≠ 0 := by
      rw [show 2 + (Q : ℂ) * w.1 ^ 2 / w.2 = (2 * w.2 + Q * w.1 ^ 2) / w.2 by field_simp]
      exact div_ne_zero h3 h2
    fun_prop (disch := assumption)

theorem neg_div_mul_conj_neg_div_mul_conj {q Q : ℝ} (hq : (q : ℂ) ≠ 0) (hQ : (Q : ℂ) ≠ 0) {x : ℂ} (hx : x ≠ 0) :
    -(q : ℂ) / (Q * conj (-(q : ℂ) / (Q * conj x))) = x := by
  simp only [map_div₀, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_conj]; field_simp

theorem isSmoothLocalDiffeomorphAt_conjChart_transitionAtZero [Fact FourManifoldQuotient.LocalDiffeomorphCriteria] (q Q : ℝ) (hq : (q : ℂ) ≠ 0) (hQ : (Q : ℂ) ≠ 0) (p : ComplexTwoSpace)
    (hk1 : -(q : ℂ) / (Q * conj p.1) ≠ 0) (hk2 : -conj (transitionAtZero p.2) / (Q : ℂ) ≠ 0) :
    IsSmoothLocalDiffeomorphAt (fun p : ComplexTwoSpace => (-(q : ℂ) / (Q * conj p.1), -conj (transitionAtZero p.2) / (Q : ℂ))) p := by
  have hp1 : p.1 ≠ 0 := by intro h; apply hk1; simp [h]
  have hv : transitionAtZero p.2 ≠ 0 := by intro h; apply hk2; simp [h]
  obtain ⟨hp2, hp3⟩ := ne_zero_and_two_sub_ne_zero_of_transitionAtZero_ne_zero hv
  have key : ∀ v : ComplexTwoSpace, -((Q : ℂ) * conj (-conj (transitionAtZero v.2) / (Q : ℂ))) = transitionAtZero v.2 := by
    intro v; simp only [map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_conj]; field_simp
  refine isSmoothLocalDiffeomorphAt_of_leftInverse _ (fun κ : ComplexTwoSpace => (-(q : ℂ) / (Q * conj κ.1),
      2 * -((Q : ℂ) * conj κ.2) / (2 + -((Q : ℂ) * conj κ.2)))) p
    {v | v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ 2 - v.2 ≠ 0} {κ | κ.1 ≠ 0 ∧ 2 + -((Q : ℂ) * conj κ.2) ≠ 0}
    isOpen_setOf_ne_zero_ne_zero_two_sub_ne_zero ((isOpen_ne_fun continuous_fst continuous_const).inter
        (isOpen_ne_fun (by fun_prop) continuous_const)) ⟨hp1, hp2, hp3⟩ ?_ ?_ ?_ ?_
  · refine ⟨hk1, ?_⟩
    show 2 + -((Q : ℂ) * conj (-conj (transitionAtZero p.2) / (Q : ℂ))) ≠ 0
    rw [key p, two_add_transitionAtZero _ hp3]; exact div_ne_zero (by norm_num) hp3
  · intro v hv; obtain ⟨h1, h2, h3⟩ := hv
    have h5 : (Q : ℂ) * conj v.1 ≠ 0 := mul_ne_zero hQ (conj_ne_zero_of_ne_zero h1)
    unfold transitionAtZero; fun_prop (disch := assumption)
  · intro v hv; obtain ⟨h1, h2, h3⟩ := hv
    refine Prod.ext ?_ ?_
    · exact neg_div_mul_conj_neg_div_mul_conj hq hQ h1
    · show 2 * _ / (2 + _) = v.2
      rw [key v, two_mul_transitionAtZero_div_two_add _ h3]
  · intro w hw; obtain ⟨h1, h3⟩ := hw
    have h5 : (Q : ℂ) * conj w.1 ≠ 0 := mul_ne_zero hQ (conj_ne_zero_of_ne_zero h1)
    fun_prop (disch := assumption)

theorem isSmoothLocalDiffeomorphAt_conjMonomialChart_transitionAtZero [Fact FourManifoldQuotient.LocalDiffeomorphCriteria] (q Q : ℝ) (hq : (q : ℂ) ≠ 0) (hQ : (Q : ℂ) ≠ 0) (p : ComplexTwoSpace)
    (hk1 : -(q : ℂ) / (Q * conj p.1) ≠ 0)
    (hk2 : -(q : ℂ) ^ 2 / (Q * conj p.1 ^ 2 * conj (transitionAtZero p.2)) ≠ 0) :
    IsSmoothLocalDiffeomorphAt (fun p : ComplexTwoSpace => (-(q : ℂ) / (Q * conj p.1),
      -(q : ℂ) ^ 2 / (Q * conj p.1 ^ 2 * conj (transitionAtZero p.2)))) p := by
  have hp1 : p.1 ≠ 0 := by intro h; apply hk1; simp [h]
  have hv : transitionAtZero p.2 ≠ 0 := by intro h; apply hk2; simp [h]
  obtain ⟨hp2, hp3⟩ := ne_zero_and_two_sub_ne_zero_of_transitionAtZero_ne_zero hv
  have key : ∀ v : ComplexTwoSpace, v.1 ≠ 0 → transitionAtZero v.2 ≠ 0 →
      -((Q : ℂ) * conj (-(q : ℂ) / (Q * conj v.1)) ^ 2 /
        conj (-(q : ℂ) ^ 2 / (Q * conj v.1 ^ 2 * conj (transitionAtZero v.2)))) = transitionAtZero v.2 := by
    intro v h1 h2
    simp only [map_div₀, map_neg, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj]
    field_simp
  refine isSmoothLocalDiffeomorphAt_of_leftInverse _ (fun κ : ComplexTwoSpace => (-(q : ℂ) / (Q * conj κ.1),
      2 * -((Q : ℂ) * conj κ.1 ^ 2 / conj κ.2) / (2 + -((Q : ℂ) * conj κ.1 ^ 2 / conj κ.2)))) p
    {v | v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ 2 - v.2 ≠ 0}
    {κ | κ.1 ≠ 0 ∧ κ.2 ≠ 0 ∧ 2 * conj κ.2 - Q * conj κ.1 ^ 2 ≠ 0}
    isOpen_setOf_ne_zero_ne_zero_two_sub_ne_zero ((isOpen_ne_fun continuous_fst continuous_const).inter
      ((isOpen_ne_fun continuous_snd continuous_const).inter
        (isOpen_ne_fun (by fun_prop) continuous_const))) ⟨hp1, hp2, hp3⟩ ?_ ?_ ?_ ?_
  · have hk2' : -(q : ℂ) ^ 2 / (Q * conj p.1 ^ 2 * conj (transitionAtZero p.2)) ≠ 0 := hk2
    refine ⟨hk1, fun h => hk2' h, ?_⟩
    show 2 * conj (-(q : ℂ) ^ 2 / (Q * conj p.1 ^ 2 * conj (transitionAtZero p.2))) -
      Q * conj (-(q : ℂ) / (Q * conj p.1)) ^ 2 ≠ 0
    have c2 := conj_ne_zero_of_ne_zero hk2'
    have e : 2 * conj (-(q : ℂ) ^ 2 / (Q * conj p.1 ^ 2 * conj (transitionAtZero p.2))) -
        Q * conj (-(q : ℂ) / (Q * conj p.1)) ^ 2 =
        conj (-(q : ℂ) ^ 2 / (Q * conj p.1 ^ 2 * conj (transitionAtZero p.2))) *
          (2 + -((Q : ℂ) * conj (-(q : ℂ) / (Q * conj p.1)) ^ 2 /
            conj (-(q : ℂ) ^ 2 / (Q * conj p.1 ^ 2 * conj (transitionAtZero p.2))))) := by
      field_simp; ring
    rw [e, key p hp1 hv, two_add_transitionAtZero _ hp3]; exact mul_ne_zero c2 (div_ne_zero (by norm_num) hp3)
  · intro v hv; obtain ⟨h1, h2, h3⟩ := hv
    have h5 : (Q : ℂ) * conj v.1 ≠ 0 := mul_ne_zero hQ (conj_ne_zero_of_ne_zero h1)
    have h6 : (Q : ℂ) * conj v.1 ^ 2 * conj (2 * v.2 / (2 - v.2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hQ (pow_ne_zero 2 (conj_ne_zero_of_ne_zero h1))) (conj_ne_zero_of_ne_zero (transitionAtZero_ne_zero h2 h3))
    unfold transitionAtZero; fun_prop (disch := assumption)
  · intro v hv; obtain ⟨h1, h2, h3⟩ := hv
    refine Prod.ext ?_ ?_
    · exact neg_div_mul_conj_neg_div_mul_conj hq hQ h1
    · show 2 * _ / (2 + _) = v.2
      rw [key v h1 (transitionAtZero_ne_zero h2 h3), two_mul_transitionAtZero_div_two_add _ h3]
  · intro w hw; obtain ⟨h1, h2, h3⟩ := hw
    have h5 : (Q : ℂ) * conj w.1 ≠ 0 := mul_ne_zero hQ (conj_ne_zero_of_ne_zero h1)
    have h7 : conj w.2 ≠ 0 := conj_ne_zero_of_ne_zero h2
    have h6 : 2 + -((Q : ℂ) * conj w.1 ^ 2 / conj w.2) ≠ 0 := by
      rw [show 2 + -((Q : ℂ) * conj w.1 ^ 2 / conj w.2) =
        (2 * conj w.2 - Q * conj w.1 ^ 2) / conj w.2 by field_simp; ring]
      exact div_ne_zero h3 h7
    fun_prop (disch := assumption)

theorem isSmoothLocalDiffeomorphAt_chart_transitionAtInfinity [Fact FourManifoldQuotient.LocalDiffeomorphCriteria] (q Q : ℝ) (hq : (q : ℂ) ≠ 0) (hQ : (Q : ℂ) ≠ 0) (p : ComplexTwoSpace)
    (hk1 : -(q : ℂ) / (Q * p.1) ≠ 0) (hk2 : -transitionAtInfinity p.2 / (Q : ℂ) ≠ 0) :
    IsSmoothLocalDiffeomorphAt (fun p : ComplexTwoSpace => (-(q : ℂ) / (Q * p.1), -transitionAtInfinity p.2 / (Q : ℂ))) p := by
  have hp1 : p.1 ≠ 0 := by intro h; apply hk1; simp [h]
  have hv : transitionAtInfinity p.2 ≠ 0 := by intro h; apply hk2; simp [h]
  have hp2 := two_mul_sub_one_ne_zero_of_transitionAtInfinity_ne_zero hv
  have key : ∀ v : ComplexTwoSpace, -((Q : ℂ) * (-transitionAtInfinity v.2 / (Q : ℂ))) = transitionAtInfinity v.2 := by
    intro v; field_simp
  refine isSmoothLocalDiffeomorphAt_of_leftInverse _ (fun κ : ComplexTwoSpace => (-(q : ℂ) / (Q * κ.1),
      (2 + -((Q : ℂ) * κ.2)) / (2 * -((Q : ℂ) * κ.2)))) p
    {v | v.1 ≠ 0 ∧ 2 * v.2 - 1 ≠ 0} {κ | κ.1 ≠ 0 ∧ κ.2 ≠ 0}
    ((isOpen_ne_fun continuous_fst continuous_const).inter
        (isOpen_ne_fun (by fun_prop) continuous_const))
    ((isOpen_ne_fun continuous_fst continuous_const).inter
        (isOpen_ne_fun continuous_snd continuous_const)) ⟨hp1, hp2⟩ ?_ ?_ ?_ ?_
  · refine ⟨hk1, hk2⟩
  · intro v hv; obtain ⟨h1, h2⟩ := hv
    have h5 : (Q : ℂ) * v.1 ≠ 0 := mul_ne_zero hQ h1
    unfold transitionAtInfinity; fun_prop (disch := assumption)
  · intro v hv; obtain ⟨h1, h2⟩ := hv
    refine Prod.ext ?_ ?_
    · exact neg_div_mul_neg_div_mul hq hQ h1
    · show (2 + _) / (2 * _) = v.2
      rw [key v, two_add_transitionAtInfinity_div_two_mul _ h2]
  · intro w hw; obtain ⟨h1, h2⟩ := hw
    have h5 : (Q : ℂ) * w.1 ≠ 0 := mul_ne_zero hQ h1
    have h6 : 2 * -((Q : ℂ) * w.2) ≠ 0 := mul_ne_zero two_ne_zero (neg_ne_zero.2 (mul_ne_zero hQ h2))
    fun_prop (disch := assumption)

end MonopoleEquations.SectorChartSurjectivity
