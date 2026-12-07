import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.TransverseVectorField
import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.GlobalFlow

open scoped Manifold Topology ContDiff Bundle
open Set Filter Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {f : M → ℝ} {a b : ℝ}

def sublevelSet (f : M → ℝ) (c : ℝ) : Set M := {x | f x ≤ c}

omit [TopologicalSpace M] [T2Space M] in
@[simp] lemma mem_sublevelSet {x : M} {c : ℝ} : x ∈ sublevelSet f c ↔ f x ≤ c := Iff.rfl

structure RegularIntervalFlowData (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (f : M → ℝ) (a b : ℝ) where
  vectorField : (x : M) → TangentSpace I x
  contMDiff_vectorField : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, vectorField x⟩ : TangentBundle I M))
  directionalDeriv : M → ℝ
  mfderiv_vectorField_eq : ∀ x, mfderiv I 𝓘(ℝ, ℝ) f x (vectorField x) = directionalDeriv x
  directionalDeriv_mem_Icc : ∀ x, directionalDeriv x ∈ Icc (0 : ℝ) 1
  eventually_directionalDeriv_eq_one : ∀ᶠ x in 𝓝ˢ (f ⁻¹' Icc a b), directionalDeriv x = 1
  exists_integralCurve : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ vectorField

theorem RegularIntervalFlowData.nonempty_of_not_isCriticalPoint [FiniteDimensional ℝ E] [CompactSpace M] (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hcrit : ∀ x, f x ∈ Icc a b → ¬ IsCriticalPoint I f x) : Nonempty (RegularIntervalFlowData I f a b) := by
  have hK : IsCompact (f ⁻¹' Icc a b) := (isClosed_Icc.preimage hf.continuous).isCompact
  obtain ⟨X, hX, h1, h01, -⟩ := exists_vectorField_mfderiv_eq_one hf hK isOpen_univ
    (subset_univ _) (fun x hx => hcrit x hx)
  refine ⟨⟨X, hX, fun x => mfderiv I 𝓘(ℝ, ℝ) f x (X x), fun _ => rfl, h01, h1,
    exists_isMIntegralCurve_of_compactSpace (hX.of_le (by simp))⟩⟩

namespace RegularIntervalFlowData

variable (Φ : RegularIntervalFlowData I f a b)

def flowMap (t : ℝ) (x : M) : M := flow Φ.exists_integralCurve t x

omit [T2Space M] in
lemma contMDiff_one_vectorField : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, Φ.vectorField x⟩ : TangentBundle I M)) :=
  Φ.contMDiff_vectorField.of_le (by simp)

omit [T2Space M] in
@[simp] lemma flowMap_zero (x : M) : Φ.flowMap 0 x = x := flow_zero x

lemma flowMap_add (s t : ℝ) (x : M) : Φ.flowMap (s + t) x = Φ.flowMap s (Φ.flowMap t x) := flow_add Φ.contMDiff_one_vectorField s t x

lemma flowMap_neg_flowMap (t : ℝ) (x : M) : Φ.flowMap (-t) (Φ.flowMap t x) = x := flow_neg_flow Φ.contMDiff_one_vectorField t x

lemma flowMap_flowMap_neg (t : ℝ) (x : M) : Φ.flowMap t (Φ.flowMap (-t) x) = x := flow_flow_neg Φ.contMDiff_one_vectorField t x

variable (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
include hf

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private lemma mdifferentiable_fun : MDifferentiable I 𝓘(ℝ, ℝ) f := hf.mdifferentiable (by simp)

omit [T2Space M] in
lemma monotone_apply_flowMap (x : M) : Monotone (fun t ↦ f (Φ.flowMap t x)) :=
  monotone_flow_of_nonneg (mdifferentiable_fun hf) Φ.mfderiv_vectorField_eq (fun y => (Φ.directionalDeriv_mem_Icc y).1) x

omit [T2Space M] in
lemma apply_flowMap_le_add (x : M) {t : ℝ} (ht : 0 ≤ t) : f (Φ.flowMap t x) ≤ f x + t := by
  simpa [flowMap] using flow_le_add_mul (hc := Φ.exists_integralCurve) (mdifferentiable_fun hf) Φ.mfderiv_vectorField_eq
    (c := 1) (fun y => (Φ.directionalDeriv_mem_Icc y).2) x ht

lemma sub_le_apply_flowMap_neg (x : M) {s : ℝ} (hs : 0 ≤ s) : f x - s ≤ f (Φ.flowMap (-s) x) := by
  have := Φ.apply_flowMap_le_add hf (Φ.flowMap (-s) x) hs
  rw [← flowMap_add, add_neg_cancel, flowMap_zero] at this
  linarith

omit [T2Space M] in
lemma apply_flowMap_neg_le (x : M) {s : ℝ} (hs : 0 ≤ s) : f (Φ.flowMap (-s) x) ≤ f x := by
  have := Φ.monotone_apply_flowMap hf x (neg_nonpos.2 hs)
  simpa using this

theorem apply_flowMap_neg_eq_sub (x : M) (hx : f x ∈ Icc a b) {s : ℝ} (hs : s ∈ Icc 0 (f x - a)) :
    f (Φ.flowMap (-s) x) = f x - s := by
  have hW := Φ.eventually_directionalDeriv_eq_one
  rw [eventually_nhdsSet_iff_forall] at hW
  have hstay : ∀ r ∈ uIcc 0 (-s), f (Φ.flowMap r x) ∈ Icc a b := by
    intro r hr
    rw [uIcc_of_ge (by linarith [hs.1] : -s ≤ 0)] at hr
    have hr0 : 0 ≤ -r := by linarith [hr.2]
    constructor
    · have := Φ.sub_le_apply_flowMap_neg hf x hr0
      rw [neg_neg] at this; linarith [hs.2, hr.1]
    · have := Φ.apply_flowMap_neg_le hf x hr0
      rw [neg_neg] at this; linarith [hx.2]
  have h1 : ∀ r ∈ uIcc 0 (-s), Φ.directionalDeriv (Φ.flowMap r x) = 1 := fun r hr =>
    (hW _ (hstay r hr)).self_of_nhds
  have := flow_eq_add_of_eq_one_on (hc := Φ.exists_integralCurve) (mdifferentiable_fun hf) Φ.mfderiv_vectorField_eq x h1
  simpa [flowMap, sub_eq_add_neg] using this

omit [T2Space M] in
theorem apply_flowMap_eq_add (y : M) (hy : a ≤ f y) {t : ℝ} (ht : 0 ≤ t) (htb : f y + t ≤ b) :
    f (Φ.flowMap t y) = f y + t := by
  have hW := Φ.eventually_directionalDeriv_eq_one
  rw [eventually_nhdsSet_iff_forall] at hW
  have hstay : ∀ r ∈ uIcc 0 t, f (Φ.flowMap r y) ∈ Icc a b := by
    intro r hr
    rw [uIcc_of_le ht] at hr
    constructor
    · have := Φ.monotone_apply_flowMap hf y hr.1
      simp only [flowMap_zero] at this; linarith
    · have := Φ.apply_flowMap_le_add hf y hr.1; linarith [hr.2]
  have h1 : ∀ r ∈ uIcc 0 t, Φ.directionalDeriv (Φ.flowMap r y) = 1 := fun r hr =>
    (hW _ (hstay r hr)).self_of_nhds
  exact flow_eq_add_of_eq_one_on (hc := Φ.exists_integralCurve) (mdifferentiable_fun hf) Φ.mfderiv_vectorField_eq y h1

theorem apply_flowMap_lower_sub_upper_le (hab : a ≤ b) (x : M) (hx : f x ≤ b) : f (Φ.flowMap (a - b) x) ≤ a := by
  by_cases hxa : f x ≤ a
  · exact le_trans (by simpa using Φ.apply_flowMap_neg_le hf x (by linarith : (0:ℝ) ≤ b - a)) hxa
  · push Not at hxa
    have h1 := Φ.apply_flowMap_neg_eq_sub hf x ⟨hxa.le, hx⟩ (s := f x - a) ⟨by linarith, le_rfl⟩
    have h2 : Φ.flowMap (a - b) x = Φ.flowMap (-(b - f x)) (Φ.flowMap (-(f x - a)) x) := by
      rw [← flowMap_add]; ring_nf
    rw [h2]
    calc f (Φ.flowMap (-(b - f x)) (Φ.flowMap (-(f x - a)) x)) ≤ f (Φ.flowMap (-(f x - a)) x) :=
          Φ.apply_flowMap_neg_le hf _ (by linarith)
      _ = a := by rw [h1]; ring

omit [T2Space M] in
theorem apply_flowMap_upper_sub_lower_le (hab : a ≤ b) (x : M) (hx : f x ≤ a) : f (Φ.flowMap (b - a) x) ≤ b :=
  le_trans (Φ.apply_flowMap_le_add hf x (by linarith)) (by linarith)

theorem apply_flowMap_lower_sub_upper_eq (hab : a ≤ b) (x : M) (hx : f x = b) : f (Φ.flowMap (a - b) x) = a := by
  have := Φ.apply_flowMap_neg_eq_sub hf x ⟨by linarith, hx.le⟩ (s := b - a) ⟨by linarith, by linarith⟩
  rw [show -(b - a) = a - b by ring] at this
  linarith

omit [T2Space M] in
theorem apply_flowMap_upper_sub_lower_eq (hab : a ≤ b) (x : M) (hx : f x = a) : f (Φ.flowMap (b - a) x) = b := by
  have := Φ.apply_flowMap_eq_add hf x hx.ge (t := b - a) (by linarith) (by linarith)
  linarith

def sublevelSetEquiv (hab : a ≤ b) : sublevelSet f b ≃ sublevelSet f a where
  toFun x := ⟨Φ.flowMap (a - b) x, Φ.apply_flowMap_lower_sub_upper_le hf hab x x.2⟩
  invFun y := ⟨Φ.flowMap (b - a) y, Φ.apply_flowMap_upper_sub_lower_le hf hab y y.2⟩
  left_inv x := by
    ext; simp only
    rw [show b - a = -(a - b) by ring, flowMap_neg_flowMap]
  right_inv y := by
    ext; simp only
    rw [show a - b = -(b - a) by ring, flowMap_neg_flowMap]

@[simp] lemma sublevelSetEquiv_apply (hab : a ≤ b) (x : sublevelSet f b) :
    (Φ.sublevelSetEquiv hf hab x : M) = Φ.flowMap (a - b) x := rfl

@[simp] lemma sublevelSetEquiv_symm_apply (hab : a ≤ b) (y : sublevelSet f a) :
    ((Φ.sublevelSetEquiv hf hab).symm y : M) = Φ.flowMap (b - a) y := rfl

def levelSetEquiv (hab : a ≤ b) : f ⁻¹' {b} ≃ f ⁻¹' {a} where
  toFun x := ⟨Φ.flowMap (a - b) x, Φ.apply_flowMap_lower_sub_upper_eq hf hab x x.2⟩
  invFun y := ⟨Φ.flowMap (b - a) y, Φ.apply_flowMap_upper_sub_lower_eq hf hab y y.2⟩
  left_inv x := by
    ext; simp only
    rw [show b - a = -(a - b) by ring, flowMap_neg_flowMap]
  right_inv y := by
    ext; simp only
    rw [show a - b = -(b - a) by ring, flowMap_neg_flowMap]

def levelSetProdIccEquiv : (f ⁻¹' {a}) × Icc (0 : ℝ) (b - a) ≃ f ⁻¹' Icc a b where
  toFun p := ⟨Φ.flowMap p.2 p.1, by
    have hy : f (p.1 : M) = a := p.1.2
    have hs := p.2.2
    have h := Φ.apply_flowMap_eq_add hf p.1 hy.ge hs.1 (by linarith [hs.2])
    rw [mem_preimage, mem_Icc]; constructor <;> linarith [hs.1, hs.2]⟩
  invFun x := (⟨Φ.flowMap (-(f x - a)) x, by
      have := Φ.apply_flowMap_neg_eq_sub hf x x.2 (s := f x - a) ⟨by linarith [x.2.1], le_rfl⟩
      simp only [mem_preimage, mem_singleton_iff]; linarith⟩,
    ⟨f x - a, by constructor <;> linarith [x.2.1, x.2.2]⟩)
  left_inv p := by
    obtain ⟨y, s⟩ := p
    have hy : f (y : M) = a := y.2
    have h := Φ.apply_flowMap_eq_add hf y hy.ge s.2.1 (by linarith [s.2.2])
    have hs : f (Φ.flowMap s y) - a = s := by linarith
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show Φ.flowMap (-(f (Φ.flowMap s y) - a)) (Φ.flowMap s y) = y
      rw [hs, flowMap_neg_flowMap]
    · show f (Φ.flowMap s y) - a = s
      exact hs
  right_inv x := Subtype.ext (Φ.flowMap_flowMap_neg (f x - a) x)

end RegularIntervalFlowData

end ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow
