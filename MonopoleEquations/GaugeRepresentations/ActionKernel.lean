import MonopoleEquations.GaugeRepresentations.ConjugationLiftsAndKernels
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace ActionKernel

theorem rightMatrixAction_eq_one_iff {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → ι → ℍ) :
    QuaternionInnerProductSpace.rightMatrixAction M = 1 ↔ ∀ i j, M i j = if i = j then 1 else 0 := by
  constructor
  · intro h i j
    have := congrArg (fun f : QuaternionInnerProductSpace ι →L[ℝ] QuaternionInnerProductSpace ι => f (WithLp.toLp 2 (Pi.single j (1 : ℍ))) i) h
    simpa [QuaternionInnerProductSpace.rightMatrixAction, Pi.single_apply, eq_comm] using this
  · intro h
    refine ContinuousLinearMap.ext fun v => ?_
    apply PiLp.ext; intro i
    simp [QuaternionInnerProductSpace.rightMatrixAction, h]

theorem blockDiagonal_eq_one_iff {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (M : ι → ι → ℍ) (N : κ → κ → ℍ) :
    (∀ i j, blockDiagonal M N i j = if i = j then 1 else 0) ↔
      (∀ i j, M i j = if i = j then 1 else 0) ∧ ∀ i j, N i j = if i = j then 1 else 0 := by
  constructor
  · intro h
    exact ⟨fun i j => by simpa [blockDiagonal] using h (.inl i) (.inl j),
      fun i j => by simpa [blockDiagonal] using h (.inr i) (.inr j)⟩
  · rintro ⟨hM, hN⟩ (i | i) (j | j) <;> simp [blockDiagonal, hM, hN]

theorem isSign_of_mul_self_eq_one {e : ℝ} (h : e * e = 1) : IsSign e := by
  have : (e - 1) * (e + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

theorem mul_self_eq_one_of_isSign {e : ℝ} (he : IsSign e) : e * e = 1 := by
  rcases he with rfl | rfl <;> norm_num

theorem conjImMatrix_ofReal (e : ℝ) (k l : Fin 3) : conjImMatrix (e : ℍ) k l = if k = l then e * e else 0 := by
  fin_cases k <;> fin_cases l <;> simp [conjImMatrix, imCoords, imaginaryUnits, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul]

theorem complexMulMatrix_ofReal (e : ℝ) (a b : Fin 2) : complexMulMatrix (e : ℂ) a b = if a = b then e else 0 := by
  fin_cases a <;> fin_cases b <;> simp [complexMulMatrix]

theorem leftRightMulMatrix_ofReal (e f : ℝ) (m n : Fin 4) : leftRightMulMatrix (e : ℍ) (f : ℍ) m n = if m = n then e * f else 0 := by
  fin_cases m <;> fin_cases n <;> simp [leftRightMulMatrix, quaternionCoords, quaternionBasis, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul]

theorem bifundamentalMatrix_sign_eq_one {e₁ e₂ : ℝ} (h1 : IsSign e₁) (h2 : IsSign e₂) :
    ∀ i j, bifundamentalMatrix (e₁ : ℍ) (e₂ : ℍ) (e₁ : ℂ) i j = if i = j then 1 else 0 := by
  rintro ⟨a, k⟩ ⟨b, l⟩
  simp only [bifundamentalMatrix, complexMulMatrix_ofReal, conjImMatrix_ofReal, Quaternion.star_coe, mul_self_eq_one_of_isSign h2, Prod.mk.injEq]
  by_cases hab : a = b <;> by_cases hkl : k = l <;>
    simp [hab, hkl, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, mul_self_eq_one_of_isSign h1]

theorem doubletMatrix_sign_eq_one {e : ℝ} (he : IsSign e) :
    ∀ a b, doubletMatrix (e : ℍ) (e : ℂ) a b = if a = b then 1 else 0 := by
  intro a b
  simp only [doubletMatrix, complexMulMatrix_ofReal, Quaternion.star_coe]
  by_cases hab : a = b <;>
    simp [hab, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, mul_self_eq_one_of_isSign he]

theorem trifundamentalHalfMatrix_sign_eq_one {e₁ e₂ : ℝ} (h1 : IsSign e₁) (h2 : IsSign e₂) :
    ∀ m n, trifundamentalHalfMatrix (e₁ : ℍ) (e₂ : ℍ) ((e₁ * e₂ : ℝ) : ℍ) m n = if m = n then 1 else 0 := by
  intro m n
  simp only [trifundamentalHalfMatrix, leftRightMulMatrix_ofReal, Quaternion.star_coe]
  have : e₂ * (e₁ * e₂) * e₁ = 1 := by
    calc e₂ * (e₁ * e₂) * e₁ = (e₁ * e₁) * (e₂ * e₂) := by ring
      _ = 1 := by rw [mul_self_eq_one_of_isSign h1, mul_self_eq_one_of_isSign h2, one_mul]
  by_cases hmn : m = n <;>
    simp [hmn, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, this]

theorem eq_of_doubletMatrix_eq_one {e : ℝ} {z : ℂ} (he : IsSign e)
    (h : ∀ a b, doubletMatrix (e : ℍ) z a b = if a = b then 1 else 0) : z = e := by
  have h00 := congrArg (fun q : ℍ => q.re) (h 0 0)
  have h10 := congrArg (fun q : ℍ => q.re) (h 1 0)
  simp [doubletMatrix, complexMulMatrix] at h00 h10
  have hs := mul_self_eq_one_of_isSign he
  apply Complex.ext
  · simp
    calc z.re = z.re * e * e := by rw [mul_assoc, hs, mul_one]
      _ = e := by rw [h00, one_mul]
  · simp
    rcases h10 with h | h
    · exact h
    · rw [h] at hs; norm_num at hs

theorem eq_of_trifundamentalHalfMatrix_eq_one {e₁ e₂ : ℝ} {g : ℍ} (h1 : IsSign e₁) (h2 : IsSign e₂)
    (h : ∀ m n, trifundamentalHalfMatrix (e₁ : ℍ) (e₂ : ℍ) g m n = if m = n then 1 else 0) : g = ((e₁ * e₂ : ℝ) : ℍ) := by
  have h0 := congrArg (fun q : ℍ => q.re) (h 0 0)
  have h1' := congrArg (fun q : ℍ => q.re) (h 1 0)
  have h2' := congrArg (fun q : ℍ => q.re) (h 2 0)
  have h3' := congrArg (fun q : ℍ => q.re) (h 3 0)
  simp [trifundamentalHalfMatrix, leftRightMulMatrix, quaternionCoords, quaternionBasis, Quaternion.coe_mul_eq_smul] at h0 h1' h2' h3'
  have n1 : e₁ ≠ 0 := by intro h; have := mul_self_eq_one_of_isSign h1; rw [h] at this; norm_num at this
  have n2 : e₂ ≠ 0 := by intro h; have := mul_self_eq_one_of_isSign h2; rw [h] at this; norm_num at this
  simp only [n1, n2, false_or, or_false] at h1' h2' h3'
  have s1 := mul_self_eq_one_of_isSign h1
  have s2 := mul_self_eq_one_of_isSign h2
  ext <;> simp [h1', h2', h3']
  linear_combination (e₁ * e₂) * h0 - g.re * e₂ * e₂ * s1 - g.re * s2

theorem exists_sign_of_bifundamentalMatrix_eq_one [Fact ConjImMatrixKernelSign] {g₁ g₂ : ℍ} {z : ℂ} (hg1 : ‖g₁‖ = 1) (hg2 : ‖g₂‖ = 1) (hz : ‖z‖ = 1)
    (h : ∀ i j, bifundamentalMatrix g₁ g₂ z i j = if i = j then 1 else 0) :
    ∃ e₁ e₂ : ℝ, IsSign e₁ ∧ IsSign e₂ ∧ g₁ = e₁ ∧ g₂ = e₂ ∧ z = e₁ := by
  have hr : ∀ a b k l, complexMulMatrix z a b * conjImMatrix g₂ k l * g₁.re = if a = b ∧ k = l then 1 else 0 := by
    intro a b k l
    have := congrArg (fun q : ℍ => q.re) (h (a, k) (b, l))
    have e2 : ((complexMulMatrix z a b * conjImMatrix g₂ k l) • star g₁).re = complexMulMatrix z a b * conjImMatrix g₂ k l * g₁.re := by simp
    simp only [bifundamentalMatrix, Prod.mk.injEq] at this
    rw [e2] at this; rw [this]; split_ifs <;> simp
  have h00 := hr 0 0 0 0
  simp [complexMulMatrix] at h00
  have nz1 : z.re ≠ 0 := by intro h0; rw [h0] at h00; simp at h00
  have nz2 : conjImMatrix g₂ 0 0 ≠ 0 := by intro h0; rw [h0] at h00; simp at h00
  have nz3 : g₁.re ≠ 0 := by intro h0; rw [h0] at h00; simp at h00
  have hi := congrArg (fun q : ℍ => q.imI) (h (0, 0) (0, 0))
  have hj := congrArg (fun q : ℍ => q.imJ) (h (0, 0) (0, 0))
  have hk := congrArg (fun q : ℍ => q.imK) (h (0, 0) (0, 0))
  simp [bifundamentalMatrix, complexMulMatrix, nz1, nz2] at hi hj hk
  have hs1 : g₁.re * g₁.re = 1 := by
    have := quaternion_norm_sq_eq_coords g₁; rw [hg1, hi, hj, hk] at this; linarith
  have hg₁ : g₁ = (g₁.re : ℍ) := by ext <;> simp [hi, hj, hk]
  have h10 := hr 1 0 0 0
  simp [complexMulMatrix, nz2, nz3] at h10
  have hzz : z.re * z.re = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply, h10] at this; linarith
  set c := z.re * g₁.re with hcdef
  have hcc : c * c = 1 := by
    calc c * c = (z.re * z.re) * (g₁.re * g₁.re) := by rw [hcdef]; ring
      _ = 1 := by rw [hzz, hs1, one_mul]
  have hA : ∀ k l, conjImMatrix g₂ k l = if k = l then c else 0 := by
    intro k l
    have := hr 0 0 k l
    simp [complexMulMatrix] at this
    by_cases hkl : k = l
    · simp only [hkl, if_true] at this ⊢
      linear_combination c * this - conjImMatrix g₂ l l * hcc
    · simp only [hkl, if_false] at this ⊢
      linear_combination c * this - conjImMatrix g₂ k l * hcc
  obtain ⟨-, hdet, hiff⟩ := (Fact.out : ConjImMatrixKernelSign) g₂ hg2
  rw [Matrix.det_fin_three] at hdet
  simp [Matrix.of_apply, hA] at hdet
  have hc1 : c = 1 := by
    calc c = c * (c * c) := by rw [hcc, mul_one]
      _ = 1 := by linear_combination hdet
  have hid : ∀ k l, conjImMatrix g₂ k l = if k = l then 1 else 0 := by
    intro k l; rw [hA, hc1]
  have hzre : z.re = g₁.re := by
    rw [hcdef] at hc1
    linear_combination g₁.re * hc1 - z.re * hs1
  have hzv : z = (g₁.re : ℂ) := by
    apply Complex.ext <;> simp [hzre, h10]
  rcases hiff.1 hid with h2 | h2
  · exact ⟨g₁.re, 1, isSign_of_mul_self_eq_one hs1, Or.inl rfl, hg₁, by simp [h2], hzv⟩
  · exact ⟨g₁.re, -1, isSign_of_mul_self_eq_one hs1, Or.inr rfl, hg₁, by simp [h2], hzv⟩

theorem eq_centralElement_iff_two_one (g : GaugeAmbientAlgebra 2 1) (e₁ e₂ : ℝ) :
    g = centralElement ![e₁, e₂] ![(e₁ : ℂ)] ↔ g.1 0 = e₁ ∧ g.1 1 = e₂ ∧ g.2 0 = e₁ := by
  constructor
  · rintro rfl; simp [centralElement]
  · rintro ⟨h0, h1, h2⟩
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · fin_cases a <;> simp [centralElement, h0, h1]
    · fin_cases b; simp [centralElement, h2]

theorem eq_centralElement_iff_two_two (g : GaugeAmbientAlgebra 2 2) (e₁ e₂ : ℝ) (z₀ z₁ : ℂ) :
    g = centralElement ![e₁, e₂] ![z₀, z₁] ↔ g.1 0 = e₁ ∧ g.1 1 = e₂ ∧ g.2 0 = z₀ ∧ g.2 1 = z₁ := by
  constructor
  · rintro rfl; simp [centralElement]
  · rintro ⟨h0, h1, h2, h3⟩
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · fin_cases a <;> simp [centralElement, h0, h1]
    · fin_cases b <;> simp [centralElement, h2, h3]

theorem eq_centralElement_iff_three_one (g : GaugeAmbientAlgebra 3 1) (e₁ e₂ e₃ : ℝ) :
    g = centralElement ![e₁, e₂, e₃] ![(e₁ : ℂ)] ↔ g.1 0 = e₁ ∧ g.1 1 = e₂ ∧ g.1 2 = e₃ ∧ g.2 0 = e₁ := by
  constructor
  · rintro rfl; simp [centralElement]
  · rintro ⟨h0, h1, h2, h3⟩
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · fin_cases a <;> simp [centralElement, h0, h1, h2]
    · fin_cases b; simp [centralElement, h3]

end ActionKernel
open ActionKernel

theorem bifundamentalRepKernel_holds [Fact ConjImMatrixKernelSign] : BifundamentalRepKernel := by
  intro g hg
  rw [mem_unitary_iff] at hg
  rw [show bifundamentalRep.groupAction g = QuaternionInnerProductSpace.rightMatrixAction (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) from rfl, rightMatrixAction_eq_one_iff]
  simp only [eq_centralElement_iff_two_one]
  constructor
  · intro h
    obtain ⟨e₁, e₂, h1, h2, ha, hb, hc⟩ := exists_sign_of_bifundamentalMatrix_eq_one (hg.1 0) (hg.1 1) (hg.2 0) h
    exact ⟨e₁, e₂, h1, h2, ha, hb, hc⟩
  · rintro ⟨e₁, e₂, h1, h2, ha, hb, hc⟩
    rw [ha, hb, hc]; exact bifundamentalMatrix_sign_eq_one h1 h2

theorem bifundamentalDoubletFirstRepKernel_holds [Fact ConjImMatrixKernelSign] : BifundamentalDoubletFirstRepKernel := by
  intro g hg
  rw [mem_unitary_iff] at hg
  rw [show bifundamentalDoubletFirstRep.groupAction g = QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (doubletMatrix (g.1 0) (g.2 1))) from rfl,
    rightMatrixAction_eq_one_iff, blockDiagonal_eq_one_iff]
  simp only [eq_centralElement_iff_two_two]
  constructor
  · rintro ⟨hR, hX⟩
    obtain ⟨e₁, e₂, h1, h2, ha, hb, hc⟩ := exists_sign_of_bifundamentalMatrix_eq_one (hg.1 0) (hg.1 1) (hg.2 0) hR
    rw [ha] at hX
    exact ⟨e₁, e₂, h1, h2, ha, hb, hc, eq_of_doubletMatrix_eq_one h1 hX⟩
  · rintro ⟨e₁, e₂, h1, h2, ha, hb, hc, hd⟩
    rw [ha, hb, hc, hd]; exact ⟨bifundamentalMatrix_sign_eq_one h1 h2, doubletMatrix_sign_eq_one h1⟩

theorem bifundamentalDoubletSecondRepKernel_holds [Fact ConjImMatrixKernelSign] : BifundamentalDoubletSecondRepKernel := by
  intro g hg
  rw [mem_unitary_iff] at hg
  rw [show bifundamentalDoubletSecondRep.groupAction g = QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (doubletMatrix (g.1 1) (g.2 1))) from rfl,
    rightMatrixAction_eq_one_iff, blockDiagonal_eq_one_iff]
  simp only [eq_centralElement_iff_two_two]
  constructor
  · rintro ⟨hR, hX⟩
    obtain ⟨e₁, e₂, h1, h2, ha, hb, hc⟩ := exists_sign_of_bifundamentalMatrix_eq_one (hg.1 0) (hg.1 1) (hg.2 0) hR
    rw [hb] at hX
    exact ⟨e₁, e₂, h1, h2, ha, hb, hc, eq_of_doubletMatrix_eq_one h2 hX⟩
  · rintro ⟨e₁, e₂, h1, h2, ha, hb, hc, hd⟩
    rw [ha, hb, hc, hd]; exact ⟨bifundamentalMatrix_sign_eq_one h1 h2, doubletMatrix_sign_eq_one h2⟩

theorem bifundamentalTrifundamentalRepKernel_holds [Fact ConjImMatrixKernelSign] : BifundamentalTrifundamentalRepKernel := by
  intro g hg
  rw [mem_unitary_iff] at hg
  rw [show bifundamentalTrifundamentalRep.groupAction g = QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (trifundamentalHalfMatrix (g.1 0) (g.1 1) (g.1 2))) from rfl,
    rightMatrixAction_eq_one_iff, blockDiagonal_eq_one_iff]
  simp only [eq_centralElement_iff_three_one]
  constructor
  · rintro ⟨hR, hA⟩
    obtain ⟨e₁, e₂, h1, h2, ha, hb, hc⟩ := exists_sign_of_bifundamentalMatrix_eq_one (hg.1 0) (hg.1 1) (hg.2 0) hR
    rw [ha, hb] at hA
    exact ⟨e₁, e₂, h1, h2, ha, hb, eq_of_trifundamentalHalfMatrix_eq_one h1 h2 hA, hc⟩
  · rintro ⟨e₁, e₂, h1, h2, ha, hb, hc, hd⟩
    rw [ha, hb, hc, hd]; exact ⟨bifundamentalMatrix_sign_eq_one h1 h2, trifundamentalHalfMatrix_sign_eq_one h1 h2⟩

instance instFactBifundamentalRepKernel [Fact ConjImMatrixKernelSign] : Fact BifundamentalRepKernel := ⟨bifundamentalRepKernel_holds⟩
instance instFactBifundamentalDoubletFirstRepKernel [Fact ConjImMatrixKernelSign] : Fact BifundamentalDoubletFirstRepKernel := ⟨bifundamentalDoubletFirstRepKernel_holds⟩
instance instFactBifundamentalDoubletSecondRepKernel [Fact ConjImMatrixKernelSign] : Fact BifundamentalDoubletSecondRepKernel := ⟨bifundamentalDoubletSecondRepKernel_holds⟩
instance instFactBifundamentalTrifundamentalRepKernel [Fact ConjImMatrixKernelSign] : Fact BifundamentalTrifundamentalRepKernel := ⟨bifundamentalTrifundamentalRepKernel_holds⟩

end MonopoleEquations
