import MonopoleEquations.GaugeRepresentations.ParallelNormalFormFirstColumn
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FirstRepNormalFormClassification

def basePointMatrix : Fin 2 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1 / √2, 1 / √2]]

theorem smul_basePoint_eq_firstRepNormalForm (c : ℝ) : c • firstRepBasePoint 1 = firstRepNormalForm c (fun a m => c * basePointMatrix a m) := by
  ext i : 1
  rcases i with ⟨a, m⟩ | b
  · fin_cases a <;> fin_cases m <;> simp [firstRepBasePoint, firstRepNormalForm, basePointMatrix, smul_smul]
  · fin_cases b <;> simp [firstRepBasePoint, firstRepNormalForm] <;> ext <;> simp

theorem exists_quaternionMul_groupAction_eq_trans {v w t : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)} {p : ℍ} {g : GaugeAmbientAlgebra 2 2} (hp : ‖p‖ = 1)
    (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (h : bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g v) = w)
    (H : ∃ (p' : ℍ) (g' : GaugeAmbientAlgebra 2 2), ‖p'‖ = 1 ∧ g' ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ bifundamentalDoubletFirstRep.quaternionMul p' (bifundamentalDoubletFirstRep.groupAction g' w) = t) :
    ∃ (p : ℍ) (g : GaugeAmbientAlgebra 2 2), ‖p‖ = 1 ∧ g ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g v) = t := by
  obtain ⟨p', g', hp', hg', h'⟩ := H
  have V : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  refine ⟨p' * p, g' * g, by rw [norm_mul, hp, hp', one_mul], mul_mem hg' hg, ?_⟩
  rw [← h', ← h, V.quaternionMul_mul, V.groupAction_mul]
  have := congrArg (fun L => L (bifundamentalDoubletFirstRep.groupAction g v)) (V.groupAction_commute_quaternionMul g' p)
  simp only [ContinuousLinearMap.mul_apply] at this ⊢
  rw [this]

theorem exists_orbit_smul_basePoint_of_conjImMatrix_diag {c : ℝ} {d : Fin 2 → Fin 3 → ℝ} (hc : 0 < c) {e σ ε : ℝ} (hε : IsSign ε)
    (hx2 : d 0 2 = e * d 0 1) (hy2 : d 1 2 = e * d 1 1) (hA : d 0 0 ^ 2 + d 1 0 ^ 2 = c ^ 2)
    (hX : d 0 0 * d 0 1 + d 1 0 * d 1 1 = 0) (hY : d 0 0 * d 1 1 - d 1 0 * d 0 1 = σ * (c ^ 2 / √2))
    (f : ℍ) (hf1 : ‖f‖ = 1) (s : Fin 3 → ℝ) (hf : ∀ m n, conjImMatrix f m n = if m = n then s m else 0)
    (hs0 : s 0 * ε = 1) (hs1 : s 1 * ε * σ = 1) (hs2 : s 2 * ε * e * σ = 1) :
    ∃ (p : ℍ) (g : GaugeAmbientAlgebra 2 2), ‖p‖ = 1 ∧ g ∈ unitary (GaugeAmbientAlgebra 2 2) ∧
      bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g (firstRepNormalForm c d)) = c • firstRepBasePoint 1 := by
  have hc0 : c ≠ 0 := hc.ne'
  have ee : ε * ε = 1 := mul_self_eq_one_of_isSign hε
  set z : ℂ := ⟨ε * (d 0 0 / c), -(ε * (d 1 0 / c))⟩ with hzdef
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
    field_simp
    linear_combination (d 0 0 ^ 2 + d 1 0 ^ 2) * ee + hA
  refine ⟨1, (![1, f], ![z, 1]), norm_one, ?_, ?_⟩
  · rw [mem_unitary_iff]
    refine ⟨fun a => ?_, fun b => ?_⟩
    · fin_cases a <;> simp [hf1]
    · fin_cases b <;> simp [hz]
  rw [groupAction_rotation_firstRepNormalForm c d f s hf z, smul_basePoint_eq_firstRepNormalForm]
  congr 1
  funext a m
  fin_cases a <;> fin_cases m <;> simp [complexMulMatrix, Fin.sum_univ_two, basePointMatrix, hzdef, hx2, hy2]
  · calc _ = (s 0 * ε) * ((d 0 0 ^ 2 + d 1 0 ^ 2) / c) := by ring
      _ = c := by rw [hs0, hA, one_mul, pow_two, mul_self_div_self]
  · right
    calc _ = ε * (d 0 0 * d 0 1 + d 1 0 * d 1 1) / c := by ring
      _ = 0 := by rw [hX]; simp
  · right
    calc _ = ε * e * (d 0 0 * d 0 1 + d 1 0 * d 1 1) / c := by ring
      _ = 0 := by rw [hX]; simp
  · right; ring
  · calc _ = s 1 * ε * (d 0 0 * d 1 1 - d 1 0 * d 0 1) / c := by ring
      _ = (s 1 * ε * σ) * (c ^ 2 / √2 / c) := by rw [hY]; ring
      _ = c * (√2)⁻¹ := by rw [hs1]; field_simp
  · calc _ = s 2 * ε * e * (d 0 0 * d 1 1 - d 1 0 * d 0 1) / c := by ring
      _ = (s 2 * ε * e * σ) * (c ^ 2 / √2 / c) := by rw [hY]; ring
      _ = c * (√2)⁻¹ := by rw [hs2]; field_simp

theorem exists_orbit_smul_basePoint_of_isNormalFormFirstColumn {c : ℝ} {d : Fin 2 → Fin 3 → ℝ} (hc : 0 < c) (h : IsNormalFormFirstColumn c d) :
    ∃ (p : ℍ) (g : GaugeAmbientAlgebra 2 2), ‖p‖ = 1 ∧ g ∈ unitary (GaugeAmbientAlgebra 2 2) ∧
      bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g (firstRepNormalForm c d)) = c • firstRepBasePoint 1 := by
  obtain ⟨e, he, hx2, hy2, hA, hB, h3, h4⟩ := h
  have hXY1 : (d 0 0 * d 0 1 + d 1 0 * d 1 1) ^ 2 + (d 0 0 * d 1 1 - d 1 0 * d 0 1) ^ 2 =
      c ^ 2 * (c ^ 2 / 2) := by
    rw [← hB, ← hA]; ring
  have hXY2 : (d 0 0 * d 0 1 + d 1 0 * d 1 1) ^ 2 - (d 0 0 * d 1 1 - d 1 0 * d 0 1) ^ 2 =
      -2 * (c ^ 2 / 2) ^ 2 := by
    have : (d 0 0 * d 0 1 + d 1 0 * d 1 1) ^ 2 - (d 0 0 * d 1 1 - d 1 0 * d 0 1) ^ 2 =
        (d 0 0 ^ 2 - d 1 0 ^ 2) * (d 0 1 ^ 2 - d 1 1 ^ 2) + 4 * (d 0 0 * d 1 0) * (d 0 1 * d 1 1) := by ring
    rw [this, h3, h4, ← hB]; ring
  have hX : d 0 0 * d 0 1 + d 1 0 * d 1 1 = 0 := by
    have : (d 0 0 * d 0 1 + d 1 0 * d 1 1) ^ 2 = 0 := by linarith
    exact (pow_eq_zero_iff two_ne_zero).1 this
  have hY2 : (d 0 0 * d 1 1 - d 1 0 * d 0 1) ^ 2 = (c ^ 2 / √2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hX] at hXY1
    linear_combination hXY1
  have hσ : ∃ σ : ℝ, IsSign σ ∧ d 0 0 * d 1 1 - d 1 0 * d 0 1 = σ * (c ^ 2 / √2) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hY2 with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  obtain ⟨σ, hσs, hY⟩ := hσ
  rcases he with rfl | rfl <;> rcases hσs with rfl | rfl
  · exact exists_orbit_smul_basePoint_of_conjImMatrix_diag hc (ε := 1) (Or.inl rfl) hx2 hy2 hA hX hY 1 norm_one (fun _ => 1)
      (fun m n => conjImMatrix_one m n) (by simp) (by simp) (by simp)
  · exact exists_orbit_smul_basePoint_of_conjImMatrix_diag hc (ε := 1) (Or.inl rfl) hx2 hy2 hA hX hY (imaginaryUnits 0) (norm_imaginaryUnits 0)
      (fun m => if m = 0 then 1 else -1) (fun m n => conjImMatrix_imaginaryUnits 0 m n) (by simp) (by simp) (by simp)
  · exact exists_orbit_smul_basePoint_of_conjImMatrix_diag hc (ε := -1) (Or.inr rfl) hx2 hy2 hA hX hY (imaginaryUnits 2) (norm_imaginaryUnits 2)
      (fun m => if m = 2 then 1 else -1) (fun m n => conjImMatrix_imaginaryUnits 2 m n) (by simp) (by simp) (by simp)
  · exact exists_orbit_smul_basePoint_of_conjImMatrix_diag hc (ε := -1) (Or.inr rfl) hx2 hy2 hA hX hY (imaginaryUnits 1) (norm_imaginaryUnits 1)
      (fun m => if m = 1 then 1 else -1) (fun m n => conjImMatrix_imaginaryUnits 1 m n) (by simp) (by simp) (by simp)

theorem parallelNormalFormIsBasePoint : ParallelNormalFormIsBasePoint := by
  intro t₀ t' c d w hc h0 h1 h2 H
  have E : ∀ k a, firstMomentDiagEntry c d k * d a (k + 1) = secondMomentHalfDiagEntry d k * d a (k + 2) ∧
      firstMomentDiagEntry c d k * d a (k + 2) = secondMomentHalfDiagEntry d k * d a (k + 1) := fun k a => firstMomentDiagEntry_mul_eq_of_stationary t₀ t' c d k w hc.ne' H a
  have hg0 : ((![halfOnesQuaternion, halfOnesQuaternion], 1) : GaugeAmbientAlgebra 2 2) ∈ unitary (GaugeAmbientAlgebra 2 2) := by
    rw [mem_unitary_iff]
    refine ⟨fun a => ?_, fun b => ?_⟩
    · fin_cases a <;> simp [norm_halfOnesQuaternion]
    · simp
  rcases isNormalFormFirstColumn_or_shift hc h0 h1 h2 E with h | h | h
  · exact exists_orbit_smul_basePoint_of_isNormalFormFirstColumn hc h
  · exact exists_quaternionMul_groupAction_eq_trans norm_halfOnesQuaternion hg0 (groupAction_halfOnesQuaternion_firstRepNormalForm c d) (exists_orbit_smul_basePoint_of_isNormalFormFirstColumn hc h)
  · exact exists_quaternionMul_groupAction_eq_trans norm_halfOnesQuaternion hg0 (groupAction_halfOnesQuaternion_firstRepNormalForm c d) (exists_quaternionMul_groupAction_eq_trans norm_halfOnesQuaternion hg0 (groupAction_halfOnesQuaternion_firstRepNormalForm c (shiftColumns d)) (exists_orbit_smul_basePoint_of_isNormalFormFirstColumn hc h))

end FirstRepNormalFormClassification

theorem parallelNormalFormIsBasePoint : ParallelNormalFormIsBasePoint := FirstRepNormalFormClassification.parallelNormalFormIsBasePoint
instance instFactParallelNormalFormIsBasePoint : Fact ParallelNormalFormIsBasePoint := ⟨parallelNormalFormIsBasePoint⟩
theorem basePointSignFlip : BasePointSignFlip := FirstRepNormalFormClassification.basePointSignFlip
instance instFactBasePointSignFlip : Fact BasePointSignFlip := ⟨basePointSignFlip⟩
end MonopoleEquations
