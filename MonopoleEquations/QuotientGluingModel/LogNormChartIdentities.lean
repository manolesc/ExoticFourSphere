import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.SectorChartSurjectivity

theorem logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  unfold logNorm; rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)]
theorem logNorm_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a / b) = logNorm a - logNorm b := by
  unfold logNorm; rw [norm_div, Real.log_div (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)]
theorem logNorm_neg (a : ℂ) : logNorm (-a) = logNorm a := by unfold logNorm; rw [norm_neg]
theorem logNorm_conj (a : ℂ) : logNorm (conj a) = logNorm a := by unfold logNorm; rw [Complex.norm_conj]
theorem logNorm_ofReal_exp (x : ℝ) : logNorm ((Real.exp x : ℝ) : ℂ) = x := by
  unfold logNorm; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos x).le, Real.log_exp]
theorem norm_eq_exp_logNorm {a : ℂ} (ha : a ≠ 0) : ‖a‖ = Real.exp (logNorm a) := by
  unfold logNorm; rw [Real.exp_log (norm_pos_iff.2 ha)]
theorem norm_le_one_div_ten_of_logNorm_le {a : ℂ} (ha : a ≠ 0) (h : logNorm a ≤ -10) : ‖a‖ ≤ 1 / 10 := by
  rw [norm_eq_exp_logNorm ha]
  have h1 : Real.exp (logNorm a) ≤ Real.exp (-10) := Real.exp_le_exp.2 h
  have h2 : (10 : ℝ) + 1 ≤ Real.exp 10 := Real.add_one_le_exp 10
  have h3 : Real.exp (-10) * Real.exp 10 = 1 := by rw [← Real.exp_add]; norm_num
  have h4 : 0 < Real.exp (-10) := Real.exp_pos _
  nlinarith
theorem logNorm_nonneg_of_one_le_norm {a : ℂ} (h : 1 ≤ ‖a‖) : 0 ≤ logNorm a := Real.log_nonneg h

theorem one_le_norm_div_of_norm_le {x y : ℂ} (hy : y ≠ 0) (h : ‖y‖ ≤ ‖x‖) : 1 ≤ ‖x / y‖ := by
  rw [norm_div, one_le_div (norm_pos_iff.2 hy)]; exact h
theorem norm_sub_norm_le_norm_add (c x : ℂ) : ‖c‖ - ‖x‖ ≤ ‖c + x‖ := by
  have := norm_sub_le (c + x) x; simp at this; linarith
theorem norm_sub_norm_le_norm_sub (c x : ℂ) : ‖c‖ - ‖x‖ ≤ ‖c - x‖ := by
  have := norm_add_le (c - x) x; simp at this; linarith
theorem norm_add_le_norm_add_norm (c x : ℂ) : ‖c + x‖ ≤ ‖c‖ + ‖x‖ := norm_add_le c x
theorem norm_sub_le_norm_add_norm (c x : ℂ) : ‖c - x‖ ≤ ‖c‖ + ‖x‖ := norm_sub_le c x
theorem norm_two : ‖(2 : ℂ)‖ = 2 := by simp
theorem norm_three_mul (a : ℂ) : ‖3 * a‖ = 3 * ‖a‖ := by rw [norm_mul]; simp
theorem norm_two_mul (a : ℂ) : ‖2 * a‖ = 2 * ‖a‖ := by rw [norm_mul]; simp

theorem localCoordAtOne_two_add_div_two_sub {a : ℂ} (ha : a ≠ 0) (hs : ‖a‖ ≤ 1 / 10) :
    (2 + a) / (2 - a) ≠ 0 ∧ (2 + a) / (2 - a) ≠ 1 ∧ localCoordAtOne ((2 + a) / (2 - a)) = a ∧
      1 ≤ ‖transitionAtZero ((2 + a) / (2 - a))‖ ∧ 1 ≤ ‖transitionAtInfinity ((2 + a) / (2 - a))‖ := by
  have e1 := norm_sub_norm_le_norm_add 2 a; have e2 := norm_sub_norm_le_norm_sub 2 a; have e3 := norm_add_le_norm_add_norm 2 (3 * a)
  have e4 := norm_sub_le_norm_add_norm 2 (3 * a); rw [norm_two] at e1 e2 e3 e4; rw [norm_three_mul] at e3 e4
  have hm : (2 : ℂ) - a ≠ 0 := fun h => by rw [h] at e2; simp at e2; linarith
  have hp : (2 : ℂ) + a ≠ 0 := fun h => by rw [h] at e1; simp at e1; linarith
  have h3m : (2 : ℂ) - 3 * a ≠ 0 := by
    intro h; have := norm_sub_norm_le_norm_sub 2 (3 * a); rw [h, norm_two, norm_three_mul] at this; simp at this; linarith
  have h3p : (2 : ℂ) + 3 * a ≠ 0 := by
    intro h; have := norm_sub_norm_le_norm_add 2 (3 * a); rw [h, norm_two, norm_three_mul] at this; simp at this; linarith
  refine ⟨div_ne_zero hp hm, ?_, ?_, ?_, ?_⟩
  · intro h; rw [div_eq_one_iff_eq hm] at h; apply ha; linear_combination h / 2
  · unfold localCoordAtOne
    have : (2 + a) / (2 - a) + 1 = 4 / (2 - a) := by field_simp; ring
    rw [this]; field_simp; ring
  · have : transitionAtZero ((2 + a) / (2 - a)) = (2 * (2 + a)) / (2 - 3 * a) := by
      unfold transitionAtZero
      have : (2 : ℂ) - (2 + a) / (2 - a) = (2 - 3 * a) / (2 - a) := by field_simp; ring
      rw [this]; field_simp
    rw [this]; apply one_le_norm_div_of_norm_le h3m; rw [norm_two_mul]; linarith
  · have : transitionAtInfinity ((2 + a) / (2 - a)) = (2 * (2 - a)) / (2 + 3 * a) := by
      unfold transitionAtInfinity
      have : 2 * ((2 + a) / (2 - a)) - 1 = (2 + 3 * a) / (2 - a) := by field_simp; ring
      rw [this]; field_simp
    rw [this]; apply one_le_norm_div_of_norm_le h3p; rw [norm_two_mul]; linarith

theorem transitionAtZero_two_mul_div_two_add {b : ℂ} (hb : b ≠ 0) (hs : ‖b‖ ≤ 1 / 10) :
    2 * b / (2 + b) ≠ 0 ∧ 2 * b / (2 + b) ≠ 1 ∧ transitionAtZero (2 * b / (2 + b)) = b ∧
      1 ≤ ‖localCoordAtOne (2 * b / (2 + b))‖ ∧ 1 ≤ ‖transitionAtInfinity (2 * b / (2 + b))‖ := by
  have e1 := norm_sub_norm_le_norm_add 2 b; have e2 := norm_sub_norm_le_norm_sub 2 b; have e3 := norm_add_le_norm_add_norm 2 (3 * b)
  have e4 := norm_sub_le_norm_add_norm 2 (3 * b); rw [norm_two] at e1 e2 e3 e4; rw [norm_three_mul] at e3 e4
  have hm : (2 : ℂ) - b ≠ 0 := fun h => by rw [h] at e2; simp at e2; linarith
  have hp : (2 : ℂ) + b ≠ 0 := fun h => by rw [h] at e1; simp at e1; linarith
  have h3m : (2 : ℂ) - 3 * b ≠ 0 := by
    intro h; have := norm_sub_norm_le_norm_sub 2 (3 * b); rw [h, norm_two, norm_three_mul] at this; simp at this; linarith
  have h3p : (2 : ℂ) + 3 * b ≠ 0 := by
    intro h; have := norm_sub_norm_le_norm_add 2 (3 * b); rw [h, norm_two, norm_three_mul] at this; simp at this; linarith
  refine ⟨div_ne_zero (mul_ne_zero two_ne_zero hb) hp, ?_, ?_, ?_, ?_⟩
  · intro h; rw [div_eq_one_iff_eq hp] at h; apply hm; linear_combination -h
  · unfold transitionAtZero
    have : (2 : ℂ) - 2 * b / (2 + b) = 4 / (2 + b) := by field_simp; ring
    rw [this]; field_simp; norm_num
  · have : localCoordAtOne (2 * b / (2 + b)) = -((2 * (2 - b)) / (2 + 3 * b)) := by
      unfold localCoordAtOne
      have : 2 * b / (2 + b) + 1 = (2 + 3 * b) / (2 + b) := by field_simp; ring
      rw [this]; field_simp; ring
    rw [this, norm_neg]; apply one_le_norm_div_of_norm_le h3p; rw [norm_two_mul]; linarith
  · have : transitionAtInfinity (2 * b / (2 + b)) = -((2 * (2 + b)) / (2 - 3 * b)) := by
      unfold transitionAtInfinity
      have : 2 * (2 * b / (2 + b)) - 1 = -((2 - 3 * b) / (2 + b)) := by field_simp; ring
      rw [this]; field_simp
    rw [this, norm_neg]; apply one_le_norm_div_of_norm_le h3m; rw [norm_two_mul]; linarith

theorem transitionAtInfinity_two_add_div_two_mul {c : ℂ} (hc : c ≠ 0) (hs : ‖c‖ ≤ 1 / 10) :
    (2 + c) / (2 * c) ≠ 0 ∧ (2 + c) / (2 * c) ≠ 1 ∧ transitionAtInfinity ((2 + c) / (2 * c)) = c ∧
      1 ≤ ‖localCoordAtOne ((2 + c) / (2 * c))‖ ∧ 1 ≤ ‖transitionAtZero ((2 + c) / (2 * c))‖ := by
  have e1 := norm_sub_norm_le_norm_add 2 c; have e2 := norm_sub_norm_le_norm_sub 2 c; have e3 := norm_add_le_norm_add_norm 2 (3 * c)
  have e4 := norm_sub_le_norm_add_norm 2 (3 * c); rw [norm_two] at e1 e2 e3 e4; rw [norm_three_mul] at e3 e4
  have hm : (2 : ℂ) - c ≠ 0 := fun h => by rw [h] at e2; simp at e2; linarith
  have hp : (2 : ℂ) + c ≠ 0 := fun h => by rw [h] at e1; simp at e1; linarith
  have h3m : (2 : ℂ) - 3 * c ≠ 0 := by
    intro h; have := norm_sub_norm_le_norm_sub 2 (3 * c); rw [h, norm_two, norm_three_mul] at this; simp at this; linarith
  have h3p : (2 : ℂ) + 3 * c ≠ 0 := by
    intro h; have := norm_sub_norm_le_norm_add 2 (3 * c); rw [h, norm_two, norm_three_mul] at this; simp at this; linarith
  have h2c : (2 : ℂ) * c ≠ 0 := mul_ne_zero two_ne_zero hc
  refine ⟨div_ne_zero hp h2c, ?_, ?_, ?_, ?_⟩
  · intro h; rw [div_eq_one_iff_eq h2c] at h; apply hm; linear_combination h
  · unfold transitionAtInfinity
    have : 2 * ((2 + c) / (2 * c)) - 1 = 2 / c := by field_simp; ring
    rw [this]; field_simp
  · have : localCoordAtOne ((2 + c) / (2 * c)) = (2 * (2 - c)) / (2 + 3 * c) := by
      unfold localCoordAtOne
      have : (2 + c) / (2 * c) + 1 = (2 + 3 * c) / (2 * c) := by field_simp; ring
      rw [this]; field_simp; ring
    rw [this]; apply one_le_norm_div_of_norm_le h3p; rw [norm_two_mul]; linarith
  · have : transitionAtZero ((2 + c) / (2 * c)) = -((2 * (2 + c)) / (2 - 3 * c)) := by
      unfold transitionAtZero
      have : (2 : ℂ) - (2 + c) / (2 * c) = -((2 - 3 * c) / (2 * c)) := by field_simp; ring
      rw [this]; field_simp
    rw [this, norm_neg]; apply one_le_norm_div_of_norm_le h3m; rw [norm_two_mul]; linarith

theorem neighbor_injective : ∀ (D : TubeFace) (j j' : Fin 3), neighbor D j = neighbor D j' → j = j' := by decide

theorem exists_sectorGluing_of_chart_eq [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MonopoleEquations.BubbleGluing.NeighborPropertiesHold] (g : GluingData) (hadm : g.IsAdmissible) (i : Fin 6) (j : Fin 3)
    (hj : neighbor (g.sectors i).chartFace j = (g.sectors i).adjacentFace) (hne : (g.sectors i).chartFace ≠ (g.sectors i).adjacentFace)
    (b : LabeledPiece × ComplexTwoSpace) (hb1 : b.1.1 = (g.sectors i).endPiece) (hK : b.2 ∈ g.endDomain) (hka : 30 < g.scaledLogNormRadius b.2)
    (pN : ComplexTwoSpace) (h1 : pN.1 ≠ 0) (h2 : pN.2 ≠ 0) (h3 : pN.2 ≠ 1) (hρ0 : 0 ≤ g.scaledLogNorm pN.1)
    (hρ50 : g.scaledLogNorm pN.1 < 50) (her : ∀ j', -100 < g.neighborOffset (g.sectors i).chartFace j' pN.2)
    (herj : g.neighborOffset (g.sectors i).chartFace j pN.2 < 100)
    (hρ' : 0 ≤ neighborLogRadius (g.sectors i).chartFace j (g.scaledLogNorm pN.1) (g.neighborOffset (g.sectors i).chartFace j pN.2))
    (hch : (g.sectors i).chart (g.fromNormalized (g.sectors i).chartFace pN) = b.2) : ∃ a, g.SectorGluing a b ∧ a.2 ∈ g.setOfLogRadiusGe 0 := by
  have N := (Fact.out : MonopoleEquations.BubbleGluing.NeighborPropertiesHold) g hadm
  have S := (Fact.out : MonopoleEquations.BubbleGluing.TubeStripPropertiesHold) g hadm
  have hpN : pN ∈ g.normalizedTubeDomain (g.sectors i).chartFace := N.mem_normalizedTubeDomain_of_bounds _ pN h1 h2 h3 (abs_lt.2 ⟨by linarith, hρ50⟩) her
  obtain ⟨p', hp', hpeq⟩ := N.exists_normalizedTubeChart_neighbor_eq _ j pN hpN herj
  rw [hj] at hp' hpeq
  have hIn : g.InSector i (g.normalizedTubeChart (g.sectors i).chartFace pN) b.2 := by
    refine ⟨?_, g.fromNormalized (g.sectors i).chartFace pN, hpN.2.2, rfl, hch.symm⟩
    rw [← S.image_normalizedTubeChart]; exact ⟨p', hp', hpeq⟩
  obtain ⟨j0, hj0, hlr, hkm⟩ := N.neighbor_of_normalizedTubeChart_eq _ _ hne pN hpN p' hp' hpeq.symm
  have hjj : j0 = j := neighbor_injective _ j0 j (hj0.symm.trans hj.symm)
  have hall : ∀ D'' : TubeFace, ∀ p'' ∈ g.normalizedTubeDomain D'', g.normalizedTubeChart D'' p'' = g.normalizedTubeChart (g.sectors i).chartFace pN →
      0 ≤ g.scaledLogNorm p''.1 := by
    intro D'' p'' hp'' he
    by_cases e1 : D'' = (g.sectors i).chartFace
    · rw [e1] at hp'' he; rw [S.injOn_normalizedTubeChart _ hp'' hpN he]; exact hρ0
    by_cases e2 : D'' = (g.sectors i).adjacentFace
    · rw [e2] at hp'' he; rw [S.injOn_normalizedTubeChart _ hp'' hp' (he.trans hpeq.symm), hlr, hjj]; exact hρ'
    · exfalso
      have t1 : g.normalizedTubeChart (g.sectors i).chartFace pN ∈ tube g.params (g.sectors i).chartFace := by
        rw [← S.image_normalizedTubeChart]; exact ⟨pN, hpN, rfl⟩
      have t3 : g.normalizedTubeChart (g.sectors i).chartFace pN ∈ tube g.params D'' := by rw [← S.image_normalizedTubeChart]; exact ⟨p'', hp'', he⟩
      rcases N.eq_or_eq_or_eq_of_mem_tube _ _ _ _ t1 hIn.1 t3 with h | h | h
      · exact hne h
      · exact e1 h.symm
      · exact e2 h.symm
  have hMp : g.normalizedTubeChart (g.sectors i).chartFace pN ∈ genericLocus := S.mapsTo_normalizedTubeChart _ hpN
  have hMt : g.normalizedTubeChart (g.sectors i).chartFace pN ∈ g.middleDomain := by
    refine ⟨hMp, fun D'' p'' hp'' he => by linarith [hall D'' p'' hp'' he], ?_⟩
    intro i' κ' h'
    have e1 := (hkm i' κ' h').2.2
    have e2 := (hkm i b.2 hIn).2.2
    have : g.scaledLogNormRadius κ' = g.scaledLogNormRadius b.2 := by unfold GluingData.scaledLogNormRadius; rw [e1, e2]
    rw [this]; exact hka
  refine ⟨((.middle, xor b.1.2 (g.sectors i).flipsLabel), g.normalizedTubeChart (g.sectors i).chartFace pN),
    ⟨i, rfl, hb1, ?_, hMt, hK, hIn⟩, hMp, hall⟩
  simp

end MonopoleEquations.SectorChartSurjectivity
