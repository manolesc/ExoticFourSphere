import MonopoleEquations.NeckMetricEstimates.OrientationReversingLoop
open scoped RealInnerProductSpace ENNReal
open MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace VolumeUpperBound
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {I : Type} (F : LocalFrameSystem X I)
  (Ω : Set X) (s : ℝ)

theorem volumeLe_empty : F.VolumeLe Ω s ∅ 0 :=
  ⟨le_rfl, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, by simp⟩

theorem volumeLe_mono {S S' : Set X} {v v' : ℝ} (h : F.VolumeLe Ω s S v) (hS : S' ⊆ S) (hv : v ≤ v') :
    F.VolumeLe Ω s S' v' := by
  obtain ⟨h0, n, W, D, ψ, e, hj, hc, hsum⟩ := h
  exact ⟨h0.trans hv, n, W, D, ψ, e, hj, hS.trans hc, hsum.trans (ENNReal.ofReal_le_ofReal hv)⟩

theorem volumeLe_union {S S' : Set X} {v v' : ℝ} (h : F.VolumeLe Ω s S v) (h' : F.VolumeLe Ω s S' v') :
    F.VolumeLe Ω s (S ∪ S') (v + v') := by
  obtain ⟨h0, n, W, D, ψ, e, hj, hc, hsum⟩ := h
  obtain ⟨h0', n', W', D', ψ', e', hj', hc', hsum'⟩ := h'
  refine ⟨add_nonneg h0 h0', n + n', Fin.append W W', Fin.append D D', Fin.append ψ ψ',
    Fin.append e e', ?_, ?_, ?_⟩
  · intro j
    induction j using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hj i
    | right i => simpa only [Fin.append_right] using hj' i
  · rintro p (hp | hp)
    · obtain ⟨j, hpj⟩ := mem_iUnion.mp (hc hp)
      refine mem_iUnion.mpr ⟨Fin.castAdd n' j, ?_⟩
      simpa only [Fin.append_left] using hpj
    · obtain ⟨j, hpj⟩ := mem_iUnion.mp (hc' hp)
      refine mem_iUnion.mpr ⟨Fin.natAdd n j, ?_⟩
      simpa only [Fin.append_right] using hpj
  · rw [Fin.sum_univ_add, ENNReal.ofReal_add h0 h0']
    simp only [Fin.append_left, Fin.append_right]
    exact add_le_add hsum hsum'

theorem volumeLe_biUnion (κ : Type) (T : Finset κ) (S : κ → Set X) (v : κ → ℝ)
    (h : ∀ k ∈ T, F.VolumeLe Ω s (S k) (v k)) : F.VolumeLe Ω s (⋃ k ∈ T, S k) (∑ k ∈ T, v k) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using volumeLe_empty F Ω s
  | insert a T ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact volumeLe_union F Ω s (h a (Finset.mem_insert_self a T))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem volumeLe_image_of_lintegral_le (W : Set RealFourSpace) (ψ : RealFourSpace → X) (e : Frame) (D : Set RealFourSpace) (g : RealFourSpace → ℝ≥0∞) (v : ℝ)
    (hA : F.IsAdaptedLocalIsometry Ω s W ψ e) (hD : MeasurableSet D) (hDW : D ⊆ W) (hv : 0 ≤ v)
    (hg : ∀ x ∈ D, ENNReal.ofReal (e.volumeDensity x) ≤ g x) (hi : ∫⁻ x in D, g x ≤ ENNReal.ofReal v) :
    F.VolumeLe Ω s (ψ '' D) v := by
  refine ⟨hv, 1, fun _ => W, fun _ => D, fun _ => ψ, fun _ => e, fun _ => ⟨hA, hD, hDW⟩, ?_, ?_⟩
  · intro p hp
    exact mem_iUnion.mpr ⟨0, hp⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    exact (setLIntegral_mono' hD hg).trans hi

theorem one_le_volume_ball : (1 : ℝ≥0∞) ≤ volume (ball (0 : RealFourSpace) 1) := by
  rw [EuclideanSpace.volume_ball (Fin 4) 0 1]
  have hG : Real.Gamma ((Fintype.card (Fin 4) : ℝ) / 2 + 1) = 2 := by
    have := Real.Gamma_nat_eq_factorial 2
    simp only [Fintype.card_fin]
    norm_num at this ⊢
  have hs : √Real.pi ^ Fintype.card (Fin 4) = Real.pi ^ 2 := by
    simp only [Fintype.card_fin]
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  rw [hG, hs]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have := Real.pi_gt_three
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem totalVolumeGe_of_injOn_ball (ψ : RealFourSpace → X) (e : Frame) (c : ℝ) (hA : F.IsAdaptedLocalIsometry Ω s (ball 0 1) ψ e)
    (hi : InjOn ψ (ball 0 1)) (_hc : 0 ≤ c) (hv : ∀ x ∈ ball (0 : RealFourSpace) 1, c ≤ e.volumeDensity x) :
    F.TotalVolumeGe Ω s c := by
  refine ⟨ball 0 1, ball 0 1, ψ, e, hA, measurableSet_ball, subset_rfl, hi, ?_⟩
  calc ENNReal.ofReal c = ENNReal.ofReal c * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal c * volume (ball (0 : RealFourSpace) 1) := by gcongr; exact one_le_volume_ball
    _ = ∫⁻ _x in ball (0 : RealFourSpace) 1, ENNReal.ofReal c := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in ball (0 : RealFourSpace) 1, ENNReal.ofReal (e.volumeDensity x) :=
        setLIntegral_mono' measurableSet_ball fun x hx => ENNReal.ofReal_le_ofReal (hv x hx)

end VolumeUpperBound
open VolumeUpperBound

theorem volumeLeCalculus_holds : VolumeLeCalculus := fun F Ω s =>
  ⟨volumeLe_empty F Ω s, fun _ _ _ _ h hS hv => volumeLe_mono F Ω s h hS hv,
    fun _ _ _ _ h h' => volumeLe_union F Ω s h h', volumeLe_biUnion F Ω s,
    fun W ψ e D g v hA hD hDW hv hg hi => volumeLe_image_of_lintegral_le F Ω s W ψ e D g v hA hD hDW hv hg hi,
    fun ψ e c hA hi hc hv => totalVolumeGe_of_injOn_ball F Ω s ψ e c hA hi hc hv⟩

instance instFactVolumeLeCalculus : Fact VolumeLeCalculus := ⟨volumeLeCalculus_holds⟩

end MonopoleEquations
