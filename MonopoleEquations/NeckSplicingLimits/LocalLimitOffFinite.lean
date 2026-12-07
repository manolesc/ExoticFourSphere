import MonopoleEquations.NeckSplicingLimits.FirstOrderOperatorLocalLimit
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FirstOrderOperatorLimit

theorem localLimitOffFinite [Fact InteriorEllipticRegularity] [Fact SmoothLocalCompactness] [Fact FirstOrderSquareIntegrableRemovablePoint] [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties] :
    LocalLimitOffFinite := by
  intro W _ _ _ W' _ _ _ γ ι l U S e e' b b' h' u μ E hγ hS he' hce hcb hb' hch hh' hsm hμc hμp hE
  have hU : IsOpen U := he'.isOpen
  have hV : IsOpen (U \ S) := hce.isOpen
  have hVU : U \ S ⊆ U := sdiff_subset
  have he'V : e'.IsSmoothOn (U \ S) := ⟨hV, he'.contDiffOn.mono hVU, fun x hx => he'.isInvertible x hx.1⟩
  have hLB : LocallyUniformContDiffBounded (l : Filter ι) (U \ S) u := by
    refine ((Fact.out : InteriorEllipticRegularity) W W' ι (l : Filter ι) (U \ S) e e' γ b b' u hγ.inner_add_inner_swap_eq he'V hce hcb hsm).1
      (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W' (U \ S) _ h').1 _ hch).1 ?_
    exact exists_bound_integral_norm_sq_of_weighted (l : Filter ι) (U \ S) u μ E (hμc.mono hVU) (fun x hx => hμp x hx.1) hE
  obtain ⟨u0, hu0⟩ := (Fact.out : SmoothLocalCompactness) ι RealFourSpace W l (U \ S) u hV hLB
  have heqV := firstOrderOperator_eq_of_tendstoSmoothLocally (l : Filter ι) (U \ S) γ e e' b b' u u0 h' hce hcb hu0 hch
  have hcalc := ((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W (U \ S) u u0).1 _ hu0
  have hen := integral_norm_sq_mul_le_of_tendstoUniformlyOn (l : Filter ι) (U \ S) u u0 μ E (hμc.mono hVU)
    (fun x hx => (hμp x hx.1).le) hu0.contDiffOn.continuousOn
    (fun K hK hKc => ⟨(hcalc.2.2.2.1 K hK hKc).1,
      (hcalc.2.2.2.1 K hK hKc).2.mono fun n ⟨_, _, hKO, hc⟩ => hc.continuousOn.mono hKO⟩) hE
  have hint := integrableOn_and_integral_le_of_forall_isCompact (U \ S) hV (fun y => ‖u0 y‖ ^ 2 * μ y)
    (fun x hx => mul_nonneg (sq_nonneg _) (hμp x hx.1).le)
    ((hu0.contDiffOn.continuousOn.norm.pow 2).mul (hμc.mono hVU)) E fun Q hQ hQc => (hen Q hQ hQc).2
  have hext : ∀ z ∈ S ∩ U, ∃ R > 0, closedBall z R ⊆ U ∧ ball z R \ {z} ⊆ U \ S ∧
      ∃ v : RealFourSpace → W, ContDiffOn ℝ ∞ v (ball z R) ∧ EqOn v u0 (ball z R \ {z}) := by
    intro z hz
    obtain ⟨R, hR, hRU, hRS⟩ := exists_closedBall_subset_and_punctured_ball_subset_diff U S hU hS z hz.2
    refine ⟨R, hR, hRU, hRS, ?_⟩
    have hbU : ball z R ⊆ U := ball_subset_closedBall.trans hRU
    exact (Fact.out : FirstOrderSquareIntegrableRemovablePoint) W W' γ e' z R b' h' u0 hγ
      ⟨isOpen_ball, he'.contDiffOn.mono hbU, fun x hx => he'.isInvertible x (hbU hx)⟩ (hb'.mono hbU) (hh'.mono hbU)
      (hu0.contDiffOn.mono hRS) (fun x hx => heqV x (hRS hx))
      (integrableOn_norm_sq_ball_of_integrableOn_weighted U (U \ S) u0 μ hμc hμp hu0.contDiffOn.continuousOn hint.1 z R hR hRU hRS)
  choose! R hR hRU hRS v hv hvu using hext
  classical
  set u' : RealFourSpace → W := fun x => if x ∈ S ∩ U then v x x else u0 x with hu'
  have hu'V : EqOn u' u0 (U \ S) := fun x hx => by
    simp only [hu']; rw [if_neg fun h => hx.2 h.1]
  have hu'B : ∀ z ∈ S ∩ U, EqOn u' (v z) (ball z (R z)) := by
    intro z hz y hy
    by_cases hyz : y = z
    · subst hyz; simp only [hu']; rw [if_pos hz]
    · have hyV := hRS z hz ⟨hy, hyz⟩
      rw [hu'V hyV]; exact (hvu z hz ⟨hy, hyz⟩).symm
  refine ⟨u', ?_, ?_, ?_, ?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro x hx
    by_cases hxS : x ∈ S
    · have hz : x ∈ S ∩ U := ⟨hxS, hx⟩
      exact ⟨ball x (R x), isOpen_ball, mem_ball_self (hR x hz),
        ((hv x hz).congr (hu'B x hz)).mono inter_subset_right⟩
    · exact ⟨U \ S, hV, ⟨hx, hxS⟩, (hu0.contDiffOn.congr hu'V).mono inter_subset_right⟩
  · exact ((Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace W W W l (U \ S)).1 u u u0 u' hu0 hu'V
      (fun x _ => ⟨1, one_pos, Eventually.of_forall fun _ _ _ => rfl⟩)
  · intro x hx
    by_cases hxS : x ∈ S
    · have hz : x ∈ S ∩ U := ⟨hxS, hx⟩
      have hbU : ball x (R x) ⊆ U := ball_subset_closedBall.trans (hRU x hz)
      have hev : u' =ᶠ[𝓝 x] v x :=
        eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (hR x hz))) (hu'B x hz)
      rw [firstOrderOperator_congr_of_eventuallyEq e' γ b' hev]
      have hE2 : EqOn (firstOrderOperatorWithPotential e' γ b' (v x)) h' (ball x (R x) \ {x}) := fun y hy => by
        have hevy : v x =ᶠ[𝓝 y] u0 :=
          eventually_of_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hy) (hvu x hz)
        rw [firstOrderOperator_congr_of_eventuallyEq e' γ b' hevy]; exact heqV y (hRS x hz hy)
      refine hE2.of_subset_closure (continuousOn_firstOrderOperator e' γ b' (v x) _ isOpen_ball
        (he'.contDiffOn.continuousOn.mono hbU) (hb'.continuousOn.mono hbU) (hv x hz))
        (hh'.continuousOn.mono hbU) sdiff_subset ?_ (mem_ball_self (hR x hz))
      have := (dense_compl_singleton x).open_subset_closure_inter (isOpen_ball (x := x) (ε := R x))
      simpa [sdiff_eq] using this
    · have hev : u' =ᶠ[𝓝 x] u0 := eventually_of_mem (hV.mem_nhds ⟨hx, hxS⟩) hu'V
      rw [firstOrderOperator_congr_of_eventuallyEq e' γ b' hev]; exact heqV x ⟨hx, hxS⟩
  · have hae : (U \ S : Set RealFourSpace) =ᵐ[volume] U := sdiff_null_ae_eq_self (hS.measure_zero _)
    have hmV : MeasurableSet (U \ S) := hV.measurableSet
    have hcongr : EqOn (fun y => ‖u0 y‖ ^ 2 * μ y) (fun y => ‖u' y‖ ^ 2 * μ y) (U \ S) :=
      fun y hy => by simp only [hu'V hy]
    refine ⟨(integrableOn_congr_set_ae hae).1 (hint.1.congr_fun hcongr hmV), ?_⟩
    rw [← setIntegral_congr_set hae, ← setIntegral_congr_fun hmV hcongr]
    exact hint.2.trans (le_max_left _ _)

instance instFactLocalLimitOffFinite
    [Fact InteriorEllipticRegularity] [Fact SmoothLocalCompactness] [Fact FirstOrderSquareIntegrableRemovablePoint] [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties] :
    Fact LocalLimitOffFinite := ⟨localLimitOffFinite⟩

end MonopoleEquations
