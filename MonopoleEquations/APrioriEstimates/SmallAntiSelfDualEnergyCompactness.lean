import MonopoleEquations.APrioriEstimates.LimitPerturbationIdentification
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open FibreCutoffPerturbation

theorem compactnessOfSmallAntiSelfDualEnergy_holds [Fact SmallAntiSelfDualEnergyRegularity] [Fact GlobalGaugeLimitExists] [Fact GlobalConvergenceWithoutBubbling] [Fact EquationsPassToSmoothLimit] [Fact GaugeInvarianceProperties]
    [Fact TendstoSmoothLocallyProperties] : CompactnessOfSmallAntiSelfDualEnergy := by
  intro r s V _ _ _ P τ hP
  obtain ⟨ε₀, hε₀, hS⟩ := (Fact.out : SmallAntiSelfDualEnergyRegularity) r s V P τ hP
  refine ⟨ε₀, hε₀, ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B M N z t₀ K hM hN hz hsol hE
  let l : Ultrafilter ℕ := hyperfilter ℕ
  have hl : (l : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  have hzl : Tendsto (fun k => (z k).1) (l : Filter ℕ) (𝓝 t₀) := hz.mono_left hl
  have hGF : GlobalCompactnessHypotheses (l : Filter ℕ) (fun n => M (z n).1) (M t₀) (fun n => (z n).2) ∅ := by
    refine ⟨finite_empty, fun a => tendstoSmoothLocally_of_contDiffOn_prod hzl (isOpen_chartTarget a) (hM a),
      Eventually.of_forall fun n => (hsol n).1.1, fun a x hx => ?_, fun p hp => absurd hp (notMem_empty p)⟩
    obtain ⟨ρ, hρ, hcb, hev⟩ := hE a x hx.1
    exact eventually_jet_of_small_antiSelfDualEnergy hS hP hM hN z t₀ K (l : Filter ℕ) hzl hsol a x ⟨ρ, hρ, hcb, hev.filter_mono hl⟩
  obtain ⟨𝒜', τ', B', u, c', Ω, hU⟩ := (Fact.out : GlobalGaugeLimitExists) X r s V P 𝒜 B ℕ l
    (fun n => M (z n).1) (M t₀) (fun n => (z n).2) hP ∅ hGF
  obtain ⟨g, c₀, hg, hc₀, hconv⟩ := (Fact.out : GlobalConvergenceWithoutBubbling) X r s V P 𝒜 B ℕ l
    (fun n => M (z n).1) (M t₀) (fun n => (z n).2) hP 𝒜' τ' B' u c' Ω hU
  have hsol₀ : (M t₀).IsPerturbedSolution τ 0 (N t₀) c₀ :=
    ⟨hc₀, fun a => limit_equations_eq_perturbation hP hN l z t₀ hzl (fun n => (hsol n).1) g hg c₀ a (hconv a)⟩
  have hA := fun a => exists_conditions_of_tendstoSmoothLocally (hconv a).tendsto_potential
  have hΦ := fun a => exists_conditions_of_tendstoSmoothLocally (hconv a).tendsto_spinor
  choose CA hCA1 hCA2 using hA
  choose CΦ hCΦ1 hCΦ2 using hΦ
  obtain ⟨φ, hφ, hφP⟩ := exists_strictMono_eventually_of_ultrafilter l hl
    (fun (i : Fin 𝒜.numCharts × Bool × ℕ) n => if i.2.1 then CA i.1 i.2.2 n else CΦ i.1 i.2.2 n)
    (fun i => by
      rcases i with ⟨a, b, k⟩
      cases b
      · simpa using hCΦ1 a k
      · simpa using hCA1 a k)
  refine ⟨φ, fun k => g (φ k), c₀, hφ, fun k => hg _, hsol₀, fun a => ⟨?_, ?_⟩⟩
  · exact hCA2 a φ (fun i => by simpa using hφP (a, true, i))
  · exact hCΦ2 a φ (fun i => by simpa using hφP (a, false, i))

instance instFactCompactnessOfSmallAntiSelfDualEnergy
    [Fact SmallAntiSelfDualEnergyRegularity] [Fact GlobalGaugeLimitExists] [Fact GlobalConvergenceWithoutBubbling] [Fact EquationsPassToSmoothLimit] [Fact GaugeInvarianceProperties] [Fact TendstoSmoothLocallyProperties] :
    Fact CompactnessOfSmallAntiSelfDualEnergy := ⟨compactnessOfSmallAntiSelfDualEnergy_holds⟩

end MonopoleEquations
