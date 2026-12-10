module

public import SineBetaDLR.MeasurableLocalField
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

section Representative

variable {A E : Type*} [MeasurableSpace A] {μ : Measure A}
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E] [SecondCountableTopology (Lp E 2 μ)]

local instance periodicFieldRepresentative_lpMeasurableSpace : MeasurableSpace (Lp E 2 μ) := borel _
local instance periodicFieldRepresentative_lpBorelSpace : BorelSpace (Lp E 2 μ) := ⟨rfl⟩

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
private theorem exists_lpApproxIndex (u : Lp E 2 μ) (n : ℕ) :
    ∃ i, dist u (denseSeq (Lp E 2 μ) i) < localFieldApproxRadius n :=
  Metric.denseRange_iff.mp (denseRange_denseSeq _) u _ (localFieldApproxRadius_pos n)

private def lpApproxIndex (u : Lp E 2 μ) (n : ℕ) :=
  Nat.find (exists_lpApproxIndex u n)

private def lpApprox (u : Lp E 2 μ) (n : ℕ) : Lp E 2 μ :=
  denseSeq _ (lpApproxIndex u n)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
private theorem dist_lpApprox (u : Lp E 2 μ) (n : ℕ) :
    dist (lpApprox u n) u < localFieldApproxRadius n := by
  rw [dist_comm]
  exact Nat.find_spec (exists_lpApproxIndex u n)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
private theorem tendsto_lpApprox (u : Lp E 2 μ) :
    Tendsto (lpApprox u) atTop (𝓝 u) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_lpApprox u n).le)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
private theorem measurable_lpApproxIndex (n : ℕ) :
    Measurable (fun u : Lp E 2 μ => lpApproxIndex u n) :=
  measurable_find (fun u => exists_lpApproxIndex u n)
    (fun _ => measurableSet_lt (measurable_id.dist measurable_const) measurable_const)

omit [SecondCountableTopology E] [CompleteSpace E] in
private theorem measurable_lpApproxValue (n : ℕ) :
    Measurable (fun p : Lp E 2 μ × A => lpApprox p.1 n p.2) := by
  have he : Measurable (fun p : ℕ × A => denseSeq (Lp E 2 μ) p.1 p.2) :=
    measurable_from_prod_countable_right (fun j => (Lp.stronglyMeasurable
      (denseSeq (Lp E 2 μ) j)).measurable)
  exact he.comp (((measurable_lpApproxIndex n).comp measurable_fst).prodMk measurable_snd)

private def lpRepresentativeBound (n : ℕ) : ℝ≥0∞ := 3 * (2⁻¹ : ℝ≥0∞) ^ n

private theorem lpRepresentativeBound_summable : (∑' n, lpRepresentativeBound n) ≠ ⊤ := by
  norm_num [lpRepresentativeBound, ENNReal.tsum_mul_left]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
private theorem eLpNorm_lpApprox_sub (u : Lp E 2 μ) (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
    eLpNorm (⇑(lpApprox u n) - ⇑(lpApprox u m)) 2 μ < lpRepresentativeBound N := by
  have hnrad : localFieldApproxRadius n ≤ localFieldApproxRadius N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hmrad : localFieldApproxRadius m ≤ localFieldApproxRadius N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have hdist : dist (lpApprox u n) (lpApprox u m) < 3 * localFieldApproxRadius N := by
    have htri := dist_triangle (lpApprox u n) u (lpApprox u m)
    have hn' := dist_lpApprox u n
    have hm' := dist_lpApprox u m
    rw [dist_comm u] at htri
    nlinarith [localFieldApproxRadius_pos N]
  rw [← Lp.edist_def, Lp.edist_dist]
  have he : ENNReal.ofReal (3 * localFieldApproxRadius N) = lpRepresentativeBound N := by
    simp [localFieldApproxRadius, lpRepresentativeBound, ENNReal.ofReal_mul,
      ENNReal.ofReal_pow, ENNReal.inv_pow]
  rw [← he]
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) (localFieldApproxRadius_pos N))).mpr hdist

/-- A Borel representative of each square-integrable equivalence class, jointly
measurable in the class and evaluation point. This applies to infinite strips. -/
@[no_expose] def borelL2Representative (p : Lp E 2 μ × A) : E :=
  limUnder atTop (fun n => lpApprox p.1 n p.2)

theorem measurable_borelL2Representative : Measurable (borelL2Representative : Lp E 2 μ × A → E) :=
  (StronglyMeasurable.limUnder (fun n => (measurable_lpApproxValue n).stronglyMeasurable)).measurable

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem borelL2Representative_ae (u : Lp E 2 μ) :
    (fun x => borelL2Representative (u, x)) =ᵐ[μ] u := by
  let F := fun n => ⇑(lpApprox u n)
  let g := fun x => borelL2Representative (u, x)
  have hF (n : ℕ) : MemLp (F n) 2 μ := Lp.memLp (lpApprox u n)
  have hc := eLpNorm_lpApprox_sub u
  have ha := Lp.ae_tendsto_of_cauchy_eLpNorm (fun n => (hF n).aestronglyMeasurable)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) lpRepresentativeBound_summable hc
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (g x)) := by
    filter_upwards [ha] with x hx
    obtain ⟨l, hl⟩ := hx
    change Tendsto (fun n => F n x) atTop (𝓝 (limUnder atTop (fun n => F n x)))
    rw [hl.limUnder_eq]
    exact hl
  have ht := Lp.cauchy_tendsto_of_tendsto (fun n => (hF n).aestronglyMeasurable) g
    lpRepresentativeBound_summable hc hlim
  have hg : MemLp g 2 μ := Lp.memLp_of_cauchy_tendsto (by norm_num) hF g ht
  have hLp : Tendsto (lpApprox u) atTop (𝓝 (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ g hg).mpr ht
  have hu : hg.toLp g = u := tendsto_nhds_unique hLp (tendsto_lpApprox u)
  exact hg.coeFn_toLp.symm.trans (hu ▸ Filter.EventuallyEq.rfl)

/-- The (L^2) class of a jointly measurable family is Borel as a function of
the parameter, for any fixed sigma-finite reference measure. -/
theorem measurable_toLp_two_family {Ω : Type*} [MeasurableSpace Ω] [SigmaFinite μ]
    {F : Ω × A → E} (hF : Measurable F) (hL : ∀ ω, MemLp (fun x => F (ω, x)) 2 μ) :
    Measurable (fun ω => (hL ω).toLp (fun x => F (ω, x))) := by
  let T : Ω → Lp E 2 μ := fun ω => (hL ω).toLp (fun x => F (ω, x))
  have hdist (i : ℕ) : Measurable (fun ω => dist (T ω) (denseSeq (Lp E 2 μ) i)) := by
    let g := denseSeq (Lp E 2 μ) i
    have hd : Measurable (fun p : Ω × A => F p - g p.2) :=
      hF.sub ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
    have hInt : Measurable (fun ω => ∫⁻ x, ‖F (ω, x) - g x‖ₑ ^ (2 : ℝ) ∂μ) :=
      (hd.enorm.pow_const _).lintegral_prod_right'
    have hEq (ω : Ω) : edist (T ω) g =
        (∫⁻ x, ‖F (ω, x) - g x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
      rw [Lp.edist_def]
      change eLpNorm (fun x => T ω x - g x) 2 μ = _
      have hAE : (fun x => T ω x - g x) =ᵐ[μ] (fun x => F (ω, x) - g x) :=
        (hL ω).coeFn_toLp.sub Filter.EventuallyEq.rfl
      rw [eLpNorm_congr_ae hAE]
      have hs : AEStronglyMeasurable (fun x => F (ω, x) - g x) μ :=
        ((hL ω).sub (Lp.memLp g)).aestronglyMeasurable
      simpa using eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num) hs
    have he : Measurable (fun ω => edist (T ω) g) := by
      simp_rw [hEq]
      exact hInt.pow_const _
    simpa only [g, dist_edist] using he.ennreal_toReal
  have happrox (n : ℕ) : Measurable (fun ω => lpApprox (T ω) n) := by
    have hidx : Measurable (fun ω => lpApproxIndex (T ω) n) := by
      apply measurable_find (fun ω => exists_lpApproxIndex (T ω) n)
      intro i
      exact measurableSet_lt (hdist i) measurable_const
    exact (measurable_of_countable (denseSeq (Lp E 2 μ))).comp hidx
  have hm : Measurable (fun ω => limUnder atTop (fun n => lpApprox (T ω) n)) :=
    (StronglyMeasurable.limUnder (fun n => (happrox n).stronglyMeasurable)).measurable
  simpa only [(tendsto_lpApprox (T _)).limUnder_eq] using hm

end Representative

end

end SineBetaDLR

end
