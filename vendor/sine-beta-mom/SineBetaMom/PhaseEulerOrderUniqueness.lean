module

public import SineBetaMom.PhaseEulerOrderLocalSolution
public import SineBetaMom.PhaseEulerOrder
import SineBetaMom.PhaseEulerCoefficientContinuity
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

private theorem localPhaseDifference_memLp_and_sq_le {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b C : ℝ} (hab : a ≤ b)
    {X Y : ℝ → P.Sample → ℝ} (hX : SolvesLocalPhaseSDE P β δ spectral X a b)
    (hY : SolvesLocalPhaseSDE P β δ spectral Y a b)
    (hStart : X a =ᵐ[P.law] Y a)
    (hC : ∀ t ∈ Icc a b, (∫ ω, phaseCoefficientsSqDist (X t ω) (Y t ω) ∂P.law) ≤ C) :
    MemLp (X b - Y b) 2 P.law ∧
      (∫ ω, (X b ω - Y b ω)^2 ∂P.law) ≤ 4*(δ^2*(b-a)+1)*(b-a)*C := by
  let τ (n : ℕ) := phaseEulerUniformGrid a b n
  let L := b-a
  let B := 2*(δ^2*L+1)*L*C
  let SX (n : ℕ) (ω : P.Sample) := ∑ i ∈ Finset.range n,
    phaseEulerStep P β δ spectral (τ n i) (τ n (i+1)) (X (τ n i) ω) ω
  let SY (n : ℕ) (ω : P.Sample) := ∑ i ∈ Finset.range n,
    phaseEulerStep P β δ spectral (τ n i) (τ n (i+1)) (Y (τ n i) ω) ω
  let U (n : ℕ) (ω : P.Sample) := X b ω - X a ω - SX n ω
  let V (n : ℕ) (ω : P.Sample) := Y b ω - Y a ω - SY n ω
  let E (n : ℕ) := U n - V n
  let S (n : ℕ) := SX n - SY n
  have hL : 0 ≤ L := sub_nonneg.mpr hab
  have hS (n : ℕ) : MemLp (S n) 2 P.law :=
    (localPhase_frozenStepSum_memLp hNoise hab hX n).sub (localPhase_frozenStepSum_memLp hNoise hab hY n)
  obtain ⟨hU,hUT⟩ := localPhase_frozenResidual_vanishes hNoise hab hX
  obtain ⟨hV,hVT⟩ := localPhase_frozenResidual_vanishes hNoise hab hY
  change ∀ᶠ n in atTop, MemLp (U n) 2 P.law at hU
  change ∀ᶠ n in atTop, MemLp (V n) 2 P.law at hV
  change Tendsto (fun n => ∫ ω, U n ω^2 ∂P.law) atTop (𝓝 0) at hUT
  change Tendsto (fun n => ∫ ω, V n ω^2 ∂P.law) atTop (𝓝 0) at hVT
  have hE : ∀ᶠ n in atTop, MemLp (E n) 2 P.law := (hU.and hV).mono fun _ h => h.1.sub h.2
  have hET : Tendsto (fun n => ∫ ω, E n ω^2 ∂P.law) atTop (𝓝 0) := by
    have hT := (hUT.add hVT).const_mul (2 : ℝ)
    simp only [add_zero, mul_zero] at hT
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    filter_upwards [hU,hV] with n hu hv
    have h := integral_sq_add_le_of_memLp hu hv.neg
    simpa only [E, Pi.sub_apply, Pi.neg_apply, ← sub_eq_add_neg, neg_sq] using h
  have hSBound (n : ℕ) (hn : 0 < n) : (∫ ω, S n ω^2 ∂P.law) ≤ B := by
    have hτ : Monotone (τ n) := monotone_phaseEulerUniformGrid hab n
    have hc : NonoverlappingTimeCells (Finset.range n) (τ n) (fun i => τ n (i+1)) := by
      refine ⟨fun i _ => hτ (Nat.le_succ i), fun i _ j _ hij => ?_⟩
      rcases lt_or_gt_of_ne hij with h | h
      · exact Or.inl (hτ (Nat.succ_le_of_lt h))
      · exact Or.inr (Or.inl (hτ (Nat.succ_le_of_lt h)))
    have hτ0 : τ n 0 = a := phaseEulerUniformGrid_zero a b n
    have hτn : τ n n = b := phaseEulerUniformGrid_last a b hn
    have hMem (i : ℕ) (hi : i ∈ Finset.range n) : τ n i ∈ Icc a b :=
      ⟨hτ0.ge.trans (hτ (Nat.zero_le _)), (hτ (Finset.mem_range.mp hi).le).trans hτn.le⟩
    have hW := integral_phaseEulerFrozen_difference_cells_sq_le hNoise (Finset.range n) hc
      (fun i hi => hX.1 _ (hMem i hi)) (fun i hi => hY.1 _ (hMem i hi))
      (β := β) (δ := δ) (spectral := spectral)
    have hLen : (∑ i ∈ Finset.range n, (τ n (i+1) - τ n i)) = L := by
      rw [Finset.sum_range_sub, hτ0, hτn]
    dsimp only at hW
    rw [hLen] at hW
    unfold S
    simp only [Pi.sub_apply, SX, SY, ← Finset.sum_sub_distrib]
    refine hW.trans ?_
    calc
      _ ≤ 2*(δ^2*L+1) * ∑ i ∈ Finset.range n, (τ n (i+1) - τ n i)*C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hC _ (hMem i hi)) (sub_nonneg.mpr (hτ (Nat.le_succ i)))) (by positivity)
      _ = _ := by rw [← Finset.sum_mul, hLen]; unfold B; ring
  have hRep (n : ℕ) : X b - Y b =ᵐ[P.law] S n + E n := by
    filter_upwards [hStart] with ω hω
    change X b ω - Y b ω = _
    simp only [S,E,U,V,Pi.add_apply,Pi.sub_apply]
    rw [hω]
    ring
  obtain ⟨n,hn⟩ := hE.exists
  have hSub : MemLp (X b - Y b) 2 P.law := MemLp.ae_eq (hRep n).symm ((hS n).add hn)
  refine ⟨hSub, ?_⟩
  have he : ∀ᶠ n in atTop, (∫ ω, (X b ω - Y b ω)^2 ∂P.law) ≤
      2 * (B + (∫ ω, E n ω^2 ∂P.law)) := by
    filter_upwards [hE,eventually_gt_atTop (0 : ℕ)] with n he hn
    have h : (∫ ω, (X b ω - Y b ω)^2 ∂P.law) =
        ∫ ω, (S n ω + E n ω)^2 ∂P.law := by
      apply integral_congr_ae
      filter_upwards [hRep n] with ω hω
      exact congrArg (fun x : ℝ => x^2) hω
    rw [h]
    exact (integral_sq_add_le_of_memLp (hS n) he).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hSBound n hn) le_rfl) (by norm_num))
  have hT : Tendsto (fun n => 2 * (B + ∫ ω, E n ω^2 ∂P.law)) atTop (𝓝 (2*B)) := by
    simpa only [add_zero] using (hET.const_add B).const_mul 2
  exact (ge_of_tendsto hT he).trans_eq (by unfold B L; ring)

private theorem localPhase_eq_at_of_short_interval {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ} (hab : a ≤ b)
    (hShort : 8*(δ^2*(b-a)+1)*(b-a) ≤ 1 / 2)
    {X Y : ℝ → P.Sample → ℝ} (hX : SolvesLocalPhaseSDE P β δ spectral X a b)
    (hY : SolvesLocalPhaseSDE P β δ spectral Y a b) (hStart : X a =ᵐ[P.law] Y a) :
    X b =ᵐ[P.law] Y b := by
  let q (t : ℝ) := ∫ ω, (X t ω - Y t ω)^2 ∂P.law
  let L := b-a
  let K := (δ^2*L+1)*L
  have hFactor (t : ℝ) (ht : t ∈ Icc a b) : (δ^2*(t-a)+1)*(t-a) ≤ K := by
    have hL : 0 ≤ L := sub_nonneg.mpr hab
    have hD : 0 ≤ t-a := sub_nonneg.mpr ht.1
    have hLen : t-a ≤ L := sub_le_sub_right ht.2 _
    exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hLen (sq_nonneg _)) le_rfl) hLen hD (by positivity)
  have hInt (t : ℝ) (ht : t ∈ Icc a b) : Integrable
      (fun ω => phaseCoefficientsSqDist (X t ω) (Y t ω)) P.law :=
    integrable_phaseCoefficientsSqDist ((hX.1 t ht).mono (noisePast_le_space hNoise _) le_rfl)
      ((hY.1 t ht).mono (noisePast_le_space hNoise _) le_rfl)
  have h8 (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ ω, phaseCoefficientsSqDist (X t ω) (Y t ω) ∂P.law) ≤ 8 := by
    refine (integral_mono (hInt t ht) (integrable_const (8 : ℝ))
      (fun ω => phaseCoefficientsSqDist_le_eight _ _)).trans_eq ?_
    simp
  have hCoarse (t : ℝ) (ht : t ∈ Icc a b) : MemLp (X t - Y t) 2 P.law ∧ q t ≤ 4*K*8 := by
    obtain ⟨hLp,hB⟩ := localPhaseDifference_memLp_and_sq_le hNoise ht.1
      (hX.restrict le_rfl ht.2) (hY.restrict le_rfl ht.2) hStart
        (fun s hs => h8 s ⟨hs.1,hs.2.trans ht.2⟩)
    refine ⟨hLp,hB.trans ?_⟩
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hFactor t ht) (by norm_num : (0 : ℝ) ≤ 4))
      (by norm_num : (0 : ℝ) ≤ 8)
    exact (le_of_eq (by ring)).trans h
  let M := sSup (q '' Icc a b)
  have hMbd : BddAbove (q '' Icc a b) := ⟨4*K*8,by
    rintro _ ⟨t,ht,rfl⟩
    exact (hCoarse t ht).2⟩
  have hMt (t : ℝ) (ht : t ∈ Icc a b) : q t ≤ M :=
    le_csSup hMbd (mem_image_of_mem q ht)
  have hM : 0 ≤ M := (integral_nonneg fun _ => sq_nonneg _).trans (hMt a ⟨le_rfl,hab⟩)
  have hCoef (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ ω, phaseCoefficientsSqDist (X t ω) (Y t ω) ∂P.law) ≤ 2*M := by
    calc
      _ ≤ ∫ ω, 2*(X t ω - Y t ω)^2 ∂P.law := by
        apply integral_mono (hInt t ht) ((hCoarse t ht).1.integrable_sq.const_mul 2)
        intro ω
        exact phaseCoefficientsSqDist_le_two_sq _ _
      _ = 2*q t := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hMt t ht) (by norm_num)
  have hM' : M ≤ (1/2)*M := by
    refine csSup_le ⟨q a, mem_image_of_mem q ⟨le_rfl,hab⟩⟩ ?_
    rintro _ ⟨t,ht,rfl⟩
    have h := (localPhaseDifference_memLp_and_sq_le hNoise ht.1
      (hX.restrict le_rfl ht.2) (hY.restrict le_rfl ht.2) hStart
        (fun s hs => hCoef s ⟨hs.1,hs.2.trans ht.2⟩)).2
    refine h.trans ?_
    calc
      _ = (8*((δ^2*(t-a)+1)*(t-a)))*M := by ring
      _ ≤ (8*K)*M := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hFactor t ht) (by norm_num)) hM
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [K,L]; linarith [hShort]) hM
  have hZero : q b = 0 := le_antisymm ((hMt b ⟨hab,le_rfl⟩).trans (by linarith)) (integral_nonneg fun _ => sq_nonneg _)
  have hLp := (hCoarse b ⟨hab,le_rfl⟩).1.integrable_sq
  have h := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hLp).mp hZero
  filter_upwards [h] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

private theorem ae_localPhase_eq_at_of_same_start {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ} (hab : a ≤ b)
    {X Y : ℝ → P.Sample → ℝ} (hX : SolvesLocalPhaseSDE P β δ spectral X a b)
    (hY : SolvesLocalPhaseSDE P β δ spectral Y a b) (hStart : X a =ᵐ[P.law] Y a) :
    X b =ᵐ[P.law] Y b := by
  let h : ℝ := (16*(1+δ^2))⁻¹
  have hp : 0 < h := by dsimp only [h]; positivity
  have h1 : h ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg δ])
  have hComp {c d : ℝ} (hcd : c ≤ d) (hLen : d-c ≤ h) :
      8*(δ^2*(d-c)+1)*(d-c) ≤ 1/2 := by
    have hδ : δ^2*(d-c) ≤ δ^2 := by
      exact (mul_le_mul_of_nonneg_left (hLen.trans h1) (sq_nonneg _)).trans_eq (mul_one _)
    have hMul := mul_le_mul (add_le_add hδ (le_rfl (a := (1 : ℝ)))) hLen
      (sub_nonneg.mpr hcd) (add_nonneg (sq_nonneg _) zero_le_one)
    have hInv : (16*(1+δ^2))*h = 1 := by dsimp only [h]; exact mul_inv_cancel₀ (by positivity)
    have hE := mul_le_mul_of_nonneg_left hMul (by norm_num : (0 : ℝ) ≤ 8)
    nlinarith only [hE,hInv]
  have hGrid (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (hT : t ≤ a+(n : ℝ)*h) :
      X t =ᵐ[P.law] Y t := by
    induction n generalizing t with
    | zero =>
      have he : t = a := le_antisymm (by simpa using hT) ht.1
      subst t
      exact hStart
    | succ n ih =>
      let c := a+(n : ℝ)*h
      by_cases htc : t ≤ c
      · exact ih t ht htc
      · have hct : c ≤ t := (lt_of_not_ge htc).le
        have hac : a ≤ c := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp.le)
        have hc : c ∈ Icc a b := ⟨hac,hct.trans ht.2⟩
        have hLen : t-c ≤ h := by
          have he : a + ((n+1 : ℕ) : ℝ)*h = c+h := by simp only [c,Nat.cast_succ]; ring
          rw [he] at hT
          linarith
        exact localPhase_eq_at_of_short_interval hNoise hct (hComp hct hLen)
          (hX.restrict hac ht.2) (hY.restrict hac ht.2) (ih c hc le_rfl)
  let n := ⌈(b-a)/h⌉₊
  have hB : b-a ≤ (n : ℝ)*h := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  exact hGrid n b ⟨hab,le_rfl⟩ (by linarith)

private theorem ae_localPhase_eq_on_Icc_of_same_start {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ}
    {X Y : ℝ → P.Sample → ℝ} (hX : SolvesLocalPhaseSDE P β δ spectral X a b)
    (hY : SolvesLocalPhaseSDE P β δ spectral Y a b) (hStart : X a =ᵐ[P.law] Y a) :
    ∀ᵐ ω ∂P.law, ∀ t ∈ Icc a b, X t ω = Y t ω := by
  have hRat : ∀ᵐ ω ∂P.law, ∀ q : ℚ, (q : ℝ) ∈ Icc a b → X q ω = Y q ω := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : (q : ℝ) ∈ Icc a b
    · exact (ae_localPhase_eq_at_of_same_start hNoise hq.1 (hX.restrict le_rfl hq.2)
        (hY.restrict le_rfl hq.2) hStart).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [hRat,hStart,hX.2.1,hY.2.1] with ω hq hk hp hq' t ht
  rcases ht.1.eq_or_lt with rfl | hat
  · exact hk
  · obtain ⟨q,_,hLt,hT⟩ := Real.exists_seq_rat_strictMono_tendsto t
    have hM : ∀ᶠ n in atTop, (q n : ℝ) ∈ Icc a b :=
      (hT.eventually_const_lt hat).mono fun n hn => ⟨hn.le,(hLt n).le.trans ht.2⟩
    have hW : Tendsto (fun n => (q n : ℝ)) atTop (𝓝[Icc a b] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hT,hM⟩
    have hP := Filter.Tendsto.comp (hp t ht) hW
    have hQ := Filter.Tendsto.comp (hq' t ht) hW
    have hE : (fun n => X (q n : ℝ) ω) =ᶠ[atTop] fun n => Y (q n : ℝ) ω :=
      hM.mono fun n hn => hq (q n) hn
    exact tendsto_nhds_unique (hP.congr' hE) hQ

/-- Two finite-start solutions agree on any overlap where their initial
values agree, provided their Brownian driver and parameters are shared. -/
theorem ae_solvesLocalPhaseSDE_eq_on_overlap {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a₁ b₁ a₂ b₂ a b : ℝ}
    {X Y : ℝ → P.Sample → ℝ}
    (hX : SolvesLocalPhaseSDE P β δ spectral X a₁ b₁)
    (hY : SolvesLocalPhaseSDE P β δ spectral Y a₂ b₂)
    (ha₁ : a₁ ≤ a) (hb₁ : b ≤ b₁) (ha₂ : a₂ ≤ a) (hb₂ : b ≤ b₂)
    (hStart : X a =ᵐ[P.law] Y a) :
    ∀ᵐ ω ∂P.law, ∀ t ∈ Icc a b, X t ω = Y t ω :=
  ae_localPhase_eq_on_Icc_of_same_start hNoise (hX.restrict ha₁ hb₁) (hY.restrict ha₂ hb₂) hStart

/-- A finite-start solution agrees with any solution of the global
contract driven by the same noise and having the same starting value. -/
theorem ae_solvesLocalPhaseSDE_eq_global {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ}
    {X : ℝ → P.Sample → ℝ} (hX : SolvesLocalPhaseSDE P β δ spectral X a b)
    (hP : SolvesPhaseSDE P β δ) (hStart : X a =ᵐ[P.law] P.phase spectral a) :
    ∀ᵐ ω ∂P.law, ∀ t ∈ Icc a b, X t ω = P.phase spectral t ω :=
  ae_localPhase_eq_on_Icc_of_same_start hNoise hX
    (solvesLocalPhaseSDE_of_solvesPhaseSDE hP spectral a b) hStart

theorem solvesLocalPhaseSDE_phaseEulerUniformLimit {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) (β δ spectral : ℝ) {a b : ℝ} (hab : a ≤ b)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀) :
    SolvesLocalPhaseSDE P β δ spectral (phaseEulerUniformLimit P β δ spectral a b x₀) a b := by
  refine ⟨fun _ ht => measurable_phaseEulerUniformLimit_past hab hx₀ ht.1, ?_, ?_⟩
  · rcases hab.eq_or_lt with rfl | hab
    · simp only [Icc_self]
      exact Eventually.of_forall fun _ => continuousOn_singleton _ _
    · exact ae_continuousOn_phaseEulerUniformLimit hNoise β δ spectral hab hx₀
  · intro c d hc hd hcd
    rcases hab.eq_or_lt with rfl | hab
    · have hca : c = a := le_antisymm (hcd.trans hd) hc
      have hda : d = a := le_antisymm hd (hc.trans hcd)
      subst c
      subst d
      simp [phaseNoiseSum, phaseWithSameNoise, noiseIncrement]
    · exact phaseEulerUniformLimit_solves_interval hNoise β δ spectral hab hx₀ hc hd hcd

/-- Restarting a finite solution at any deterministic time within its
interval gives the same path on the remaining subinterval. -/
theorem ae_phaseEulerUniformLimit_restart {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) (β δ spectral : ℝ) {a b c d : ℝ} (hab : a ≤ b)
    (hc : a ≤ c) (hd : d ≤ b) (hcd : c ≤ d)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀) :
    let X := phaseEulerUniformLimit P β δ spectral a b x₀
    ∀ᵐ ω ∂P.law, ∀ t ∈ Icc c d,
      X t ω = phaseEulerUniformLimit P β δ spectral c d (X c) t ω := by
  let X := phaseEulerUniformLimit P β δ spectral a b x₀
  have hX := solvesLocalPhaseSDE_phaseEulerUniformLimit hNoise β δ spectral hab hx₀
  have hXC := measurable_phaseEulerUniformLimit_past hab hx₀ hc
    (β := β) (δ := δ) (spectral := spectral)
  have hY := solvesLocalPhaseSDE_phaseEulerUniformLimit hNoise β δ spectral hcd hXC
  exact ae_solvesLocalPhaseSDE_eq_on_overlap hNoise hX hY hc hd le_rfl le_rfl
    (Eventually.of_forall fun ω => (phaseEulerUniformLimit_start hcd (X c) ω).symm)

/-- The same-driver order holds for all finite solutions satisfying the
local phase contract, including a restriction of a longer solution. -/
theorem ae_solvesLocalPhaseSDE_le_on_overlap {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral₁ spectral₂ a₁ b₁ a₂ b₂ a b : ℝ}
    (hβ : 0 ≤ β) (hSpec : spectral₁ ≤ spectral₂) (hab : a ≤ b)
    {X Y : ℝ → P.Sample → ℝ}
    (hX : SolvesLocalPhaseSDE P β δ spectral₁ X a₁ b₁)
    (hY : SolvesLocalPhaseSDE P β δ spectral₂ Y a₂ b₂)
    (ha₁ : a₁ ≤ a) (hb₁ : b ≤ b₁) (ha₂ : a₂ ≤ a) (hb₂ : b ≤ b₂)
    (hStart : ∀ᵐ ω ∂P.law, X a ω ≤ Y a ω) :
    ∀ᵐ ω ∂P.law, ∀ t ∈ Icc a b, X t ω ≤ Y t ω := by
  have hXa := (hX.restrict ha₁ hb₁).1 a ⟨le_rfl,hab⟩
  have hYa := (hY.restrict ha₂ hb₂).1 a ⟨le_rfl,hab⟩
  have hEX := solvesLocalPhaseSDE_phaseEulerUniformLimit hNoise β δ spectral₁ hab hXa
  have hEY := solvesLocalPhaseSDE_phaseEulerUniformLimit hNoise β δ spectral₂ hab hYa
  have hXEq := ae_solvesLocalPhaseSDE_eq_on_overlap hNoise hX hEX ha₁ hb₁ le_rfl le_rfl
    (Eventually.of_forall fun ω => (phaseEulerUniformLimit_start hab (X a) ω).symm)
  have hYEq := ae_solvesLocalPhaseSDE_eq_on_overlap hNoise hY hEY ha₂ hb₂ le_rfl le_rfl
    (Eventually.of_forall fun ω => (phaseEulerUniformLimit_start hab (Y a) ω).symm)
  filter_upwards [hXEq, hYEq, ae_phaseEulerUniformLimit_le_of_le hNoise hβ hSpec hab hXa hYa hStart]
    with ω hXω hYω hO t ht
  rw [hXω t ht, hYω t ht]
  exact hO t ht

end SineBetaMom

end
