module

public import SineBetaMom.BrownianWeightedIntegralClock
public import SineBetaMom.BrownianWeightedIntegralUniformBlocks

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace SineBetaMom

/-- The nonnegative variance clock associated with a real weight. -/
noncomputable def brownianWeightedClock (g : ℝ → ℝ) (u : ℝ) : ℝ≥0 :=
  (∫ t in 0..u, (g t)^2).toNNReal

private theorem brownianWeightedClock_difference {g : ℝ → ℝ} (hg : Continuous g)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (brownianWeightedClock g b : ℝ) - (brownianWeightedClock g a : ℝ) =
      ∫ t in a..b, (g t)^2 := by
  have hI (u : ℝ) (hu : 0 ≤ u) : 0 ≤ ∫ t in 0..u, (g t)^2 :=
    intervalIntegral.integral_nonneg hu fun _ _ => sq_nonneg _
  have hG : Continuous (fun t => (g t)^2) := hg.pow 2
  unfold brownianWeightedClock
  rw [Real.coe_toNNReal _ (hI _ ha), Real.coe_toNNReal _ (hI _ (ha.trans hab)),
    ← intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable 0 a)
      (hG.intervalIntegrable a b)]
  ring

private theorem brownianWeightedClock_le {g : ℝ → ℝ} (hg : Continuous g)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : brownianWeightedClock g a ≤ brownianWeightedClock g b := by
  apply NNReal.coe_le_coe.mp
  rw [← sub_nonneg, brownianWeightedClock_difference hg ha hab]
  exact intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _

private theorem hasLaw_brownianWeightedClockBlocks {J : Type*} [Fintype J]
    {ν : Measure OneSidedRealPath}
    (hν : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) ν)
    {g : ℝ → ℝ} (hg : Continuous g) {a b : J → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hab : ∀ j, a j ≤ b j) (hDisjoint : ∀ j k, j ≠ k → b j ≤ a k ∨ b k ≤ a j) :
    HasLaw (fun p : OneSidedRealPath => fun j =>
        p (brownianWeightedClock g (b j)) - p (brownianWeightedClock g (a j)))
      (Measure.pi fun j => gaussianReal 0 ((∫ t in a j..b j, (g t)^2).toNNReal)) ν := by
  let W (u : ℝ≥0) (p : OneSidedRealPath) := p u
  let l (j : J) := brownianWeightedClock g (a j)
  let r (j : J) := brownianWeightedClock g (b j)
  have hlr (j : J) : l j ≤ r j := brownianWeightedClock_le hg (ha j) (hab j)
  have hD (j k : J) (hjk : j ≠ k) : r j ≤ l k ∨ r k ≤ l j :=
    (hDisjoint j k hjk).imp
      (brownianWeightedClock_le hg ((ha j).trans (hab j)))
      (brownianWeightedClock_le hg ((ha k).trans (hab k)))
  have hInd := iIndepFun_brownianDisjointIncrements (B := W) hν hlr hD
  have hCoord (j : J) : HasLaw (fun p : OneSidedRealPath => W (r j) p - W (l j) p)
      (gaussianReal 0 ((∫ t in a j..b j, (g t)^2).toNNReal)) ν := by
    have hN : nndist (r j : ℝ) (l j : ℝ) = ((∫ t in a j..b j, (g t)^2).toNNReal) := by
      apply NNReal.coe_injective
      change dist (r j : ℝ) (l j : ℝ) = _
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hlr j)))]
      rw [show (r j : ℝ) - (l j : ℝ) = _ from brownianWeightedClock_difference hg (ha j) (hab j),
        Real.coe_toNNReal _ (intervalIntegral.integral_nonneg (hab j) fun _ _ => sq_nonneg _)]
    rw [← hN]
    exact hν.hasLaw_sub (r j) (l j)
  refine ⟨AEMeasurable.of_eval fun j => (hCoord j).aemeasurable, ?_⟩
  change ν.map (fun p j => W (r j) p - W (l j) p) = _
  rw [hInd.map_fun_eq_pi_map (fun j => (hCoord j).aemeasurable)]
  congr 1
  funext j
  exact (hCoord j).map_eq

private theorem map_keepWeight_eq_of_sectionMap {D Ω Ω' E : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    {η : Measure D} {μ : Measure Ω} {ν : Measure Ω'} [SFinite μ] [SFinite ν]
    {F : D × Ω → E} {G : D × Ω' → E} (hF : Measurable F) (hG : Measurable G)
    (hLaw : ∀ᵐ d ∂η, μ.map (fun p => F (d,p)) = ν.map (fun p => G (d,p))) :
    (η.prod μ).map (fun p : D × Ω => (p.1,F p)) =
      (η.prod ν).map (fun p : D × Ω' => (p.1,G p)) := by
  have hF' := measurable_fst.prodMk hF
  have hG' := measurable_fst.prodMk hG
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hF' hs, Measure.map_apply hG' hs, Measure.prod_apply (hF' hs),
    Measure.prod_apply (hG' hs)]
  apply lintegral_congr_ae
  filter_upwards [hLaw] with d hd
  let C := Prod.mk d ⁻¹' s
  have hC : MeasurableSet C := measurable_prodMk_left hs
  change μ ((fun p => F (d,p)) ⁻¹' C) = ν ((fun p => G (d,p)) ⁻¹' C)
  have hFd : Measurable (fun p => F (d,p)) := hF.comp measurable_prodMk_left
  have hGd : Measurable (fun p => G (d,p)) := hG.comp measurable_prodMk_left
  rw [← Measure.map_apply hFd hC, ← Measure.map_apply hGd hC, hd]

/-- Conditional on the weight environment, the entire finite row of
disjoint-interval Itô integrals is the corresponding increment row of
independent Brownian motion read at the integrated squared weight. -/
theorem exists_joint_brownianUniformWeightedBlockClock {D J : Type*} [MeasurableSpace D]
    [Fintype J] [DecidableEq J] {η : Measure D} [IsProbabilityMeasure η]
    {μ ν : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hν : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) ν)
    {g : D × ℝ → ℝ} (hG : Measurable g) (hC : ∀ᵐ d ∂η, Continuous (fun u => g (d,u)))
    {a b : J → ℝ} (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j)
    (hDisjoint : ∀ j k, j ≠ k → b j ≤ a k ∨ b k ≤ a j) :
    ∃ I : D × OneSidedRealPath → J → ℝ, Measurable I ∧
      (∀ j, TendstoInMeasure (η.prod μ) (fun n (p : D × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
          (fun u => g (p.1,u)) (a j) (b j) n p.2) atTop (fun p => I p j)) ∧
      (η.prod μ).map (fun p : D × OneSidedRealPath => (p.1, I p)) =
        (η.prod ν).map (fun p : D × OneSidedRealPath => (p.1, fun j =>
          p.2 (brownianWeightedClock (fun t => g (p.1,t)) (b j)) -
          p.2 (brownianWeightedClock (fun t => g (p.1,t)) (a j)))) := by
  let : IsProbabilityMeasure μ := hμ.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure ν := hν.isGaussianProcess.isProbabilityMeasure
  have hJ (j : J) := exists_joint_brownianUniformWeightedIntegral hμ hν hG hC (ha j) (hab j)
  choose L hLM hLS hLP _hSingleLaw using hJ
  let I (p : D × OneSidedRealPath) (j : J) := L j p
  refine ⟨I, Measurable.of_eval hLM, hLP, ?_⟩
  let A (u : ℝ) (d : D) := brownianWeightedClock (fun t => g (d,t)) u
  let V (p : D × OneSidedRealPath) (j : J) := p.2 (A (b j) p.1) - p.2 (A (a j) p.1)
  have hAM (u : ℝ) (hu : 0 ≤ u) : Measurable (A u) := by
    unfold A brownianWeightedClock
    apply continuous_real_toNNReal.measurable.comp
    simp only [intervalIntegral.integral_of_le hu]
    exact ((hG.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ).restrict (Ioc 0 u))).measurable
  have hEval : Continuous (fun p : OneSidedRealPath × ℝ≥0 => p.1 p.2) := continuous_eval
  have hW (u : ℝ) (hu : 0 ≤ u) : Measurable (fun p : D × OneSidedRealPath => p.2 (A u p.1)) :=
    hEval.measurable.comp (measurable_snd.prodMk ((hAM u hu).comp measurable_fst))
  have hV : Measurable V := Measurable.of_eval fun j =>
    (hW (b j) ((ha j).trans (hab j))).sub (hW (a j) (ha j))
  apply map_keepWeight_eq_of_sectionMap (Measurable.of_eval hLM) hV
  filter_upwards [hC, ae_all_iff.mpr hLS] with d hd hLd
  have hVL := hasLaw_brownianWeightedClockBlocks hν hd ha hab hDisjoint
  obtain ⟨Z,hZ,hZL⟩ := exists_brownianUniformWeightedBlockIntegrals hμ
    (fun _ => hd) ha hab hDisjoint
  have hEach (j : J) : (fun p => I (d,p) j) =ᵐ[μ] (fun p => Z p j) :=
    tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hLd j).2)
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hZL j).2)
  have hIZ : (fun p => I (d,p)) =ᵐ[μ] Z := by
    filter_upwards [ae_all_iff.mpr hEach] with p hp
    exact funext hp
  exact (hZ.congr hIZ).map_eq.trans hVL.map_eq.symm


/-- The same joint clock law holds for any specified versions of the
disjoint-interval integrals with the exact joint probability limits. -/
theorem map_brownianUniformWeightedBlockClock_of_tendstoInMeasure {D J : Type*}
    [MeasurableSpace D] [Fintype J] [DecidableEq J] {η : Measure D} [IsProbabilityMeasure η]
    {μ ν : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hν : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) ν)
    {g : D × ℝ → ℝ} (hG : Measurable g) (hC : ∀ᵐ d ∂η, Continuous (fun u => g (d,u)))
    {a b : J → ℝ} (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j)
    (hDisjoint : ∀ j k, j ≠ k → b j ≤ a k ∨ b k ≤ a j)
    {I : D × OneSidedRealPath → J → ℝ}
    (hI : ∀ j, TendstoInMeasure (η.prod μ) (fun n (p : D × OneSidedRealPath) =>
      brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
        (fun u => g (p.1,u)) (a j) (b j) n p.2) atTop (fun p => I p j)) :
    (η.prod μ).map (fun p : D × OneSidedRealPath => (p.1, I p)) =
      (η.prod ν).map (fun p : D × OneSidedRealPath => (p.1, fun j =>
        p.2 (brownianWeightedClock (fun t => g (p.1,t)) (b j)) -
        p.2 (brownianWeightedClock (fun t => g (p.1,t)) (a j)))) := by
  obtain ⟨Z,_,hZ,hLaw⟩ :=
    exists_joint_brownianUniformWeightedBlockClock hμ hν hG hC ha hab hDisjoint
  have hEach (j : J) : (fun p => I p j) =ᵐ[η.prod μ] (fun p => Z p j) :=
    tendstoInMeasure_ae_unique (hI j) (hZ j)
  have hEq : I =ᵐ[η.prod μ] Z := by
    filter_upwards [ae_all_iff.mpr hEach] with p hp using funext hp
  exact (Measure.map_congr (hEq.mono fun p hp => congrArg (Prod.mk p.1) hp)).trans hLaw

end SineBetaMom

end
