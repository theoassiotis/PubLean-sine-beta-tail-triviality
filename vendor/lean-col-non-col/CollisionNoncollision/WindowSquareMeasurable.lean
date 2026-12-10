module

public import CollisionNoncollision.WindowSquare
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Borel versions of the finite-window particle derivatives and square field.
The derivatives are obtained as pointwise limits of measurable differences
of the actual fixed-exterior coordinate representative. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

noncomputable section

/-- The sector coordinate derivative, extended by zero outside its chart. -/
def sectorPartial (r : ℝ) (f : Configuration → ℝ) {n : ℕ} (i : Fin n)
    (p : Configuration × Tuple n) : ℝ :=
  if p.2 ∈ windowTuples r n then
    fderiv ℝ (sectorRep r p.1 f) p.2 (Pi.single i 1) else 0

theorem measurable_sectorRep_uncurry {f : Configuration → ℝ} (hf : Measurable f)
    (r : ℝ) (n : ℕ) : Measurable (fun p : Configuration × Tuple n => sectorRep r p.1 f p.2) := by
  have hη : Measurable (fun p : Configuration × Tuple n => exterior r p.1) :=
    (SineBetaDLR.Configuration.measurable_restrict (measurableSet_window r).compl).comp measurable_fst
  have hx : Measurable (fun p : Configuration × Tuple n => SineBetaDLR.Configuration.ofTuple p.2) :=
    (SineBetaDLR.Configuration.measurable_ofTuple n).comp measurable_snd
  exact hf.comp (SineBetaDLR.Configuration.measurable_add.comp (hη.prodMk hx))

set_option backward.isDefEq.respectTransparency false in
theorem measurable_sectorPartial {f : Configuration → ℝ}
    (hf : IsLocalSmooth f) {r : ℝ} (hr : 0 < r) {n : ℕ} (i : Fin n) :
    Measurable (sectorPartial r f i) := by
  let step (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let Q (k : ℕ) (p : Configuration × Tuple n) :=
    (p.1, Function.update p.2 i (p.2 i + step k))
  let G (p : Configuration × Tuple n) := sectorRep r p.1 f p.2
  let approx (k : ℕ) (p : Configuration × Tuple n) : ℝ :=
    if p.2 ∈ windowTuples r n then (step k)⁻¹ * (G (Q k p) - G p) else 0
  have hmG : Measurable G := measurable_sectorRep_uncurry (measurable_of_isLocal hf.1) r n
  have hmQ (k : ℕ) : Measurable (Q k) := by
    refine measurable_fst.prodMk (measurable_pi_iff.mpr ?_)
    intro j
    have hmj : Measurable (fun p : Configuration × Tuple n => p.2 j) :=
      (measurable_pi_apply j).comp
        (measurable_snd : Measurable (Prod.snd : Configuration × Tuple n → Tuple n))
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using hmj.add_const (step k)
    · simpa only [Function.update_of_ne hj] using hmj
  have hchart : MeasurableSet (windowTuples r n) := MeasurableSet.univ_pi fun _ => measurableSet_window r
  have hstep : Tendsto step atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => by change 0 < step k; dsimp [step]; positivity⟩
  apply measurable_of_tendsto_metrizable (f := approx)
  · intro k
    exact Measurable.ite (hchart.preimage measurable_snd)
      (measurable_const.mul ((hmG.comp (hmQ k)).sub hmG)) measurable_const
  apply tendsto_pi_nhds.mpr
  intro p
  by_cases hp : p.2 ∈ windowTuples r n
  · have hd := differentiableAt_sectorRep hf hr p.1 hp
    have hdu : DifferentiableAt ℝ (sectorRep r p.1 f)
        (Function.update p.2 i (p.2 i)) := by simpa using hd
    have hdline := hdu.hasFDerivAt.comp_hasDerivAt (p.2 i) (hasDerivAt_update p.2 i (p.2 i))
    simp only [Function.update_eq_self] at hdline
    have ht := hdline.tendsto_slope_zero_right.comp hstep
    simpa only [Function.comp_def, Function.update_eq_self, smul_eq_mul, approx, Q, G,
      sectorPartial, ite_eq_left hp] using ht
  · have hc : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    simpa only [approx, sectorPartial, ite_eq_right hp] using hc

theorem measurable_windowSquare {f : Configuration → ℝ}
    (hf : IsLocalSmooth f) {r : ℝ} (hr : 0 < r) : Measurable (windowSquare r f) := by
  let x (n : ℕ) (θ : Configuration) := orderedCoordinates n (interior r θ)
  let w (n : ℕ) (θ : Configuration) := ENNReal.ofReal (1 / 2 * ∑ i : Fin n,
    (sectorPartial r f i (θ, x n θ)) ^ 2)
  have hm (n : ℕ) : Measurable (w n) := by
    have hx : Measurable (x n) := (measurable_orderedCoordinates n).comp
      (SineBetaDLR.Configuration.measurable_restrict (measurableSet_window r))
    have hs (i : Fin n) : Measurable (fun θ => sectorPartial r f i (θ, x n θ)) :=
      (measurable_sectorPartial hf hr i).comp (measurable_id.prodMk hx)
    exact (measurable_const.mul (Finset.measurable_sum _ fun i _ => (hs i).pow_const 2)).ennreal_ofReal
  have he (θ : Configuration) : windowSquare r f θ = w (θ.count (window r)) θ := by
    let n := θ.count (window r)
    have hcount := θ.restrict_fibre (measurableSet_window r) (Metric.isBounded_Ioo (-r) r)
    have hx : SineBetaDLR.Configuration.ofTuple (x n θ) = interior r θ :=
      ofTuple_orderedCoordinates (measurableSet_window r) hcount
    obtain ⟨e, he⟩ := exists_equiv_of_ofTuple_eq (windowCoordinates r θ) (x n θ)
      ((windowCoordinates_spec r θ).1.trans hx.symm)
    have hmem : x n θ ∈ windowTuples r n := by
      rw [he]
      intro j _
      exact (windowCoordinates_spec r θ).2 (e j) trivial
    change windowSquare r f θ = w n θ
    rw [windowSquare_eq_of_chart hf hr θ hmem hx]
    simp only [w, sectorPartial, ite_eq_left hmem]
  rw [show windowSquare r f = fun θ => w (θ.count (window r)) θ from funext he]
  intro U hU
  have hp : (fun θ : Configuration => w (θ.count (window r)) θ) ⁻¹' U =
      ⋃ n : ℕ, ((fun θ : Configuration => θ.count (window r)) ⁻¹' {n}) ∩ (w n ⁻¹' U) := by
    ext θ
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ => hn ▸ h⟩
  rw [hp]
  exact MeasurableSet.iUnion fun n =>
    ((SineBetaDLR.Configuration.measurable_count (measurableSet_window r))
      (measurableSet_singleton n)).inter (hm n hU)

theorem measurable_squareField {f : Configuration → ℝ} (hf : IsLocalSmooth f) :
    Measurable (squareField f) :=
  Measurable.iSup fun _ => measurable_windowSquare hf (by positivity)

end

end CollisionNoncollision

end
