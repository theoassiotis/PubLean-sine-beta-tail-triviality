module

public import CollisionNoncollision.LocalPairSector
public import CollisionNoncollision.PairGraphEnergy
public import CollisionNoncollision.WeightedDiagonal

/-! Slicing the selected sector graph in the exterior and the remaining
coordinates, then applying Lemma 3.2 to the two colliding coordinates. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

noncomputable section

theorem lintegral_pairWeightMeasure_graph (β : ℝ) (S : Set (Tuple 2))
    {f dx dy : Tuple 2 → ℝ} (hf : Measurable f) (hx : Measurable dx) (hy : Measurable dy) :
    (∫⁻ q, pairGraphEnergy (f q) (dx q) (dy q) ∂(pairWeightMeasure β S)) =
      ∫⁻ q in S, ENNReal.ofReal ((f q ^ 2 + dx q ^ 2 + dy q ^ 2) * |q 0 - q 1| ^ β) := by
  rw [pairWeightMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_pairGapWeight β)
    (measurable_pairGraphEnergy hf hx hy)]
  apply lintegral_congr
  intro q
  simp only [Pi.mul_apply, pairGapWeight, pairGraphEnergy_eq,
    ENNReal.ofReal_mul' (Real.rpow_nonneg (abs_nonneg _) _), mul_comm]

private theorem integrableOn_sq_mul_of_pairGraph_lt_top {β : ℝ} {S : Set (Tuple 2)}
    {f dx dy : Tuple 2 → ℝ} (hf : Measurable f) (hx : Measurable dx) (hy : Measurable dy)
    (hfin : (∫⁻ q, pairGraphEnergy (f q) (dx q) (dy q) ∂(pairWeightMeasure β S)) < ⊤) :
    IntegrableOn (fun q => dx q ^ 2 * |q 0 - q 1| ^ β) S ∧
      IntegrableOn (fun q => dy q ^ 2 * |q 0 - q 1| ^ β) S := by
  rw [lintegral_pairWeightMeasure_graph β S hf hx hy] at hfin
  have aux (g : Tuple 2 → ℝ) (hg : Measurable g)
      (hgle : ∀ q, g q ^ 2 ≤ f q ^ 2 + dx q ^ 2 + dy q ^ 2) :
      IntegrableOn (fun q => g q ^ 2 * |q 0 - q 1| ^ β) S := by
    have hm : Measurable (fun q => g q ^ 2 * |q 0 - q 1| ^ β) := by fun_prop
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (lintegral_mono fun q => ?_) hfin
    have hw := Real.rpow_nonneg (abs_nonneg (q 0 - q 1)) β
    rw [Real.enorm_eq_ofReal (mul_nonneg (sq_nonneg _) hw)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hgle q) hw)
  exact ⟨aux dx hx (fun q => by nlinarith [sq_nonneg (f q), sq_nonneg (dy q)]),
    aux dy hy (fun q => by nlinarith [sq_nonneg (f q), sq_nonneg (dx q)])⟩

/-- A common graph approximation for all three components gives the uniform
trace lower bound after integrating over the exterior and the remainder. -/
theorem weightedPairGraph_lintegral_lowerBound
    {Z : Type*} [MeasurableSpace Z] {m : Measure Z} {β a b R l u ε : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ R)
    (hl : l < a - R) (hu : b + R < u)
    {f dx dy : Z × Tuple 2 → ℝ} {V X Y : ℕ → Z × Tuple 2 → ℝ}
    (hf : Measurable f) (hx : Measurable dx) (hy : Measurable dy)
    (hV : ∀ n, Measurable (V n)) (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hfin : (∫⁻ p, pairGraphEnergy (f p) (dx p) (dy p)
      ∂(m.prod (pairWeightMeasure β (univ.pi (fun _ : Fin 2 => Ioo l u))))) < ⊤)
    (hfinError : ∀ n, (∫⁻ p, pairGraphEnergy (V n p - f p) (X n p - dx p) (Y n p - dy p)
      ∂(m.prod (pairWeightMeasure β (univ.pi (fun _ : Fin 2 => Ioo l u))))) < ⊤)
    (hconv : Tendsto (fun n => ∫⁻ p,
      pairGraphEnergy (V n p - f p) (X n p - dx p) (Y n p - dy p)
      ∂(m.prod (pairWeightMeasure β (univ.pi (fun _ : Fin 2 => Ioo l u))))) atTop (𝓝 0))
    (happrox : ∀ᵐ z ∂m, ∀ n : ℕ, ∃ g : Tuple 2 → ℝ, ContDiff ℝ 1 g ∧
      ∀ q ∈ diagonalPairCenter ⁻¹' (Icc a b ×ˢ Icc (-R) R),
        g q = V n (z, q) ∧ fderiv ℝ g q (Pi.single 0 1) = X n (z, q) ∧
          fderiv ℝ g q (Pi.single 1 1) = Y n (z, q))
    (hadm : ∀ᵐ p ∂(m.prod (pairWeightMeasure β
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε)))), 1 ≤ f p) :
    m univ * (ENNReal.ofReal (2 ^ β) *
      (ENNReal.ofReal (b - a) * ENNReal.ofReal (1 / weightedTraceConstant β R))) ≤
      ∫⁻ p, pairGraphEnergy (f p) (dx p) (dy p)
        ∂(m.prod (pairWeightMeasure β (univ.pi (fun _ : Fin 2 => Ioo l u)))) := by
  let J := univ.pi (fun _ : Fin 2 => Ioo l u)
  let S := diagonalPairCenter ⁻¹' (Icc a b ×ˢ Icc (-R) R)
  let ν := pairWeightMeasure β J
  let ν' := pairWeightMeasure β (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε))
  let F (p : Z × Tuple 2) := pairGraphEnergy (f p) (dx p) (dy p)
  let Err (n : ℕ) (p : Z × Tuple 2) := pairGraphEnergy
    (V n p - f p) (X n p - dx p) (Y n p - dy p)
  let C := ENNReal.ofReal (2 ^ β) *
    (ENNReal.ofReal (b - a) * ENNReal.ofReal (1 / weightedTraceConstant β R))
  let : SigmaFinite ν := inferInstanceAs (SigmaFinite (pairWeightMeasure β J))
  let : SigmaFinite ν' := inferInstanceAs (SigmaFinite (pairWeightMeasure β _))
  have mF : Measurable F := measurable_pairGraphEnergy hf hx hy
  have mE (n : ℕ) : Measurable (Err n) :=
    measurable_pairGraphEnergy ((hV n).sub hf) ((hX n).sub hx) ((hY n).sub hy)
  have hinnerFin {A : Z × Tuple 2 → ℝ≥0∞} (hA : Measurable A)
      (hA' : (∫⁻ p, A p ∂(m.prod ν)) < ⊤) :
      ∀ᵐ z ∂m, (∫⁻ q, A (z, q) ∂ν) < ⊤ := by
    rw [lintegral_prod _ hA.aemeasurable] at hA'
    exact ae_lt_top' hA.aemeasurable.lintegral_prod_right' hA'.ne
  obtain ⟨ns, _, hs⟩ := exists_subseq_ae_inner_lintegral_tendsto_zero
    (fun n => (mE n).aemeasurable) hconv
  have hs' : S ⊆ J := diagonalPairStrip_subset_square hl hu
  have hνle : pairWeightMeasure β S ≤ ν := pairWeightMeasure_mono β hs'
  have hlocal : ∀ᵐ z ∂m, C ≤ ∫⁻ q, F (z, q) ∂ν := by
    filter_upwards [hinnerFin mF hfin, ae_all_iff.mpr (fun n => hinnerFin (mE n) (hfinError n)), hs,
      happrox, Measure.ae_ae_of_ae_prod (show ∀ᵐ p ∂(m.prod ν'), 1 ≤ f p from hadm)] with
      z hz hErr hlim ha hlow
    choose g hg hgEq using fun n : ℕ => ha (ns n)
    have hfz : Measurable (fun q => f (z, q)) := hf.comp measurable_prodMk_left
    have hxz : Measurable (fun q => dx (z, q)) := hx.comp measurable_prodMk_left
    have hyz : Measurable (fun q => dy (z, q)) := hy.comp measurable_prodMk_left
    have hlimitInt := integrableOn_sq_mul_of_pairGraph_lt_top hfz hxz hyz
      ((lintegral_mono' hνle (le_refl (fun q => F (z, q)))).trans_lt hz)
    have hstrip (n : ℕ) : particleGradientStripEnergy β R a b
        (fun q => g n q - f (z, q))
        (fun q => fderiv ℝ (g n) q (Pi.single 0 1) - dx (z, q))
        (fun q => fderiv ℝ (g n) q (Pi.single 1 1) - dy (z, q)) =
        ∫⁻ q, Err (ns n) (z, q) ∂(pairWeightMeasure β S) := by
      rw [lintegral_pairWeightMeasure_graph β S
        (show Measurable (fun q => V (ns n) (z, q) - f (z, q)) from
          ((hV _).comp measurable_prodMk_left).sub hfz)
        (show Measurable (fun q => X (ns n) (z, q) - dx (z, q)) from
          ((hX _).comp measurable_prodMk_left).sub hxz)
        (show Measurable (fun q => Y (ns n) (z, q) - dy (z, q)) from
          ((hY _).comp measurable_prodMk_left).sub hyz)]
      apply setLIntegral_congr_fun (measurable_diagonalPairCenter (measurableSet_Icc.prod measurableSet_Icc))
      intro q hq
      simp only [(hgEq n q hq).1, (hgEq n q hq).2.1, (hgEq n q hq).2.2]
    have hDiff (n : ℕ) := by
      have hG : Measurable (fun q => g n q - f (z, q)) := (hg n).continuous.measurable.sub hfz
      have hD (i : Fin 2) : Measurable (fun q => fderiv ℝ (g n) q (Pi.single i 1)) :=
        (((hg n).continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
      have hGX : Measurable (fun q => fderiv ℝ (g n) q (Pi.single 0 1) - dx (z, q)) := (hD 0).sub hxz
      have hGY : Measurable (fun q => fderiv ℝ (g n) q (Pi.single 1 1) - dy (z, q)) := (hD 1).sub hyz
      apply integrableOn_sq_mul_of_pairGraph_lt_top (β := β) (S := S) hG hGX hGY
      rw [lintegral_pairWeightMeasure_graph β S hG hGX hGY]
      exact ((hstrip n).trans_le (lintegral_mono' hνle le_rfl)).trans_lt (hErr (ns n))
    have ht : Tendsto (fun n => particleGradientStripEnergy β R a b
        (fun q => g n q - f (z, q))
        (fun q => fderiv ℝ (g n) q (Pi.single 0 1) - dx (z, q))
        (fun q => fderiv ℝ (g n) q (Pi.single 1 1) - dy (z, q))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
      rw [hstrip]
      exact lintegral_mono' hνle le_rfl
    rw [lintegral_pairWeightMeasure_graph β J hfz hxz hyz]
    exact weightedDiagonal_square_lowerBound_of_fullGraphLimit hβ0 hβ1 hR hε hεR hl hu
      hfz hxz hyz hg hlimitInt.1 hlimitInt.2 hDiff ht hlow
  rw [lintegral_prod _ mF.aemeasurable]
  rw [mul_comm (m univ), ← lintegral_const]
  exact lintegral_mono_ae hlocal

end

end CollisionNoncollision

end
