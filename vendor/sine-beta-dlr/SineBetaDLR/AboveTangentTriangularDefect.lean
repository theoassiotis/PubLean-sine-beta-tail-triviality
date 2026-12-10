module

public import SineBetaDLR.AboveTangentTriangularBox
public import Mathlib.Analysis.Calculus.FDeriv.Pi

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SineBetaDLR

noncomputable section

private theorem integral_transportBoxVolume_insertNth {n : ℕ} {a b : ℝ}
    (i : Fin (n + 1)) {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContinuousOn f (transportBox (n + 1) a b)) :
    (∫ z, f z ∂transportBoxVolume (n + 1) a b) =
      ∫ y, (∫ x in Icc a b, f (i.insertNth (α := fun _ => ℝ) x y))
        ∂transportBoxVolume n a b := by
  let e : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hE (p : ℝ × (Fin n → ℝ)) : e p = i.insertNth (α := fun _ => ℝ) p.1 p.2 := rfl
  have hme : MeasurePreserving e
      ((volume.restrict (Icc a b)).prod (transportBoxVolume n a b))
      (transportBoxVolume (n + 1) a b) := by
    rw [transportBoxVolume_eq_pi, transportBoxVolume_eq_pi]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) =>
      volume.restrict (Icc a b)) i).symm
  rw [← hme.integral_comp' f]
  have hi := (hme.integrable_comp_emb e.measurableEmbedding).2 (integrable_transportBoxVolume hf)
  calc
    _ = ∫ x in Icc a b, ∫ y, f (e (x, y)) ∂transportBoxVolume n a b :=
      integral_prod (fun w => f (e w)) hi
    _ = ∫ y, (∫ x in Icc a b, f (e (x, y))) ∂transportBoxVolume n a b :=
      integral_integral_swap (f := fun x y => f (e (x, y))) hi
    _ = _ := by simp only [hE]

private theorem mem_transportBox_insertNth {n : ℕ} {a b x : ℝ} (i : Fin (n + 1))
    {y : Fin n → ℝ} (hx : x ∈ Icc a b) (hy : y ∈ transportBox n a b) :
    i.insertNth (α := fun _ => ℝ) x y ∈ transportBox (n + 1) a b := by
  rw [mem_transportBox, i.forall_iff_succAbove]
  simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
    And.intro hx (mem_transportBox.mp hy)

private theorem continuous_transportInsertNth {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ) :
    Continuous (fun x : ℝ => i.insertNth (α := fun _ => ℝ) x y) := by
  apply continuous_pi
  rw [i.forall_iff_succAbove]
  constructor
  · simp only [Fin.insertNth_apply_same]
    exact continuous_id
  · intro j
    simp only [Fin.insertNth_apply_succAbove]
    exact continuous_const

/-- The diagonal derivative terms give a nonpositive total defect on the source box. -/
theorem BoxDensityTriangularTransport.integral_log_defect_nonpos
    {X : Type*} [TopologicalSpace X] {n : ℕ} {a b : ℝ}
    {f g : X → (Fin n → ℝ) → ℝ}
    (T : BoxDensityTriangularTransport a b f g) (hab : a ≤ b)
    (p : X) {f' : (Fin n → ℝ) → Fin n → ℝ}
    (hf : Continuous (f p)) (hf' : Continuous f')
    (hfp : ∀ x ∈ transportBox n a b, 0 ≤ f p x)
    (hfd : ∀ x, ∀ i, HasDerivAt (fun t => f p (Function.update x i t)) (f' x i) (x i)) :
    (∫ x, ∑ i, (Real.log (T.diagonal p x i) * f p x + (T.toFun p x i - x i) * f' x i)
      ∂transportBoxVolume n a b) ≤ 0 := by
  let φ (i : Fin n) (x : Fin n → ℝ) :=
    Real.log (T.diagonal p x i) * f p x + (T.toFun p x i - x i) * f' x i
  have hT (i : Fin n) : Continuous (fun x => T.toFun p x i) :=
    (continuous_apply i).comp (T.continuous_toFun.uncurry_left p)
  have hD (i : Fin n) : Continuous (fun x => T.diagonal p x i) :=
    (continuous_apply i).comp (T.continuous_diagonal.uncurry_left p)
  have hf'c (i : Fin n) : Continuous (fun x => f' x i) :=
    (continuous_apply i).comp hf'
  have hφ (i : Fin n) : ContinuousOn (φ i) (transportBox n a b) := by
    have hLog : ContinuousOn (fun x => Real.log (T.diagonal p x i)) (transportBox n a b) :=
      Real.continuousOn_log.comp (hD i).continuousOn (fun x hx => (T.diagonal_pos p x hx i).ne')
    exact (hLog.mul hf.continuousOn).add
      (((hT i).sub (continuous_apply i)).mul (hf'c i)).continuousOn
  change (∫ x, ∑ i, φ i x ∂transportBoxVolume n a b) ≤ 0
  rw [integral_finsetSum _ (fun i _ => integrable_transportBoxVolume (hφ i))]
  apply Finset.sum_nonpos
  intro i _
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      rw [integral_transportBoxVolume_insertNth i (hφ i)]
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem (measurableSet_transportBox n a b)] with y hy
      rw [← intervalIntegral_eq_transportBoxCoordinate hab]
      let U (x : ℝ) := i.insertNth (α := fun _ => ℝ) x y
      let t (x : ℝ) := T.toFun p (U x) i
      let d (x : ℝ) := T.diagonal p (U x) i
      let h (x : ℝ) := f p (U x)
      let h' (x : ℝ) := f' (U x) i
      have hU : Continuous U := continuous_transportInsertNth i y
      have hUb {x : ℝ} (hx : x ∈ Icc a b) : U x ∈ transportBox (n+1) a b :=
        mem_transportBox_insertNth i hx hy
      have hUi (x : ℝ) : U x i = x := Fin.insertNth_apply_same i _ _
      have hLeft : t a = a := by
        have h := T.endpoint p (U a) (hUb (left_mem_Icc.mpr hab)) i (Or.inl (hUi a))
        exact h.trans (hUi a)
      have hRight : t b = b := by
        have h := T.endpoint p (U b) (hUb (right_mem_Icc.mpr hab)) i (Or.inr (hUi b))
        exact h.trans (hUi b)
      have htd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt t (d x) x := by
        have hxi : U x i ∈ Ioo a b := by rw [hUi x]; exact hx
        have hd := T.hasDerivAt_diagonal p (U x) (hUb (Ioo_subset_Icc_self hx)) i hxi
        simpa only [U, t, d, Fin.update_insertNth, Fin.insertNth_apply_same] using hd
      have hhd (x : ℝ) (_ : x ∈ Ioo a b) : HasDerivAt h (h' x) x := by
        have hd := hfd (U x) i
        simpa only [U, h, h', Fin.update_insertNth, Fin.insertNth_apply_same] using hd
      have hh := intervalTransport_log_defect_nonpos hab hLeft hRight
        (((hT i).comp hU).continuousOn) (((hD i).comp hU).continuousOn)
        ((hf.comp hU).continuousOn) (((hf'c i).comp hU).continuousOn)
        htd hhd (fun x hx => T.diagonal_pos p (U x) (hUb hx) i)
        (fun x hx => hfp (U x) (hUb hx))
      change (∫ x in a..b, φ i (U x)) ≤ (0 : ℝ)
      simpa only [φ, t, d, h, h', U, Fin.insertNth_apply_same, Function.comp_apply] using hh

end

end SineBetaDLR

end
