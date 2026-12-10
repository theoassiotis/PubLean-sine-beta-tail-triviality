module

public import SineBetaDLR.AboveTangentTriangularFamily
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SineBetaDLR

noncomputable section

/-- A closed box with a common coordinate interval. -/
def transportBox (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun _ => Icc a b)

theorem mem_transportBox {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} :
    x ∈ transportBox n a b ↔ ∀ i, x i ∈ Icc a b := by
  rw [transportBox, Set.mem_pi]
  simp only [mem_univ, true_implies]

theorem isCompact_transportBox (n : ℕ) (a b : ℝ) :
    IsCompact (transportBox n a b) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem measurableSet_transportBox (n : ℕ) (a b : ℝ) :
    MeasurableSet (transportBox n a b) :=
  (isCompact_transportBox n a b).measurableSet

theorem mem_transportBox_cons {n : ℕ} {a b x : ℝ} {y : Fin n → ℝ} :
    Fin.cons (α := fun _ => ℝ) x y ∈ transportBox (n + 1) a b ↔
      x ∈ Icc a b ∧ y ∈ transportBox n a b := by
  simp only [mem_transportBox, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]

/-- The restricted Lebesgue measure on a transport box. -/
def transportBoxVolume (n : ℕ) (a b : ℝ) : Measure (Fin n → ℝ) :=
  volume.restrict (transportBox n a b)

instance transportBoxVolume_finite (n : ℕ) (a b : ℝ) :
    IsFiniteMeasure (transportBoxVolume n a b) :=
  isFiniteMeasure_restrict.mpr (isCompact_transportBox n a b).measure_ne_top

theorem transportBoxVolume_eq_pi (n : ℕ) (a b : ℝ) :
    transportBoxVolume n a b = Measure.pi (fun _ : Fin n => volume.restrict (Icc a b)) :=
  Measure.restrict_pi_pi _ _

theorem transportBoxVolume_ne_zero {n : ℕ} {a b : ℝ} (hab : a < b) :
    transportBoxVolume n a b univ ≠ 0 := by
  rw [transportBoxVolume, Measure.restrict_apply_univ, transportBox, volume_pi_pi]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => by simp [Real.volume_Icc, hab]

theorem continuous_transportCons {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : X → ℝ} {g : X → Fin n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => Fin.cons (α := fun _ => ℝ) (f x) (g x)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using hf
  · change Continuous (fun x => g x j)
    exact (continuous_apply j).comp hg

private theorem volumePreserving_transportCons (n : ℕ) (a b : ℝ) :
    MeasurePreserving (fun x : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ => ℝ) x.1 x.2)
      ((volume.restrict (Icc a b)).prod (transportBoxVolume n a b))
      (transportBoxVolume (n + 1) a b) := by
  rw [transportBoxVolume_eq_pi, transportBoxVolume_eq_pi]
  convert ((measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => volume.restrict (Icc a b)) 0).symm) using 1
  funext p
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero']

theorem integrable_transportBoxVolume {n : ℕ} {a b : ℝ}
    {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f (transportBox n a b)) :
    Integrable f (transportBoxVolume n a b) :=
  hf.integrableOn_compact (isCompact_transportBox n a b)

theorem integral_transportBoxVolume_cons {n : ℕ} {a b : ℝ}
    {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContinuousOn f (transportBox (n + 1) a b)) :
    (∫ x, f x ∂transportBoxVolume (n + 1) a b) =
      ∫ x in Icc a b, ∫ y, f (Fin.cons x y) ∂transportBoxVolume n a b := by
  let e : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
  have hE (p : ℝ × (Fin n → ℝ)) : e p = Fin.cons p.1 p.2 := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero']
  have h := volumePreserving_transportCons n a b
  have hme : MeasurePreserving e
      ((volume.restrict (Icc a b)).prod (transportBoxVolume n a b))
      (transportBoxVolume (n + 1) a b) := by
    convert h using 1
    exact funext hE
  rw [← hme.integral_comp' f]
  have hi := (hme.integrable_comp_emb e.measurableEmbedding).2 (integrable_transportBoxVolume hf)
  calc
    _ = ∫ x in Icc a b, ∫ y, f (e (x, y)) ∂transportBoxVolume n a b :=
      integral_prod (fun w => f (e w)) hi
    _ = _ := by simp only [hE]

theorem integral_transportBoxVolume_pos {n : ℕ} {a b : ℝ} (hab : a < b)
    {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f (transportBox n a b))
    (hfp : ∀ x ∈ transportBox n a b, 0 < f x) :
    0 < ∫ x, f x ∂transportBoxVolume n a b := by
  have hNe : (transportBox n a b).Nonempty :=
    ⟨fun _ => a, mem_transportBox.mpr fun _ => left_mem_Icc.mpr hab.le⟩
  obtain ⟨x, hx, hm⟩ := (isCompact_transportBox n a b).exists_isMinOn hNe hf
  let μ := transportBoxVolume n a b
  have hvol : 0 < μ.real univ :=
    ENNReal.toReal_pos (transportBoxVolume_ne_zero hab) (measure_ne_top _ _)
  have hInt : 0 < ∫ _ : Fin n → ℝ, f x ∂μ := by
    rw [integral_const, smul_eq_mul]
    exact mul_pos hvol (hfp x hx)
  apply hInt.trans_le
  apply integral_mono_ae (integrable_const _) (integrable_transportBoxVolume hf)
  exact (ae_restrict_mem (measurableSet_transportBox n a b)).mono fun y hy => hm hy

theorem intervalIntegral_eq_transportBoxCoordinate {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) :
    (∫ x in a..b, f x) = ∫ x in Icc a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

/-- A triangular map needs only the derivatives along its diagonal slices.
The density identity is the product of those derivatives. -/
structure BoxDensityTriangularTransport {X : Type*} [TopologicalSpace X]
    {n : ℕ} (a b : ℝ) (f g : X → (Fin n → ℝ) → ℝ) where
  toFun : X → (Fin n → ℝ) → (Fin n → ℝ)
  diagonal : X → (Fin n → ℝ) → (Fin n → ℝ)
  continuous_toFun : Continuous (Function.uncurry toFun)
  continuous_diagonal : Continuous (Function.uncurry diagonal)
  mapsTo_box : ∀ p, MapsTo (toFun p) (transportBox n a b) (transportBox n a b)
  endpoint : ∀ p x, x ∈ transportBox n a b → ∀ i, x i = a ∨ x i = b → toFun p x i = x i
  diagonal_pos : ∀ p x, x ∈ transportBox n a b → ∀ i, 0 < diagonal p x i
  hasDerivAt_diagonal : ∀ p x, x ∈ transportBox n a b → ∀ i, x i ∈ Ioo a b →
    HasDerivAt (fun t => toFun p (Function.update x i t) i) (diagonal p x i) (x i)
  density_identity : ∀ p x, x ∈ transportBox n a b →
    g p (toFun p x) * (∏ i, diagonal p x i) = f p x
  integral_transport : ∀ p (H : (Fin n → ℝ) → ℝ), Continuous H →
    (∫ x, H (toFun p x) * f p x ∂transportBoxVolume n a b) =
      ∫ x, H x * g p x ∂transportBoxVolume n a b



end

end SineBetaDLR

end
