module

public import CollisionNoncollision.Form
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Finite window charts and the derivatives of their coordinate inclusions. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem windowCoordinates_spec (r : ℝ) (θ : Configuration) :
    SineBetaDLR.Configuration.ofTuple (windowCoordinates r θ) = interior r θ ∧
      windowCoordinates r θ ∈ windowTuples r (θ.count (window r)) :=
  Classical.choose_spec (exists_windowCoordinates r θ)

theorem isOpen_windowTuples (r : ℝ) (n : ℕ) : IsOpen (windowTuples r n) :=
  isOpen_set_pi (finite_univ : (univ : Set (Fin n)).Finite) fun _ _ => isOpen_Ioo

theorem ofTuple_append {n m : ℕ} (x : Tuple n) (y : Tuple m) :
    SineBetaDLR.Configuration.ofTuple (Fin.append x y) =
      (SineBetaDLR.Configuration.ofTuple x).add (SineBetaDLR.Configuration.ofTuple y) := by
  apply SineBetaDLR.Configuration.ext_measure
  change ∑ i, Measure.dirac (Fin.append x y i) =
    (∑ i, Measure.dirac (x i)) + ∑ i, Measure.dirac (y i)
  rw [Fin.sum_univ_add]
  simp

theorem window_subset_of_le {r R : ℝ} (h : r ≤ R) : window r ⊆ window R := by
  intro x hx
  exact ⟨(neg_le_neg h).trans_lt hx.1, hx.2.trans_le h⟩

theorem interior_add_ofTuple {r R : ℝ} {n : ℕ} {x : Tuple n}
    (h : r ≤ R) (hx : x ∈ windowTuples r n) (η : Configuration) :
    interior R (η.add (SineBetaDLR.Configuration.ofTuple x)) =
      (interior R η).add (SineBetaDLR.Configuration.ofTuple x) := by
  have hmem : ∀ i, x i ∈ window R := fun i => window_subset_of_le h (hx i (mem_univ i))
  have hInside : ∀ᵐ t ∂(SineBetaDLR.Configuration.ofTuple x).measure, t ∈ window R :=
    (SineBetaDLR.ofTuple_mem_fibre x hmem).1
  apply SineBetaDLR.Configuration.ext_measure
  change (η.measure + (SineBetaDLR.Configuration.ofTuple x).measure).restrict (window R) =
    η.measure.restrict (window R) + (SineBetaDLR.Configuration.ofTuple x).measure
  rw [Measure.restrict_add, Measure.restrict_eq_self_of_ae_mem hInside]

private theorem update_append_right {m n : ℕ} (y : Tuple m) (x : Tuple n)
    (i : Fin n) (t : ℝ) :
    Fin.append y (Function.update x i t) =
      Function.update (Fin.append y x) (Fin.natAdd m i) t := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · have hne : Fin.castAdd n k ≠ Fin.natAdd m i := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
    simp [Function.update_of_ne hne]
  · by_cases hki : k = i
    · subst k
      simp
    · have hne : Fin.natAdd m k ≠ Fin.natAdd m i := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        exact hki (Fin.ext hv)
      simp [Function.update_of_ne hki, Function.update_of_ne hne]

theorem update_append_left {m n : ℕ} (y : Tuple m) (x : Tuple n)
    (i : Fin m) (t : ℝ) :
    Fin.append (Function.update y i t) x =
      Function.update (Fin.append y x) (Fin.castAdd n i) t := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · by_cases hki : k = i
    · subst k
      simp
    · have hne : Fin.castAdd n k ≠ Fin.castAdd n i := fun h => hki (Fin.castAdd_injective m n h)
      simp [Function.update_of_ne hki, Function.update_of_ne hne]
  · have hne : Fin.natAdd m k ≠ Fin.castAdd n i := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
    simp [Function.update_of_ne hne]

theorem differentiable_append_right {m n : ℕ} (y : Tuple m) :
    Differentiable ℝ (fun x : Tuple n => Fin.append y x) := by
  rw [differentiable_pi]
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using
      (differentiable_const (c := y j) : Differentiable ℝ (fun _ : Tuple n => y j))
  · simpa only [Fin.append_right] using
      ((contDiff_apply ℝ (fun _ : Fin n => ℝ) (n := 1) j).differentiable (by simp))

set_option backward.isDefEq.respectTransparency false in
/-- With the exterior coordinates fixed, the particle derivative is the
corresponding derivative in the concatenated tuple. -/
theorem fderiv_append_right_single {m n : ℕ} (y : Tuple m) (x : Tuple n)
    {G : Tuple (m + n) → ℝ} (hG : DifferentiableAt ℝ G (Fin.append y x)) (i : Fin n) :
    fderiv ℝ (fun t => G (Fin.append y t)) x (Pi.single i 1) =
      fderiv ℝ G (Fin.append y x) (Pi.single (Fin.natAdd m i) 1) := by
  have hsmall : DifferentiableAt ℝ (fun t => G (Fin.append y t)) x :=
    hG.comp x (differentiable_append_right y x)
  have hs := (show DifferentiableAt ℝ (fun t => G (Fin.append y t))
      (Function.update x i (x i)) by simpa using hsmall).hasFDerivAt.comp_hasDerivAt
      (x i) (hasDerivAt_update x i (x i))
  have hb := (show DifferentiableAt ℝ G
      (Function.update (Fin.append y x) (Fin.natAdd m i) (x i)) by
      rw [← Fin.append_right y x i, Function.update_eq_self]
      exact hG).hasFDerivAt.comp_hasDerivAt
      (x i) (hasDerivAt_update (Fin.append y x) (Fin.natAdd m i) (x i))
  have hfun : (fun t => G (Fin.append y t)) ∘ Function.update x i =
      G ∘ Function.update (Fin.append y x) (Fin.natAdd m i) := by
    funext t
    exact congrArg G (update_append_right y x i t)
  rw [hfun, Function.update_eq_self] at hs
  rw [← Fin.append_right y x i, Function.update_eq_self, Fin.append_right] at hb
  exact hs.unique hb

end

end CollisionNoncollision

end
