module

public import SineBetaMom.MonicMoments
public import SineBetaMom.SpectralLaurentJacobian
import Mathlib.Analysis.Calculus.FDeriv.Pi

@[expose] public section

open scoped BigOperators

namespace SineBetaMom

/-- The real chart has a total mass coordinate, two real coordinates per
open-disk coefficient, and a terminal phase. Its rank is `n+1`. -/
abbrev KNChartIndex (n : ℕ) := Unit ⊕ ((Fin n × Fin 2) ⊕ Unit)

abbrev KNChart (n : ℕ) := KNChartIndex n → ℝ

def knMassIndex (n : ℕ) : KNChartIndex n := .inl ()

def knDiskIndex {n : ℕ} (j : Fin n) (a : Fin 2) : KNChartIndex n := .inr (.inl (j,a))

def knTerminalIndex (n : ℕ) : KNChartIndex n := .inr (.inr ())

/-- The same indices label the Laurent moments of degrees zero, the paired
degrees ±1 through ±n, and degree n+1. This shifts degrees by n. -/
def knMomentPosition (n : ℕ) : KNChartIndex n → Fin ((n+1)*2)
  | .inl _ => ⟨n, by omega⟩
  | .inr (.inl (j,a)) =>
      if a = 0 then ⟨n+(j.val+1), by omega⟩ else ⟨n-(j.val+1), by omega⟩
  | .inr (.inr _) => ⟨2*n+1, by omega⟩

theorem knMomentPosition_bijective (n : ℕ) : Function.Bijective (knMomentPosition n) := by
  constructor
  · let decode (v : Fin ((n+1)*2)) : KNChartIndex n :=
      if h : v.val < n then knDiskIndex ⟨n-v.val-1, by omega⟩ 1
      else if hm : v.val = n then knMassIndex n
      else if ht : v.val = 2*n+1 then knTerminalIndex n
      else knDiskIndex ⟨v.val-n-1, by omega⟩ 0
    apply Function.LeftInverse.injective (g := decode)
    intro i
    rcases i with u | ⟨⟨i,a⟩ | u⟩
    · cases u
      simp [knMomentPosition, decode, knMassIndex]
    · have ha : a = 0 ∨ a = 1 := by omega
      rcases ha with h | h <;> subst a
      · have hi : n+(i.val+1) ≠ 2*n+1 := by omega
        simp only [knMomentPosition, ite_true, decode]
        rw [dite_eq_right (show ¬ n+(i.val+1) < n by omega),
          dite_eq_right (show n+(i.val+1) ≠ n by omega), dite_eq_right hi]
        have hi' : (⟨n+(i.val+1)-n-1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        simp [knDiskIndex]
      · have hi : n-(i.val+1) < n := by omega
        simp only [knMomentPosition, show (1 : Fin 2) ≠ 0 by decide, ite_false, decode]
        rw [dite_eq_left hi]
        have hi' : (⟨n-(n-(i.val+1))-1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        simp [knDiskIndex, hi']
    · cases u
      simp only [knMomentPosition, decode]
      rw [dite_eq_right (show ¬ 2*n+1 < n by omega),
        dite_eq_right (show 2*n+1 ≠ n by omega)]
      simp [knTerminalIndex]
  · intro v
    by_cases hv : v.val = n
    · exact ⟨knMassIndex n, Fin.ext hv.symm⟩
    by_cases hv' : v.val = 2*n+1
    · exact ⟨knTerminalIndex n, Fin.ext hv'.symm⟩
    by_cases hlo : v.val < n
    · let j : Fin n := ⟨n-v.val-1, by omega⟩
      refine ⟨knDiskIndex j 1, Fin.ext ?_⟩
      change (if (1 : Fin 2) = 0 then n+(j.val+1) else n-(j.val+1)) = _
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      dsimp [j]
      omega
    · let j : Fin n := ⟨v.val-n-1, by omega⟩
      refine ⟨knDiskIndex j 0, Fin.ext ?_⟩
      change n+(j.val+1) = _
      dsimp [j]
      omega

noncomputable def knMomentEquiv (n : ℕ) : KNChartIndex n ≃ (Fin (n+1) × Fin 2) :=
  (Equiv.ofBijective _ (knMomentPosition_bijective n)).trans finProdFinEquiv.symm

/-- The first spectral coordinate at each atom is its raw positive weight. -/
noncomputable def knChartWeight {n : ℕ} (x : KNChart n) (j : Fin (n+1)) : ℝ :=
  x ((knMomentEquiv n).symm (j,0))

/-- The second spectral coordinate at each atom is its radian angle. -/
noncomputable def knChartAngle {n : ℕ} (x : KNChart n) (j : Fin (n+1)) : ℝ :=
  x ((knMomentEquiv n).symm (j,1))

def knLaurentExponent {n : ℕ} (i : KNChartIndex n) : ℤ :=
  (knMomentPosition n i).val - (n : ℤ)

@[simp] theorem knLaurentExponent_mass (n : ℕ) : knLaurentExponent (knMassIndex n) = 0 := by
  simp [knLaurentExponent, knMomentPosition, knMassIndex]

@[simp] theorem knLaurentExponent_disk_positive {n : ℕ} (j : Fin n) :
    knLaurentExponent (knDiskIndex j 0) = ↑j.val + 1 := by
  simp [knLaurentExponent, knMomentPosition, knDiskIndex]

@[simp] theorem knLaurentExponent_disk_negative {n : ℕ} (j : Fin n) :
    knLaurentExponent (knDiskIndex j 1) = -(↑j.val + 1) := by
  simp [knLaurentExponent, knMomentPosition, knDiskIndex,
    show (1 : Fin 2) ≠ 0 by decide, Nat.cast_sub (show j.val+1 ≤ n by omega)]

@[simp] theorem knLaurentExponent_terminal (n : ℕ) :
    knLaurentExponent (knTerminalIndex n) = ↑n + 1 := by
  simp [knLaurentExponent, knMomentPosition, knTerminalIndex]
  omega

/-- Moments as functions of the spectral coordinates. -/
noncomputable def knSpectralLaurentMoments {n : ℕ} (x : KNChart n) (i : KNChartIndex n) : ℂ :=
  ∑ j, (knChartWeight x j : ℂ) * unitPoint (knChartAngle x j)^knLaurentExponent i

/-- Disk and terminal coefficients as functions of the coefficient chart. -/
noncomputable def knChartCoefficient {n : ℕ} (x : KNChart n) (j : ℕ) : ℂ :=
  if h : j < n then
    (x (knDiskIndex ⟨j,h⟩ 0) : ℂ) + Complex.I * (x (knDiskIndex ⟨j,h⟩ 1) : ℂ)
  else unitPoint (x (knTerminalIndex n))

theorem knChartCoefficient_disk {n : ℕ} (x : KNChart n) (j : Fin n) :
    knChartCoefficient x j.val =
      (x (knDiskIndex j 0) : ℂ) + Complex.I * (x (knDiskIndex j 1) : ℂ) := by
  simp [knChartCoefficient, j.isLt]

@[simp] theorem knChartCoefficient_terminal {n : ℕ} (x : KNChart n) :
    knChartCoefficient x n = unitPoint (x (knTerminalIndex n)) := by
  simp [knChartCoefficient]

/-- Moments as functions of the mass and Szegő coordinates. -/
noncomputable def knCoefficientLaurentMoments {n : ℕ} (x : KNChart n) (i : KNChartIndex n) : ℂ :=
  (x (knMassIndex n) : ℂ) *
    match i with
    | .inl _ => 1
    | .inr (.inl (j,a)) =>
        if a = 0 then szegoMoment (knChartCoefficient x) (j.val+1)
        else star (szegoMoment (knChartCoefficient x) (j.val+1))
    | .inr (.inr _) => szegoMoment (knChartCoefficient x) (n+1)

@[simp] theorem knCoefficientLaurentMoments_mass {n : ℕ} (x : KNChart n) :
    knCoefficientLaurentMoments x (knMassIndex n) = (x (knMassIndex n) : ℂ) := by
  simp [knCoefficientLaurentMoments, knMassIndex]

theorem knCoefficientLaurentMoments_disk {n : ℕ} (x : KNChart n) (j : Fin n) (a : Fin 2) :
    knCoefficientLaurentMoments x (knDiskIndex j a) = (x (knMassIndex n) : ℂ) *
      if a = 0 then szegoMoment (knChartCoefficient x) (j.val+1)
      else star (szegoMoment (knChartCoefficient x) (j.val+1)) := rfl

@[simp] theorem knCoefficientLaurentMoments_terminal {n : ℕ} (x : KNChart n) :
    knCoefficientLaurentMoments x (knTerminalIndex n) =
      (x (knMassIndex n) : ℂ) * szegoMoment (knChartCoefficient x) (n+1) := rfl

theorem differentiable_knChartCoefficient (n j : ℕ) :
    Differentiable ℝ (fun x : KNChart n => knChartCoefficient x j) := by
  by_cases h : j < n
  · simp only [knChartCoefficient, dite_eq_left h]
    fun_prop
  · simp only [knChartCoefficient, dite_eq_right h, unitPoint]
    fun_prop

theorem differentiable_knCoefficientLaurentMoments (n : ℕ) :
    Differentiable ℝ (knCoefficientLaurentMoments (n := n)) := by
  apply differentiable_pi.mpr
  intro i
  have hS := differentiable_szegoMoment (differentiable_knChartCoefficient n)
  have hMass : Differentiable ℝ (fun x : KNChart n => (x (knMassIndex n) : ℂ)) := by fun_prop
  apply hMass.fun_mul
  rcases i with u | ⟨⟨j,a⟩ | u⟩
  · exact differentiable_const _
  · by_cases ha : a = 0
    · simp only [ha, ite_true]
      exact hS (j.val+1)
    · simp only [ha, ite_false]
      rw [Complex.star_def]
      exact Complex.differentiable_conj.comp (hS (j.val+1))
  · exact hS (n+1)

end SineBetaMom

end
