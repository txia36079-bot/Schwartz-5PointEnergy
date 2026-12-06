module

public import FivePointEnergy.Tasks.G6.FrameDeterminantBounds
public import FivePointEnergy.Tasks.G6.LocalNormalForm.ShapeBox
import all FivePointEnergy.Tasks.G6.LocalNormalForm.ShapeBox
import all FivePointEnergy.Tasks.G6.LocalNormalForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A multi-potential shape certificate whose frame bound comes from the projected determinant. -/

open scoped InnerProductSpace

@[expose] public section

namespace FivePointEnergy.Tasks.G6.DeterminantShape

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open LocalNormalForm

def tangentCofactorQ : ℕ → ℚ → ℚ → ℚ
  | 0, _, _ => 1
  | n + 1, t, u => u * tangentCofactorQ n t u + ((n : ℚ) + 2) * t ^ (n + 1)

def potentialCofactorQ (p : PotentialId) (t u : ℚ) : ℚ :=
  match p with
  | .g3 => tangentCofactorQ 1 t u
  | .g4 => tangentCofactorQ 2 t u
  | .g5Flat => tangentCofactorQ 3 t u
  | .g6 => tangentCofactorQ 4 t u
  | .g10Sharp => tangentCofactorQ 8 t u + 13 * tangentCofactorQ 3 t u + 68
  | .g10SharpSharp => tangentCofactorQ 8 t u + 28 * tangentCofactorQ 3 t u + 102

def slopeQ : PotentialId → ℚ → ℚ
  | .g3, b => 3 * b ^ 2
  | .g4, b => 4 * b ^ 3
  | .g5Flat, b => 5 * b ^ 4 - 25
  | .g6, b => 6 * b ^ 5
  | .g10Sharp, b => 10 * b ^ 9 + 65 * b ^ 4 + 136 * b
  | .g10SharpSharp, b => 10 * b ^ 9 + 140 * b ^ 4 + 204 * b

def coefficients (p : PotentialId) (b : Block) (f η : ℚ) : ℚ × ℚ × ℚ :=
  let k₁ := potentialCofactorQ p 1 (ringLower b)
  let k₂ := potentialCofactorQ p 2 (crossLower b)
  let s₀ := slopeQ p 0
  let s₁ := slopeQ p 1
  let Q := ringCentroidUpper b
  let Z := axialUpper b
  (4 * s₀ + 8 * k₂ * f,
   s₁ + k₁ * (4 * (1 - η) * f - Q),
   8 * k₂ * (halfLengthSqBounds b).1 - 3 * max 0 (k₁ * (4 * (η⁻¹ - 1) * Z + Q) - s₁))

def check (p : PotentialId) (b : Block) (f η : ℚ) : Bool :=
  let c := coefficients p b f η
  decide (0 < (b 0).xlo ∧ (b 1).yhi < 0 ∧ 0 < (b 3).ylo ∧
    0 < (halfLengthSqBounds b).1 ∧ 0 < η ∧ η ≤ 1 ∧ 0 ≤ ringLower b ∧ 0 ≤ crossLower b ∧
    f ≤ 3/2 ∧ f*(3-f) ≤ FrameDeterminantBounds.lower b ∧
    0 < c.1 ∧ 0 < c.2.2 ∧ 4 * (slopeQ p 2) ^ 2 < c.1 * c.2.1)

private theorem tangentCofactorQ_cast (n : ℕ) (t u : ℚ) :
    (tangentCofactorQ n t u : ℝ) = tangentCofactor n t u := by
  induction n with
  | zero => simp [tangentCofactorQ, tangentCofactor]
  | succ n ih =>
    simp only [tangentCofactorQ, tangentCofactor, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_ofNat, ih]

private theorem potentialCofactorQ_cast (p : PotentialId) (t u : ℚ) :
    (potentialCofactorQ p t u : ℝ) = potentialCofactor p t u := by
  cases p <;> simp [potentialCofactorQ, potentialCofactor, tangentCofactorQ_cast]

private theorem slopeQ_cast (p : PotentialId) (b : ℚ) :
    (slopeQ p b : ℝ) = PairTangent.slope p b := by
  cases p <;> simp [slopeQ, PairTangent.slope]

private theorem coeff_cast (p : PotentialId) (b : Block) (f η : ℚ) :
    let c := coefficients p b f η
    (c.1 : ℝ) = shapeA p (crossLower b) f ∧
    (c.2.1 : ℝ) = shapeC p (ringLower b) f (ringCentroidUpper b) η ∧
    (c.2.2 : ℝ) = shapeD p (ringLower b) (crossLower b) (halfLengthSqBounds b).1
      (axialUpper b) (ringCentroidUpper b) η := by
  simp only [coefficients, shapeA, shapeC, shapeD, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_max, Rat.cast_inv, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one,
    potentialCofactorQ_cast, slopeQ_cast]
  exact ⟨rfl, rfl, rfl⟩

private theorem no_zero_shape_any (p : PotentialId) {b : Block} {x : Configuration}
    (hx : Contains b x) (hd : parametersOf x ∈ p.domain)
    (hs₀ : 0 < (b 0).xlo) (hs₁ : (b 1).yhi < 0) (hs₃ : 0 < (b 3).ylo)
    {s : PoleAxis (point x 0) (point x 2)} {w : E3} {d : ℝ}
    (hc : point x 1 + point x 3 + point x 4 = w + d • s.direction) :
    ‖s.midpoint‖ ≠ 0 ∨ ‖w‖ ≠ 0 ∨ dotSquareSum (point x 1) (point x 3) (point x 4) s.direction ≠ 0 := by
  have hdΩ := Task_G6_4.domain_subset_omegaStar p hd
  obtain ⟨_, _, _, _, _, _, _, hz⟩ := hdΩ
  have hpar := from_cubeCoordinates (show (x 0).2 = 0 from hz)
  have hsigns : 0 < cubeCoordinates x 0 ∧ cubeCoordinates x 2 < 0 ∧ 0 < cubeCoordinates x 6 :=
    ⟨(Rat.cast_pos.mpr hs₀).trans_le (hx 0).1,
      (hx 1).2.2.2.trans_lt (Rat.cast_lt_zero.mpr hs₁),
      (Rat.cast_pos.mpr hs₃).trans_le (hx 3).2.2.1⟩
  have hc₀ := @eq_center_of_zero_shape (cubeCoordinates x) hsigns
  rw [hpar] at hc₀
  by_contra! he
  have hp := hc₀ hc he.1 he.2.1 he.2.2
  exact outside_local_of_domain p hd ⟨tbpCenter, fun _ => by simp, by simpa only [hp] using hpar⟩

theorem sound (p : PotentialId) {b : Block} {f η : ℚ} (h : check p b f η = true) :
    StrictOnBlock p b := by
  obtain ⟨h₀,h₁,h₃,hR,hη,hη₁,hr,hc,hf,hdet,hA,hD,hAC⟩ := of_decide_eq_true h
  intro x hx hd
  have ha := point_unit x 0
  have hb := point_unit x 2
  have hne : point x 0 ≠ point x 2 := by
    intro he
    have hp := (base_mem hx 0 2).2
    have hbase : base (point x 0) (point x 2) = 4 := by
      rw [← he, base, real_inner_self_eq_norm_sq, ha]
      norm_num
    rw [hbase] at hp
    have hR' := Rat.cast_pos (K := ℝ).mpr hR
    simp only [halfLengthSqBounds, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] at hR'
    linarith only [hp,hR']
  let s := PoleAxis.ofUnit ha hb hne
  let v := point x 1 + point x 3 + point x 4
  let d := ⟪v, s.direction⟫_ℝ
  let w := v - d • s.direction
  have hcen := centroid_decomposition v s.direction s.direction_unit
  have hsh : ShapeBounds s (point x 1) (point x 3) (point x 4) w d
      (ringLower b) (crossLower b) f (halfLengthSqBounds b).1 (axialUpper b)
      (ringCentroidUpper b) η :=
    ⟨⟨point_unit _ _,point_unit _ _,point_unit _ _⟩, hcen.1, hcen.2,
      FrameDeterminantBounds.frame_le hx s hR f hf hdet, (halfLengthSq_mem hx s).1,
      axial_le hx s hR, ringCentroid_le hx, Rat.cast_nonneg.mpr hr, ringLower_sound hx,
      Rat.cast_nonneg.mpr hc, crossLower_sound hx, Rat.cast_pos.mpr hη, by exact_mod_cast hη₁⟩
  obtain ⟨hA', hC', hD'⟩ := coeff_cast p b f η
  have hlA : 0 < shapeA p (crossLower b) f := hA' ▸ Rat.cast_pos.mpr hA
  have hlD : 0 < shapeD p (ringLower b) (crossLower b) (halfLengthSqBounds b).1
      (axialUpper b) (ringCentroidUpper b) η := hD' ▸ Rat.cast_pos.mpr hD
  have hlAC : (2 * PairTangent.slope p 2) ^ 2 < shapeA p (crossLower b) f *
      shapeC p (ringLower b) f (ringCentroidUpper b) η := by
    rw [← hA', ← hC']
    have hs2 : PairTangent.slope p (2 : ℝ) = (slopeQ p 2 : ℝ) := by
      simpa only [Rat.cast_ofNat] using (slopeQ_cast p 2).symm
    rw [hs2]
    have hAC' : ((4 * (slopeQ p 2) ^ 2 : ℚ) : ℝ) <
        (((coefficients p b f η).1 * (coefficients p b f η).2.1 : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hAC
    push_cast at hAC'
    nlinarith only [hAC']
  have hlt := groupedEnergy_gt p hsh hlA hlD hlAC (no_zero_shape_any p hx hd h₀ h₁ h₃ hcen.1)
  change energy p.potential tbp < energy p.potential (avatar (parametersOf x))
  rw [energy_eq_groupedEnergy p (avatar (parametersOf x))]
  exact hlt

end FivePointEnergy.Tasks.G6.DeterminantShape
