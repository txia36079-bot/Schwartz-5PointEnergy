module

public import FivePointEnergy.Tasks.G6.GroupedMomentReplay
public import FivePointEnergy.Tasks.G6.LocalNormalForm
public import FivePointEnergy.Tasks.G6.SecondMomentTail
public import FivePointEnergy.Tasks.G6.SexticDeterminantShape
public import FivePointEnergy.Tasks.G6.SexticGroupedBound
import Mathlib.Tactic.NormNum

/-! Six-power bounds for replay on the actual boxes of a quartic split tree. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.SexticMaskedReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6 PairBatches

inductive Certificate
  | split (axis : Fin 7) (lower upper : Certificate)
  | leaf (disk : Bool) (bound : GroupedMomentReplay.Bound)
  | masked (disk : Bool) (mask : ℕ) (tp tq ta : ℚ)
  | axisTail
  | twoNorth
  | cube
  | determinant (disk : Bool) (frame weight : ℚ)

def check (b : Block) : Certificate → Bool
  | .split a l r => check (BinaryMomentReplay.child b a false) l &&
      check (BinaryMomentReplay.child b a true) r
  | .leaf disk h => GroupedMomentReplay.check .g6 b (.leaf disk h)
  | .masked disk mask tp tq ta => SexticGroupedBound.check
      (OmegaClip.clip (if disk then DiskClip.clip b else b)) mask tp tq ta
  | .axisTail => decide ((43 / 32 : ℚ) ≤ (b 0).xlo)
  | .twoNorth => SecondMomentTail.checkTwoNorth .g6 b
  | .cube => LocalNormalForm.checkAnalyticCube .g6 (OmegaClip.clip b)
  | .determinant disk f η => SexticDeterminantShape.check
      (OmegaClip.clip (if disk then DiskClip.clip b else b)) f η

theorem sound (b : Block) (c : Certificate) (h : check b c = true) : StrictOnBlock .g6 b := by
  induction c generalizing b with
  | split a l r ihl ihr =>
    simp only [check, Bool.and_eq_true] at h
    exact BinaryMomentReplay.strictOnBlock_of_split a (ihl _ h.1) (ihr _ h.2)
  | leaf disk bound => exact GroupedMomentReplay.sound b (.leaf disk bound) h
  | masked disk mask tp tq ta =>
    cases disk
    · exact OmegaClip.strictOnBlock (SexticGroupedBound.sound h)
    · exact DiskClip.strictOnBlock (OmegaClip.strictOnBlock (SexticGroupedBound.sound h))
  | axisTail =>
    intro x hx _
    have hq := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h : (43 / 32 : ℚ) ≤ (b 0).xlo)
    apply SecondMomentTail.energy_g6_gt_of_x (parametersOf x)
    exact (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hq :
      (43 / 32 : ℝ) ≤ ((b 0).xlo : ℝ)).trans (hx 0).1
  | twoNorth => exact SecondMomentTail.soundTwoNorth h
  | cube => exact OmegaClip.strictOnBlock (LocalNormalForm.checkAnalyticCube_sound h)
  | determinant disk f η =>
    cases disk
    · exact OmegaClip.strictOnBlock (SexticDeterminantShape.sound h)
    · exact DiskClip.strictOnBlock (OmegaClip.strictOnBlock (SexticDeterminantShape.sound h))

end FivePointEnergy.Tasks.G6.SexticMaskedReplay
