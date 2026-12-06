module

public import FivePointEnergy.Tasks.G6.DeterminantShape
public import FivePointEnergy.Tasks.G6.GroupedOppositeBound
public import FivePointEnergy.Tasks.G6.TightFrameReplay
import all FivePointEnergy.Tasks.G6.TightFrameReplay
public import FivePointEnergy.Tasks.G6.DiskClip
public import FivePointEnergy.Tasks.G6.PairBatches.BinaryMomentReplay
public import FivePointEnergy.Tasks.G6.RectangularExclusion

/-! Grouped and tight-frame certificates on closed retained boxes. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.GroupedMomentReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6 PairBatches

inductive Bound
  | exclude (code : ℕ)
  | empty
  | firstMoment (contact : ℚ)
  | secondMoment (contact : ℚ)
  | grouped (p q adjacent : ℚ)
  | determinant (frame weight : ℚ)

def Bound.check (p : PotentialId) (b : Block) : Bound → Bool
  | .exclude k => RectangularExclusion.check k b
  | .empty => TightFrameReplay.empty b
  | .firstMoment t => TightPairMoments.checkAt .first p b t
  | .secondMoment t => TightFrameReplay.checkAt p b t
  | .grouped north₁ north₂ adjacent => GroupedOppositeBound.check p b north₁ north₂ adjacent
  | .determinant f η => DeterminantShape.check p b f η

private theorem bound_sound {p : PotentialId} (b : Block) (c : Bound) (h : c.check p b = true) : StrictOnBlock p b := by
  cases c with
  | exclude => exact RectangularExclusion.sound h
  | empty => exact TightFrameReplay.empty_sound h
  | firstMoment => exact TightPairMoments.soundAt .first p h
  | secondMoment => exact TightFrameReplay.soundAt p h
  | grouped => exact GroupedOppositeBound.sound p h
  | determinant => exact DeterminantShape.sound p h

inductive Certificate
  | split (axis : Fin 7) (lower upper : Certificate)
  | leaf (disk : Bool) (bound : Bound)

def check (p : PotentialId) (b : Block) : Certificate → Bool
  | .split a l r => check p (BinaryMomentReplay.child b a false) l &&
      check p (BinaryMomentReplay.child b a true) r
  | .leaf disk c => c.check p (OmegaClip.clip (if disk then DiskClip.clip b else b))

theorem sound {p : PotentialId} (b : Block) (c : Certificate) (h : check p b c = true) : StrictOnBlock p b := by
  induction c generalizing b with
  | split a l r ihl ihr =>
    simp only [check, Bool.and_eq_true] at h
    exact BinaryMomentReplay.strictOnBlock_of_split a (ihl _ h.1) (ihr _ h.2)
  | leaf disk c =>
    cases disk
    · exact OmegaClip.strictOnBlock (bound_sound _ _ h)
    · exact DiskClip.strictOnBlock (OmegaClip.strictOnBlock (bound_sound _ _ h))

end FivePointEnergy.Tasks.G6.GroupedMomentReplay
