module

public import FivePointEnergy.Tasks.G6.GroupedOppositeBound
import all FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace FivePointEnergy.Tasks.G6.SexticGroupedBound

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6 GroupedOppositeBound
open Batches.g4_root0_0022020.PairInterval (residualQ slopeQ valueQ tbpQ sumPairs)

def pairResidual (b : Block) (mask : ℕ) (t : ℚ) (i j : Fin 5) : ℚ :=
  if mask.testBit (5 * i.val + j.val) then
    residualQ .g6 t (slopeQ .g6 t) (TightPairBounds.pairBounds b i j)
  else -5 * t ^ 6

def uniformResidues (b : Block) (mask : ℕ) (tp tq ta : ℚ) : ℚ :=
  sumPairs (fun i j => pairResidual b mask (tangent tp tq ta i j) i j)

def check (b : Block) (mask : ℕ) (tp tq ta : ℚ) : Bool :=
  let p := opposite b 0 2 2
  let q := opposite b 1 3 2
  let f := model (uniformResidues b mask tp tq ta) (slopeQ .g6 tp)
    (slopeQ .g6 tq) (slopeQ .g6 ta) (horizontal b).1
  decide (0 ≤ tp ∧ 0 ≤ tq ∧ 0 ≤ ta ∧ tbpQ .g6 < f p.1 q.1 ∧ tbpQ .g6 < f p.1 q.2 ∧
    tbpQ .g6 < f p.2 q.1 ∧ tbpQ .g6 < f p.2 q.2)

private theorem pairResidual_le {b : Block} {x : Configuration} (hx : Contains b x)
    (mask : ℕ) {t : ℚ} (ht : 0 ≤ t) (i j : Fin 5) :
    pairResidual b mask t i j ≤
      residualQ .g6 t (slopeQ .g6 t) (TightPairBounds.pairBounds b i j) := by
  unfold pairResidual
  split_ifs
  · rfl
  · let d := TightPairBounds.pairBounds b i j
    let u : ℚ := max d.1 (min d.2 t)
    have hupper : 0 ≤ d.2 := by
      apply (Rat.cast_nonneg (K := ℝ)).mp
      exact (sub_nonneg.mpr (chordSq_le_four _ _)).trans (TightPairBounds.pairBounds_mem hx i j).2
    have hu : 0 ≤ u := le_trans (le_min hupper ht) (le_max_right _ _)
    have hp := PairTangent.power_tangent 5
      ((Rat.cast_nonneg (K := ℝ)).mpr ht) ((Rat.cast_nonneg (K := ℝ)).mpr hu)
    norm_num at hp
    change (-5 : ℚ) * t ^ 6 ≤ u ^ 6 - (6 * t ^ 5) * u
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    linarith only [hp]

theorem sound {b : Block} {mask : ℕ} {tp tq ta : ℚ}
    (h : check b mask tp tq ta = true) : StrictOnBlock .g6 b := by
  obtain ⟨hp, hq, ha, h₀, h₁, h₂, h₃⟩ := of_decide_eq_true h
  intro x hx hd
  have ht (i j : Fin 5) : 0 ≤ tangent tp tq ta i j := by
    unfold tangent
    split_ifs <;> first | assumption | exact le_rfl
  have hpair (i j : Fin 5) := pairResidual_le hx mask (ht i j) i j
  have hc : uniformResidues b mask tp tq ta ≤ residues .g6 b tp tq ta := by
    have hz : slopeQ .g6 0 = 0 := by norm_num [slopeQ]
    simp only [uniformResidues, residues, hz, zero_mul, add_zero, sumPairs]
    gcongr <;> apply hpair
  have hsa : 0 ≤ slopeQ .g6 ta := by
    unfold slopeQ
    positivity
  have hm (s t : ℚ) (hs : tbpQ .g6 < model (uniformResidues b mask tp tq ta)
      (slopeQ .g6 tp) (slopeQ .g6 tq) (slopeQ .g6 ta) (horizontal b).1 s t) :
      tbpQ .g6 < model (residues .g6 b tp tq ta)
      (slopeQ .g6 tp) (slopeQ .g6 tq) (slopeQ .g6 ta) (horizontal b).1 s t := by
    apply hs.trans_le
    unfold model
    gcongr
  exact GroupedOppositeBound.sound .g6 (b := b) (tp := tp) (tq := tq) (ta := ta) (by
    unfold GroupedOppositeBound.check
    simp only [ite_eq_left hsa]
    exact decide_eq_true ⟨hp, hq, ha, hm _ _ h₀, hm _ _ h₁, hm _ _ h₂, hm _ _ h₃⟩) x hx hd

end FivePointEnergy.Tasks.G6.SexticGroupedBound
