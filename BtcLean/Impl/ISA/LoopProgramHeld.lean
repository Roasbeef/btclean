import BtcLean.Impl.ISA.LoopSpare
import BtcLean.Impl.ISA.LoopSteady
import BtcLean.Impl.ISA.LoopWitnessHeld

/-!
  # The witness program that the engine of btcd holds, with any number of items

  NewEngine stores the witness program of an output in the engine. Step uses it after the
  output script. This module does not depend on the architecture.

  Checked claims:
  * These facts survive the run of the output script.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The engine holds a version-zero program for the input `i`, and the list of scripts
has space for one more. -/
structure ProgramHeld (j : Job) (w : Turn) (i : Nat) (prog : Word) (program : List UInt8)
    (wit : Word) (items : List Item) (room cap : Nat) (m : Memory) : Prop where
  /-- The witness and the bytes of the program. -/
  input : WitnessHeld j.p j.pl.vm i prog program wit items room w.I m
  /-- The fields of the engine. -/
  fields : Programs j.pl.vm prog program.length m
  /-- The list of scripts. -/
  free : Spare j w cap m

variable {j : Job} {w w' : Turn} {m heap : Memory} {cost : Nat} {ex : List (Word × Nat)}

/-- Ranges outside of the loop stay outside of it. -/
theorem Extra.went (E : Extra j w ex m) (went : Went j w w' cost m heap) : Extra j w' ex heap := by
  intro r mem
  obtain ⟨own, away⟩ := E r mem
  have live {x : Word} (hit : Hits r x) : j.H.live m x := by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact (own.safe.2 i lt).live
  have grown := own.after went.spent.grown
  refine ⟨⟨grown.read, grown.write, by rw [went.same.1]; exact grown.safe,
    by rw [went.same.1]; exact grown.off, fun x new => ?_⟩, fun q one => ?_⟩
  · rcases (went.inputs x).mp new with old | ⟨_, free⟩
    · exact own.apart x old
    · exact Nat.le_of_not_lt fun hit => free (live hit)
  · rcases one with one | one
    · exact away q (.inl one)
    rcases went.place with ⟨conds, room⟩ | fresh
    · rw [conds, room] at one
      exact away q (.inr one)
    simp only [cells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with (one | rfl | rfl | rfl) | one
    · exact away q (.inr (by simp [cells, one]))
    · exact away _ (.inr (by simp [cells]))
    · exact away _ (.inr (by simp [cells]))
    · intro x hit other
      have bytes := live hit
      obtain ⟨i, lt, rfl⟩ := other.offset
      exact fresh i lt bytes
    · exact away q (.inr (by simp [cells, one]))

/-- The facts survive the run of a script. -/
theorem ProgramHeld.went {i room cap need : Nat} {prog wit : Word} {program : List UInt8}
    {items : List Item} (A : ProgramHeld j w i prog program wit items room cap m)
    (h : Primed (j.under need) w m) (went : Went (j.under need) w w' cost m heap) :
    ProgramHeld j w' i prog program wit items room cap heap := by
  have same : ∀ x, w.I x → w'.I x ∧ heap x = m x := fun x mem =>
    ⟨(went.inputs x).mpr (.inl mem), (h.stretch (loop_stretch went.spent)).1 x mem⟩
  have last (off : Nat) (inner : 384 ≤ off ∧ off + 8 ≤ 384 + 48 ∧ 384 + 48 ≤ 440) :
      readLE heap (j.pl.vm + word off) 8 = readLE m (j.pl.vm + word off) 8 :=
    went.rest_read h (o := 384) (k := 48) off 8 (by simp [restWords, word]) inner
  have more : Extra j w' (spareRows j.pl cap) heap :=
    Extra.went (j := j.under need) A.free.extra went
  exact {
    input := A.input.steady same
    fields := ⟨(last 392 (by decide)).trans A.fields.1, (last 400 (by decide)).trans A.fields.2.1,
      (last 384 (by decide)).trans A.fields.2.2⟩
    free := {
      header := (went.rest_read h (o := 128) (k := 32) 144 8 (by simp [restWords, word])
        (by decide)).trans A.free.header
      table := A.free.table
      records := A.free.records.mono fun x s => ⟨s.1, (same x s.2).1⟩
      space := A.free.space
      extra := more } }

end BtcLean.Impl.ISA.Loop
