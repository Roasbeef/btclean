import BtcLean.Impl.ISA.LoopProgramArea

/-!
  # A Taproot output key in the state of btcd's loop

  While the locking script runs, the engine already holds the output key as a witness
  program of version one, and the transaction holds the witness. This module does not depend
  on the architecture.

  Checked claims:
  * These facts survive the run of a script and stores to the stack.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The engine holds the output key `key` for the input `i`, and the list of scripts has
space for one more. -/
structure TapAt (j : Job) (w : Turn) (i : Nat) (prog : Word) (key : List UInt8)
    (wit : Word) (items : List Item) (room cap : Nat) (m : Memory) : Prop where
  /-- The witness and the bytes of the key. -/
  input : WitnessHeld j.p j.pl.vm i prog key wit items room w.I m
  /-- The fields of the engine. -/
  fields : readLE m (j.pl.vm + 392) 8 = prog ∧ readLE m (j.pl.vm + 384) 8 = 1
  /-- The list of scripts. -/
  free : Spare j w cap m

variable {j : Job} {w w' : Turn} {m heap : Memory} {cost i room cap need : Nat}
  {prog wit : Word} {key : List UInt8} {items : List Item}

/-- The free row survives the run of a script. -/
theorem Spare.went (S : Spare j w cap m) (h : Primed (j.under need) w m)
    (went : Went (j.under need) w w' cost m heap) : Spare j w' cap heap where
  header := (went.rest_read h (o := 128) (k := 32) 144 8 (by simp [restWords, word])
    (by decide)).trans S.header
  table := S.table
  records := S.records.mono fun x s => ⟨s.1, (went.inputs x).mpr (.inl s.2)⟩
  space := S.space
  extra := Extra.went (j := j.under need) S.extra went

/-- A full list survives stores to the stack area. -/
theorem Spare.off (S : Spare j w 2 m) (two : j.pl.count = 2) (h : Primed (j.under need) w m)
    (away : ∀ x, w.a.Off x → heap x = m x) : Spare j w 2 heap := by
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have first := read_part (area_still h.holds away (j.pl.vm + 128, 40) (.head _))
    (e.read.field 128 40 (by decide)).1 (off := 16) (k := 8) (by decide)
  rw [BitVec.add_assoc] at first
  exact {
    header := first.trans S.header
    table := S.table
    records := S.records
    space := S.space
    extra := by rw [spareRows_full two]; exact .none }

/-- The facts survive the run of a script. -/
theorem TapAt.went (A : TapAt j w i prog key wit items room cap m)
    (h : Primed (j.under need) w m) (went : Went (j.under need) w w' cost m heap) :
    TapAt j w' i prog key wit items room cap heap := by
  have same : ∀ x, w.I x → w'.I x ∧ heap x = m x := fun x mem =>
    ⟨(went.inputs x).mpr (.inl mem), (h.stretch (loop_stretch went.spent)).1 x mem⟩
  have last (off : Nat) (inner : 384 ≤ off ∧ off + 8 ≤ 384 + 48 ∧ 384 + 48 ≤ 440) :
      readLE heap (j.pl.vm + word off) 8 = readLE m (j.pl.vm + word off) 8 :=
    went.rest_read h (o := 384) (k := 48) off 8 (by simp [restWords, word]) inner
  exact {
    input := A.input.steady same
    fields := ⟨(last 392 (by decide)).trans A.fields.1, (last 384 (by decide)).trans A.fields.2⟩
    free := A.free.went h went }

/-- Stores to the stack area keep them too. -/
theorem TapAt.off (A : TapAt j w i prog key wit items room 2 m) (two : j.pl.count = 2)
    (h : Primed (j.under need) w m) (away : ∀ x, w.a.Off x → heap x = m x) :
    TapAt j w i prog key wit items room 2 heap := by
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have still (q : Word × Nat) (mem : q ∈ stillWords j.pl.vm) := area_still h.holds away q mem
  have last (off : Nat) (inner : off + 8 ≤ 32) :
      readLE heap (j.pl.vm + (384 + word off)) 8 = readLE m (j.pl.vm + (384 + word off)) 8 := by
    rw [← BitVec.add_assoc]
    exact read_part (still (j.pl.vm + 384, 32) (.tail _ (.tail _ (.head _))))
      (e.read.field 384 32 (by decide)).1 inner
  exact {
    input := A.input.steady fun x mem => ⟨mem, away x (h.frame.off x mem)⟩
    fields := ⟨(last 8 (by decide)).trans A.fields.1, (last 0 (by decide)).trans A.fields.2⟩
    free := A.free.off two h away }

end BtcLean.Impl.ISA.Loop
