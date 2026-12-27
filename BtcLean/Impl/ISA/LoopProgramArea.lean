import BtcLean.Impl.ISA.LoopLate
import BtcLean.Impl.ISA.LoopProgram

/-!
  # The facts on a witness program after stores to the stack

  Checked claims:
  * Execute stores only to its frame before the loop starts. The facts on the program stay.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {j : Job} {w : Turn} {m heap : Memory} {prog wit : Word} {program : List UInt8}
  {items : List Item} {i room : Nat}

/-- A full list of scripts has no free row. -/
theorem spareRows_full {pl : Place} (two : pl.count = 2) : spareRows pl 2 = [] :=
  ite_eq_right (by omega)

/-- Stores to the stack area keep the facts on the witness program. -/
theorem ProgramHeld.off {need : Nat}
    (A : ProgramHeld j w i prog program wit items room 2 m) (two : j.pl.count = 2)
    (h : Primed (j.under need) w m) (away : ∀ x, w.a.Off x → heap x = m x) :
    ProgramHeld j w i prog program wit items room 2 heap := by
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have still (q : Word × Nat) (mem : q ∈ stillWords j.pl.vm) := area_still h.holds away q mem
  have last (off : Nat) (inner : off + 8 ≤ 32) :
      readLE heap (j.pl.vm + (384 + word off)) 8 = readLE m (j.pl.vm + (384 + word off)) 8 := by
    rw [← BitVec.add_assoc]
    exact read_part (still (j.pl.vm + 384, 32) (.tail _ (.tail _ (.head _))))
      (e.read.field 384 32 (by decide)).1 inner
  have first := read_part (still (j.pl.vm + 128, 40) (.head _))
    (e.read.field 128 40 (by decide)).1 (off := 16) (k := 8) (by decide)
  rw [BitVec.add_assoc] at first
  exact {
    input := A.input.steady fun x mem => ⟨mem, away x (h.frame.off x mem)⟩
    fields := ⟨(last 8 (by decide)).trans A.fields.1, (last 16 (by decide)).trans A.fields.2.1,
      (last 0 (by decide)).trans A.fields.2.2⟩
    free := {
      header := first.trans A.free.header
      table := A.free.table
      records := A.free.records
      space := A.free.space
      extra := by rw [spareRows_full two]; exact .none } }

/-- They also keep the bound for the number of items. -/
theorem ProgramAt.off {need : Nat}
    (A : ProgramAt j w i prog program wit items room 2 m) (two : j.pl.count = 2)
    (h : Primed (j.under need) w m) (away : ∀ x, w.a.Off x → heap x = m x) :
    ProgramAt j w i prog program wit items room 2 heap :=
  (A.held.off two h away).at_most A.input.few

end BtcLean.Impl.ISA.Loop
