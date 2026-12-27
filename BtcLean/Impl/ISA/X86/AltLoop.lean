import BtcLean.Impl.ISA.LoopTwoStacks
import BtcLean.Impl.ISA.X86.FromAltRun
import BtcLean.Impl.ISA.X86.LoopOpcode
import BtcLean.Impl.ISA.X86.StackEntry
import BtcLean.Impl.ISA.X86.ToAltRun

/-!
  # The altstack opcodes in btcd's script loop on x86-64

  Checked claims:
  * btcd's function for OP_TOALTSTACK does what the rule of the opcode says, also
    when the main stack is empty.
  * btcd's function for OP_FROMALTSTACK does what the rule of the opcode says,
    also when the altstack is empty.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages

variable {j : Job} {lib : Library} {d : Nat}

/-- btcd's OP_TOALTSTACK. -/
theorem toAlt_runs (deep : 248 + d ≤ j.need ∧ 312 ≤ j.need) (fee : j.H.charge 24 ≤ j.fee)
    (code : ∀ (v : Visit) m, j.extra v.I m →
      Linked j.p v.I m (btcdAMD64OpToAltStackBase, btcdAMD64OpToAltStack))
    (needs : ∀ (v : Visit) m, j.extra v.I m → StackNeeds j.p lib j.H d v.I m) :
    Handles j lib btcdAMD64OpToAltStackBase opcodeArgs 107 := by
  intro v s op e
  have g := e.given
  obtain ⟨items, o⟩ := e.opened (n := 40) (code v _ g.extra) (by decide)
  obtain ⟨alts, bytes, alt⟩ := g.holds.altStack
  have small := g.small
  rw [Roomy, o.bytes, bytes, List.length_map, List.length_map, List.map_eq_nil_iff] at small
  have owned := g.altOwned (top := 48) (d := j.need) g.area.1 g.area.2.ge
  rw [← e.run.stack] at owned
  refine (ToAlt.to_alt_run o.enter (code v _ g.extra) (needs v _ g.extra) deep e.args.2.2.2.2
    (by simpa using g.holds.engine.read.field 0 1 (by decide)) o.owned o.holds owned
    (g.altHolds alt) g.besideAlt g.besideMain
    (fun some => ?_) (fee.trans o.room)).mono fun t ⟨back, out⟩ => ⟨back, ?_⟩
  · exact small.2.resolve_left some
  rw [e.run.stack] at out
  exact op ▸ g.toAlt op o.stack alt o.bytes bytes le_rfl fee out

/-- btcd's OP_FROMALTSTACK. -/
theorem fromAlt_runs (deep : 248 + d ≤ j.need ∧ 312 ≤ j.need) (fee : j.H.charge 24 ≤ j.fee)
    (code : ∀ (v : Visit) m, j.extra v.I m →
      Linked j.p v.I m (btcdAMD64OpFromAltStackBase, btcdAMD64OpFromAltStack))
    (needs : ∀ (v : Visit) m, j.extra v.I m → StackNeeds j.p lib j.H d v.I m) :
    Handles j lib btcdAMD64OpFromAltStackBase opcodeArgs 108 := by
  intro v s op e
  have g := e.given
  obtain ⟨items, o⟩ := e.opened (n := 40) (code v _ g.extra) (by decide)
  obtain ⟨alts, bytes, alt⟩ := g.holds.altStack
  have small := g.small
  rw [Roomy, o.bytes, bytes, List.length_map, List.length_map, List.map_eq_nil_iff] at small
  have owned := g.altOwned (top := 48) (d := j.need) g.area.1 g.area.2.ge
  rw [← e.run.stack] at owned
  refine (FromAlt.from_alt_run o.enter (code v _ g.extra) (needs v _ g.extra) deep e.args.2.2.2.2
    (by simpa using g.holds.engine.read.field 0 1 (by decide)) owned (g.altHolds alt)
    o.owned o.holds g.besideMain g.besideAlt
    (fun some => ?_) (fee.trans o.room)).mono fun t ⟨back, out⟩ => ⟨back, ?_⟩
  · have := List.length_pos_iff.mpr some
    exact lt_of_lt_of_le (by omega) small.1
  rw [e.run.stack] at out
  exact op ▸ g.fromAlt op o.stack alt o.bytes bytes le_rfl fee out

end BtcLean.Impl.ISA.X86.Loop
