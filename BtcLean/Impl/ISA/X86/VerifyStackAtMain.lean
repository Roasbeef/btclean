import BtcLean.Impl.ISA.X86.VerifyStackHome
import BtcLean.Impl.ISA.X86.VerifyStackSavedRelease
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodPublishSaved

/-!
  # Releasing the copy of the first stack on x86-64

  Before its main stack the verifier releases the copy that it made for
  P2SH. Without P2SH there is no copy.

  Checked claims:
  * Every payload of the copy and its array are released once.
  * Both branches meet at the main stack's destructor with the verdict and
    the status in place.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (savedFrom)
open KeyHash (flagRegisters)
open KeyHash.Backup (ReleaseFrame statusSlot)
open StackItems (Items)
open StackCopy (DataAllocation)

variable {flags : Script.Flags} {items last : Items} {empty yes : Bool} {out start main : State}
  {array bound ptr code : Word} {capacity : Nat}

/-- With P2SH enabled every saved payload and the saved array are released. -/
def CopyDropped (flags : Script.Flags) (items : Items) (out main : State) : Prop :=
  if flags.p2sh then ∃ start, CheckedTrace permissions out start ∧
    start.pc = coreAMD64VerifyScriptBase + 645 ∧ SavedDeleted items start main
  else CheckedTrace permissions out main

/-- The verifier is at its main stack's destructor. -/
structure AtMain (flags : Script.Flags) (items : Items) (array bound code : Word) (yes : Bool)
    (out main : State) : Prop where
  /-- The copy has been released if there was one. -/
  dropped : CopyDropped flags items out main
  /-- Control is at the destructor. -/
  pc : main.pc = coreAMD64VerifyScriptBase + 750
  /-- The frame, the bounds and the verdict are in place. -/
  frame : ReleaseFrame flags array bound yes main
  /-- Only the frame and the status word were written. -/
  route : Routed out.mem main.mem sp (registers 9) code

/-- Without P2SH the status branch goes straight to the main destructor. -/
theorem Home.direct (h : Home flags items empty out) (bit : flags.p2sh = false)
    (path : CheckedTrace permissions out main) (pc : main.pc = coreAMD64VerifyScriptBase + 750)
    (tls : main.fsBase = 0x6000) (leave : Leaving sp array bound yes main.regs)
    (route : Routed out.mem main.mem sp (registers 9) code) :
    AtMain flags items array bound code yes out main :=
  ⟨by rw [CopyDropped, ite_eq_right (by simp [bit])]; exact path, pc,
    ⟨h.env.routed path route statusSlot, tls, leave⟩, route⟩

/-- With P2SH the status branch releases the whole copy first. -/
theorem Home.saved (h : Home flags items empty out) (bit : flags.p2sh = true)
    (nonempty : items ≠ []) (limit : items.length ≤ 1000)
    (path : CheckedTrace permissions out start)
    (pc : start.pc = coreAMD64VerifyScriptBase + 645) (tls : start.fsBase = 0x6000)
    (leave : Leaving sp array bound yes start.regs) (base : start.regs 14 = backup)
    (stop : readLE start.mem (sp + 1928#64) 8 = cell items.length)
    (width : readLE start.mem (sp + 1952#64) 8 = cell items.length - backup)
    (route : Routed out.mem start.mem sp (registers 9) code) :
    ∃ main, AtMain flags items array bound code yes out main := by
  have copy := h.copy
  rw [ite_eq_left bit] at copy
  have entries := copy.contents (out := start.mem) fun a k away => route.preserved _ _
    ⟨away _ _ (held (by decide)), fun _ => away _ _ (held (by decide))⟩
  have frame : ReleaseFrame flags array bound yes start :=
    ⟨h.env.routed path route statusSlot, tls, leave⟩
  obtain ⟨main, drops, site, ready, keep⟩ := releaseSaved entries
    (fun _ member => (copy.owned.fresh member).1.1) nonempty limit frame pc base stop
    (width.trans (by rw [cell, BitVec.add_comm, BitVec.add_sub_cancel]))
  obtain ⟨before, fixed, cap, writes⟩ := route
  refine ⟨main, ?_, site, ready, before, fixed, cap,
    fun a k gap => (keep _ _ gap).trans (writes _ _ gap)⟩
  rw [CopyDropped, ite_eq_left bit]
  exact ⟨start, path, pc, drops⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
