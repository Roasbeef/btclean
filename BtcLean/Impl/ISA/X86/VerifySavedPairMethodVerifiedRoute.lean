import BtcLean.Impl.ISA.X86.VerifySavedPairMethodTruth
import BtcLean.Impl.ISA.X86.VerifySavedPairReleasePair

/-!
  # The saved stack after either top choice

  A saved copy has exactly two elements. Its three deletion calls
  are shared by the true, unexpected witness and false branches.

  Checked claims:
  * The status and the main bounds survive both backup choices.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload)
open Eval.Checker
open Core.Legacy (image)

set_option maxRecDepth 65536

open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader signatureBuffer)
open VerifyWitness (sp low)
open Eval.InlineInsert

variable {hash signature key : List UInt8} {ptr address array : Word} {flags : Script.Flags}
  {origin target u z back done next : State} {ok : Bool}
  [supplied : Core.CallerMemory (BitVec 64)]

open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)

variable {t first earlier loop alloc : State} {items : Items} {heap : Memory}

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open Core.SequencePool renaming payload → poolPayload

variable {req start main : State} {code : Word} {yes empty : Bool}

/-- The real backup branch reaches the main destructor with one
occupied slot, the chosen status and the original caller frame. -/
def VerifiedRoute (flags : Script.Flags) (signature key : List UInt8)
    (array : Word) (t main : State) (code : Word) (yes : Bool) : Prop :=
  ToMain flags.p2sh signature key t main ∧ main.pc = coreAMD64VerifyScriptBase + 750 ∧
    ReleaseFrame flags array (array + 24) yes main ∧
    Routed t.mem main.mem sp (flagRegisters flags 9) code

omit supplied in
/-- The status pointer lies outside the verifier's frame. -/
theorem statusSlot : Status permissions sp (registers 9) :=
  fun _ => ⟨writable (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩

/-- With P2SH disabled the checked jump goes straight to the main
destructor and preserves the selected status and both stack cursors. -/
theorem VerifiedEval.routePlain
    (h : VerifiedEval flags hash signature key ptr address array origin target u z done t ok)
    (size : hash.length = 20) (bit : flags.p2sh = false)
    (path : CheckedTrace permissions t main) (site : main.pc = coreAMD64VerifyScriptBase + 750)
    (tls : main.fsBase = 0x6000) (leave : Leaving sp array (array + 24) yes main.regs)
    (route : Routed t.mem main.mem sp (registers 9) code) :
    VerifiedRoute flags signature key array t main code yes := by
  have env := (h.caller.cleanup h.source size).1
  refine ⟨?_, site, ⟨env.routed path route statusSlot, tls, leave⟩, route⟩
  rw [ToMain, bit]
  exact path

/-- With P2SH enabled the saved pair and its array are released
before the main destructor, with the selected status intact. -/
theorem VerifiedEval.routeSaved
    (h : VerifiedEval flags hash signature key ptr address array origin target u z done t ok)
    (size : hash.length = 20) (bit : flags.p2sh = true)
    (path : CheckedTrace permissions t start)
    (pc : start.pc = coreAMD64VerifyScriptBase + 645)
    (tls : start.fsBase = 0x6000) (leave : Leaving sp array (array + 24) yes start.regs)
    (base : start.regs 14 = vector) (stop : readLE start.mem (sp + 1928#64) 8 = vector + 48)
    (width : readLE start.mem (sp + 1952#64) 8 = 48)
    (route : Routed t.mem start.mem sp (registers 9) code) :
    ∃ main, VerifiedRoute flags signature key array t main code yes := by
  have env := (h.caller.cleanup h.source size).1
  have frame : ReleaseFrame flags array (array + 24) yes start :=
    ⟨env.routed path route statusSlot, tls, leave⟩
  have heldPair : Stored start.mem signature key :=
    (h.caller.saved.2.2 bit).exterior fun _ _ away => route.preserved _ _
      ⟨away _ _ (held (by decide)), fun _ => away _ _ (held (a := registers 9) (by decide))⟩
  obtain ⟨main, drops, site, ready, keep⟩ := frame.releasePair pc base stop width heldPair
  obtain ⟨before, fixed, cap, writes⟩ := route
  refine ⟨main, ?_, site, ready, before, fixed, cap,
    fun a k gap => (keep _ _ gap).trans (writes _ _ gap)⟩
  rw [ToMain, bit]
  exact ⟨start, path, pc, drops⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
