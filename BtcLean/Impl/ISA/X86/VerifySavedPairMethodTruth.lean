import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerifiedEval
import BtcLean.Impl.ISA.X86.VerifyUnlockTrueTest
import BtcLean.Impl.ISA.X86.VerifyZero

/-!
  # Both CHECKSIG items at the top of the stack

  The false item has null begin and end pointers. Only the true
  branch needs to read the allocated payload.

  Checked claims:
  * The real truth scan selects the checker result after the return.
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

variable {req : State}

/-- The final scan reaches +592 for the empty item and +950
for the item containing one. -/
theorem VerifiedEval.test
    (h : VerifiedEval flags hash signature key ptr address array origin target u z done t ok)
    (size : hash.length = 20) :
    CheckedArrives permissions t
      (TopChoice coreAMD64VerifyScriptBase sp 0x6000 (registers 9) array
        (array + 24) t.mem ok) := by
  obtain ⟨code, ex, _⟩ := truthPrefix (h.source.verdict size) (held (by decide +kernel))
  obtain ⟨_, _, top, bp, status, _⟩ := h.caller.caller.1
  obtain ⟨rsp, _, rbp, _, _, _, errReg⟩ := h.restored
  rw [top, BitVec.add_assoc] at rsp
  have eq : (⟨coreAMD64VerifyScriptBase + 523, t.regs, t.flags, t.mem, 0x6000⟩ : State) = t :=
    by rw [← h.pc, ← h.tls]
  have item := h.item
  rw [← eq]
  cases ok
  · change Core.Output.Header t.mem array 0 0 0 at item
    have last := h.head.2.1
    rw [BitVec.add_assoc] at last
    have pos : array + 24 + -24 = array := by
      rw [BitVec.add_assoc, show (24 : Word) + -24 = 0#64 by decide, BitVec.add_zero]
    have next : array + 24 + -16 = array + 8 := by rw [BitVec.add_assoc]; rfl
    have view : Core.ScriptRange t.mem 0 0 [] := ⟨by decide, by decide, by simp⟩
    have read : UserSpan permissions.readable 0 0 := ⟨by decide, fun i hi => by omega⟩
    have element : UserSpan permissions.readable array 96 := h.slots.1.2.1
    refine topItem code (readable (by decide)) (writable (by decide) (by decide))
      rsp (rbp.trans bp) (errReg.trans status) h.yes h.head.1 last ?_ ?_ ?_
      (by rw [pos]; exact item.1) (by rw [next]; exact item.2.1) view read ex
    · intro same
      have eq := congrArg (· - array) same
      rw [BitVec.sub_self, BitVec.add_comm array, BitVec.add_sub_cancel] at eq
      exact absurd eq (by decide)
    · rw [pos]
      simpa using element.field 0 8 (by decide)
    · rw [next]
      exact element.field 8 8 (by decide)
  exact MainStack.test (items := []) (ptr := poolPayload 2) (bytes := [1]) item code
    (readable (by decide)) (writable (by decide) (by decide)) rsp (rbp.trans bp)
    (errReg.trans status) h.yes (by decide) ex

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
