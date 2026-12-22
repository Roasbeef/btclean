import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerifiedRoute
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodFalseSaved

/-!
  # The empty CHECKSIG vector selects EVAL_FALSE

  This branch precedes both template checks. Saved P2SH data may
  still require all three deletion calls.

  Checked claims:
  * The verifier reaches the main destructor with status two.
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

/-- The unallocated backup has three zero header fields. -/
theorem VerifiedEval.noCopy
    (h : VerifiedEval flags hash signature key ptr address array origin target u z done t ok)
    (bit : flags.p2sh = false) :
    Verify.Backup t.mem sp := by
  have saved := h.caller.saved.2.1
  rw [bit] at saved
  obtain ⟨first, last, cap⟩ := saved
  rw [BitVec.add_assoc] at last cap
  exact ⟨first, last, cap⟩

/-- The empty vector causes EVAL_FALSE before witness handling.
The verifier releases the saved copy exactly when it exists. -/
theorem VerifiedEval.falseRoute
    (h : VerifiedEval flags hash signature key ptr address array origin target u z done t false)
    (size : hash.length = 20) :
    ∃ main, VerifiedRoute flags signature key array t main 2 false := by
  have env := (h.caller.cleanup h.source size).1
  obtain ⟨_, ⟨pc, rs, f, mem, seg⟩, path, dest, same, tls, args, stop, start, _⟩ :=
    h.test size
  dsimp only at dest same tls args stop start
  subst pc mem seg
  cases bit : flags.p2sh
  · obtain ⟨_, main, run, site, thread, leave, route⟩ :=
      routeFalse (f := f) (fs := 0x6000) env.code.1 env.access env.write statusSlot
        (h.noCopy bit) args start stop env.code.2.1
    exact ⟨main, h.routePlain size bit (path.trans run) site thread leave route⟩
  have saved := h.caller.saved.2.1
  rw [bit] at saved
  obtain ⟨_, _, run, site, thread, leave, base, end2, width, route⟩ :=
    routeFalseSavedPair (dst := vector) (f := f) (fs := 0x6000)
      env.code.1 env.access env.write statusSlot saved args start stop env.code.2.1
  exact h.routeSaved size bit (path.trans run) site thread leave base end2 width route

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
