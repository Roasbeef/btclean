import BtcLean.Impl.ISA.X86.VerifyUnlockFlagCopy

/-!
  # Selecting the saved stack at the first checked return

  The very same signature and key occupy the measured input array on
  both paths. Only the enabled branch reaches the header allocator.

  Checked claims:
  * The P2SH bit selects the allocation or direct continuation.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

open BtcLean.Impl.ISA.SpendImages
open Core.SplitScript (src)
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (low)

variable {sig pk : List UInt8} {left right : Script.Token}

/-- The actual consensus flags select the 48-byte allocation request
or the direct continuation after the checked unlocking script. -/
theorem flagMemory.select (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence sig [left, right]) (small : pk.length ≤ 10000) :
    ∃ ptr address t,
      UnlockedSequence permissions live respond 0 move sp low 0x6000 0xc0ffee src
        (src + word sig.length) (flagRegisters flags) .unknown
        (flagMemory m empty sig pk) sig (headers 2) 2 [(ptr, left.data), (address, right.data)] t ∧
      FlagStack flags left.data right.data ptr address (flagMemory m empty sig pk) t ∧
      if flags.p2sh then ∃ u, SavedPairRequest t u
      else ∃ u, CheckedTrace permissions t u ∧ u.pc = coreAMD64VerifyScriptBase + 408 ∧
        u.fsBase = 0x6000 ∧ Live sp (registers 9) u.regs ∧
        Framed t.mem u.mem sp 1920 ∧ (readLE u.mem (sp + 1896#64) 4).truncate 32 = 0 := by
  obtain ⟨array, count, ptr, address, t, run⟩ := unlock m empty flags seq small
  obtain ⟨rfl, rfl, state⟩ := pair small seq run
  refine ⟨ptr, address, t, run, state, ?_⟩
  cases enabled : flags.p2sh
  · exact state.skip small enabled
  exact state.copy small enabled

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
