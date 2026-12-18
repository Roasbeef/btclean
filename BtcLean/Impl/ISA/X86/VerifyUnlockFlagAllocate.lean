import BtcLean.Impl.ISA.X86.VerifyUnlockFlagFirst

/-!
  # Allocating the saved signature from the original caller

  With P2SH enabled the first two allocations reserve the
  whole backup array and its first payload. The source length
  is the actual signature size after the unlocking script.

  Checked claims:
  * The same initial verifier reaches both checked calls and replies.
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

open Core.SplitScript (src)
open Core.SequencePool (headers)
open VerifyWitness (low resume)

variable {sig pk : List UInt8} {left right : Script.Token}

/-- Every two-push unlocking script under a P2SH-enabled flag word
reaches the header and first payload replies on disjoint allocations. -/
theorem flagMemory.allocate (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence sig [left, right]) (small : pk.length ≤ 10000)
    (enabled : flags.p2sh = true) :
    ∃ ptr address t s c,
      UnlockedSequence permissions live respond 0 move sp low 0x6000 0xc0ffee src
        (src + word sig.length) (flagRegisters flags) .unknown
        (flagMemory m empty sig pk) sig (headers 2) 2 [(ptr, left.data), (address, right.data)] t ∧
      FlagStack flags left.data right.data ptr address (flagMemory m empty sig pk) t ∧
      SavedPairRequest t s ∧
      Backup.Granted 1302 Backup.vector 48 s (resume s Backup.vector) ∧
      Backup.Pending false left.data.length (resume s Backup.vector) c ∧
      Backup.Granted 1342 (Backup.buffer false) left.data.length c
        (resume c (Backup.buffer false)) :=
    by
  obtain ⟨ptr, address, t, run, stack, branch⟩ := select m empty flags seq small
  rw [ite_eq_left enabled] at branch
  obtain ⟨s, request⟩ := branch
  have array := Backup.headers request
  obtain ⟨pos, bound⟩ := seq.bounds left (by simp)
  obtain ⟨c, call⟩ := Backup.firstCall stack small bound request array
  exact ⟨ptr, address, t, s, c, run, stack, request, array, call,
    Backup.payload call.call pos bound call.slots.2.1⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
