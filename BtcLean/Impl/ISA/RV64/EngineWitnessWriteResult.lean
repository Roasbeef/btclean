import BtcLean.Impl.ISA.RV64.EngineWitnessRipemdLive

/-!
  # The modeled RV64 Write return on the selected SHA-256 digest

  The service computes the buffered state from the incoming machine
  arguments at the real method call. This models Write, without a
  proof of the primitive implementation or an assumed hash result.

  Checked claims:
  * The actual wrapper resumes at +254 with 32 and a nil error.
  * The receiver still has the IV and now buffers the full message.
  * Scratch below the caller can vary independently at SHA and Write.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)


variable {t w : State}

variable {v : State}

/-- The observed Write response has the correct ABI and complete
buffered state while keeping the original callers intact. -/
structure AfterWrite (m : Memory) (sig : List UInt8) (signature key : Script.Token)
    (u w v : State) : Prop where
  /-- The reached method request satisfies its access and argument contract. -/
  request : WriteRequest w
  /-- The method preserves the stack pointer, goroutine and protected memory. -/
  abi : Next.Resumes (fun x => writeSize ≤ (x - 0x7000).toNat) w v
  /-- The method resumes at the actual link in the wrapper. -/
  pc : v.pc = btcdRV64Ripemd160Base + 254
  /-- The caller stack is restored. -/
  top : v.regs 2 = methodBase
  /-- The goroutine still supplies the guard. -/
  thread : v.regs 27 = 0x6000
  /-- The method reports 32 bytes written and a nil error. -/
  result : v.regs 10 = 32 ∧ v.regs 11 = 0 ∧ v.regs 12 = 0
  /-- The three slots retain the receiver, input pointer and count. -/
  spills : SliceAt v.mem (w.regs 2 + 8) (w.regs 10) (w.regs 11) (w.regs 12)
  /-- The receiver contains the complete SHA-256 digest. -/
  buffered : Ripemd.Buffered v.mem (methodBase + 64) (Sha256.sha256 key.data)
  /-- The original items and links remain available. -/
  held : RipemdLive m v.mem sig signature key u

/-- A reached Write request admits the modeled response for any
scratch contents and resumes with the received digest buffered. -/
theorem WriteAt.finish (run : WriteAt m sig signature key u back t w)
    (scratch : Memory) :
    ∃ v, writeReply scratch w = some v ∧ AfterWrite m sig signature key u w v := by
  have call := run.2.1
  have frame := call.frame scratch
  have yes := call.reply scratch
  have link := call.linkAfter scratch
  have spills := call.spills scratch
  have data := call.buffered scratch
  generalize writeEffect scratch w = heap at yes link spills data frame
  exact ⟨_, yes, run.request, methodReturn_abi (w.regs 12) 0 0 frame, call.link,
    call.top, call.thread, ⟨call.size.1, rfl, rfl⟩, spills, data, run.savedState.after frame link⟩

/-- The same selected caller reaches the Write reply for every choice
of private stack contents at both modeled primitives. -/
def WriteResultIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  ∃ u, ShaAt m i sig h signature key u ∧ ShaRequest u ∧
    ∀ first, ∃ back t w, shaReply first u = some back ∧
      WriteAt m sig signature key u back t w ∧
      ∀ second, ∃ v, writeReply second w = some v ∧ AfterWrite m sig signature key u w v

/-- The same checkpoint in the original zero-filled caller. -/
def WriteResult (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  WriteResultIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- The linked wrapper receives a modeled Write return that buffers all
32 SHA-256 bytes of the actual second unlocking item. -/
theorem ripemdWriteReplyIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    WriteResultIn initial i sig h signature key := by
  obtain ⟨u, run, request, returns⟩ := ripemdWriteEntryIn valid fit unlock size ok
  refine ⟨u, run, request, ?_⟩
  intro first
  obtain ⟨back, t, w, reply, prev⟩ := returns first
  exact ⟨back, t, w, reply, prev, prev.finish⟩

/-- The original caller specializes this path to its initial memory. -/
theorem ripemdWriteReply (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    WriteResult i count sig h signature key :=
  ripemdWriteReplyIn valid fit unlock size (stock valid fit unlock size)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
