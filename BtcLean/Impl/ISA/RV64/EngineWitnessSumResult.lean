import BtcLean.Impl.ISA.RV64.EngineWitnessSumEffect

/-!
  # The selected key hash on return from the RV64 Sum service

  Checked caller instructions resume after each modeled primitive.
  Each service reads the arguments presented at its own call, and
  all three private stack regions can vary independently.

  Checked claims:
  * The reached Sum request returns a slice containing the exact
    twenty-byte RIPEMD-160 digest of SHA-256 of the selected key.
  * The return resumes at Ripemd160 +346 with the live caller data.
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

variable {v s out : State}

/-- The caller receives the complete twenty-byte digest in the supplied
buffer, together with its slice header and the original live data. -/
structure AfterSum (m : Memory) (sig : List UInt8) (signature key : Script.Token)
    (u s out : State) : Prop where
  /-- The reached request satisfies the access and argument contract. -/
  request : SumRequest s
  /-- The method preserves SP, the goroutine and protected memory. -/
  abi : Next.Resumes (fun x => writeSize ≤ (x - 0x7000).toNat) s out
  /-- The response returns to the linked wrapper. -/
  pc : out.pc = btcdRV64Ripemd160Base + 346
  /-- The stack still addresses the wrapper's frame. -/
  top : out.regs 2 = methodBase
  /-- The goroutine pointer is preserved. -/
  thread : out.regs 27 = 0x6000
  /-- The result is the full slice at the same address. -/
  result : out.regs 10 = s.regs 11 ∧ out.regs 11 = 20 ∧ out.regs 12 = 20
  /-- The incoming slice's three words are retained in the argument slots. -/
  spills : SliceAt out.mem (s.regs 2 + 16) (s.regs 11) (s.regs 12) (s.regs 13)
  /-- The backing data agrees with both Lean hash functions on this key. -/
  digest : ∀ j (hj : j < (Ripemd160.ripemd160 (Sha256.sha256 key.data)).length),
    out.mem (s.regs 11 + word j) = (Ripemd160.ripemd160 (Sha256.sha256 key.data))[j].toBitVec
  /-- The engine, allocation, mapped routines and enclosing links remain ready. -/
  held : RipemdLive m out.mem sig signature key u

/-- The service produces a conforming reply for the given scratch
memory and the exact receiver reached by the client. -/
theorem SumAt.finish (run : SumAt m sig signature key u v s) (scratch : Memory) :
    ∃ out, sumReply scratch s = some out ∧ AfterSum m sig signature key u s out := by
  have call := run.1
  have frame := call.frame scratch
  have yes := call.reply scratch
  have saved := (call.linkAfter scratch).trans run.2.1.saved
  have spills := call.spills scratch
  have data := call.digest scratch
  generalize sumEffect scratch s = heap at yes saved spills data frame
  exact ⟨_, yes, run.2.2, methodReturn_abi (s.regs 11) 20 (s.regs 13) frame,
    call.link, call.top, call.thread, ⟨rfl, rfl, call.size.2⟩, spills, data,
    run.2.1.after frame saved⟩

/-- The selected caller uses the three modeled services with their
reached arguments and independent private scratch contents. -/
def SumResultIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  ∃ u, ShaAt m i sig h signature key u ∧ ShaRequest u ∧
    ∀ first, ∃ back t w, shaReply first u = some back ∧
      WriteAt m sig signature key u back t w ∧
      ∀ second, ∃ v s, writeReply second w = some v ∧ AfterWrite m sig signature key u w v ∧
        SumAt m sig signature key u v s ∧
        ∀ third, ∃ out, sumReply third s = some out ∧ AfterSum m sig signature key u s out

/-- The same checkpoint in the original zero-filled caller. -/
def SumResult (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  SumResultIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- The selected two-push caller reaches the Sum response with the exact
twenty bytes of RIPEMD-160 of SHA-256 of the second payload. -/
theorem ripemdSumReplyIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    SumResultIn initial i sig h signature key := by
  obtain ⟨u, run, request, returns⟩ := ripemdSumEntryIn valid fit unlock size ok
  refine ⟨u, run, request, ?_⟩
  intro first
  obtain ⟨back, t, w, reply, prev, next⟩ := returns first
  refine ⟨back, t, w, reply, prev, ?_⟩
  intro second
  obtain ⟨v, s, yes, after, enter⟩ := next second
  exact ⟨v, s, yes, after, enter, enter.finish⟩

/-- The original caller specializes this path to its initial memory. -/
theorem ripemdSumReply (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    SumResult i count sig h signature key :=
  ripemdSumReplyIn valid fit unlock size (stock valid fit unlock size)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
