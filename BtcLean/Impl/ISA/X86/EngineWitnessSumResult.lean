import BtcLean.Impl.ISA.X86.EngineWitnessSumEffect

/-!
  # The x86-64 RIPEMD-160 Sum response for the selected key

  Checked claims:
  * For arbitrary private scratch contents at all three primitive
    returns, the digest in the caller's slice equals RIPEMD-160
    of SHA-256 of the second unlocking push.
  * The modeled Sum service restores the real continuation at +187,
    leaving both script items and the outer links intact.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

variable {u s : State}

/-- The caller has resumed with its actual key digest and the
surrounding stack and program data needed by the wrapper. -/
structure AfterSum (m : Memory) (sig : List UInt8) (signature key : Script.Token)
    (u s out : State) : Prop where
  /-- The method was called with mapped code and a writable destination. -/
  request : SumRequest s
  /-- The method restores the Go ABI registers at its return. -/
  abi : Next.Resumes (fun x => writeSize ≤ (x - 0x7000).toNat) s out
  /-- Execution resumes immediately after the checked CALL. -/
  pc : out.pc = btcdAMD64Ripemd160Base + 187
  /-- The method's real link survived its scratch and spill writes. -/
  link : readLE out.mem (s.regs 4) 8 = btcdAMD64Ripemd160Base + 187
  /-- The method returns the twenty-byte slice in the supplied buffer. -/
  result : out.regs 0 = s.regs 3 ∧ out.regs 3 = 20 ∧ out.regs 1 = 20
  /-- The original output slice occupies three consecutive caller slots. -/
  spills : SliceAt out.mem (s.regs 4 + 16) (s.regs 3) (s.regs 1) (s.regs 7)
  /-- All twenty result bytes come from the selected key. -/
  digest : ∀ j (hj : j < (Ripemd160.ripemd160 (Sha256.sha256 key.data)).length),
    out.mem (s.regs 3 + word j) = (Ripemd160.ripemd160 (Sha256.sha256 key.data))[j].toBitVec
  /-- Both payloads and the outer caller fields survive. -/
  held : RipemdLive m out.mem sig signature key u

/-- Sum on this particular reached state computes the selected digest
from the receiver and returns to the actual wrapper. -/
theorem SumAt.finish (run : SumAt m sig signature key u v s)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (scratch : Memory) :
    ∃ out, sumReply scratch s = some out ∧ AfterSum m sig signature key u s out := by
  have call := run.1
  have frame := call.frame scratch
  have yes := call.reply scratch
  have link := call.linkAfter scratch
  have spills := call.spills scratch
  have data := call.digest scratch
  generalize sumEffect scratch s = heap at yes link spills data frame
  exact ⟨_, yes, run.2.2, methodReturn_abi (s.regs 3) 20 (s.regs 7) frame,
    call.link, link, ⟨rfl, rfl, call.size.2⟩, spills, data, run.2.1.after src frame⟩

/-- All three service responses are computed on the states reached
by the linked client, with arbitrary scratch at each call. -/
def SumResult (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
  ∃ u, ShaAt m i sig h signature key u ∧ ShaRequest u ∧
    ∀ first, ∃ back t w, shaReply first u = some back ∧
      WriteAt m sig signature key u back t w ∧
      ∀ second, ∃ v s, writeReply second w = some v ∧ AfterWrite m sig signature key u w v ∧
        SumAt m sig signature key u v s ∧
        ∀ third, ∃ out, sumReply third s = some out ∧ AfterSum m sig signature key u s out

/-- The concrete caller receives the twenty digest bytes for
the selected key on resuming after Sum. -/
theorem ripemdSumReply (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    SumResult i count sig h signature key := by
  have ok := DigestLayout.ordered valid fit (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide))
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses (unlock.pairLength.trans (by decide))
  obtain ⟨u, run, request, returns⟩ := ripemdSumEntry valid fit unlock size
  refine ⟨u, run, request, ?_⟩
  intro first
  obtain ⟨back, t, w, reply, prev, next⟩ := returns first
  refine ⟨back, t, w, reply, prev, ?_⟩
  intro second
  obtain ⟨v, s, yes, after, enter⟩ := next second
  exact ⟨v, s, yes, after, enter, enter.finish src⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
