import BtcLean.Impl.ISA.X86.EngineWitnessRipemdLive

/-!
  # The x86-64 wrapper resumes after RIPEMD-160 Write

  Checked claims:
  * The modeled method returns 32 and a nil error at +156.
  * The wrapper's receiver buffers the exact selected key digest.
    The two original items and the links survive arbitrary scratch.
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

variable {u back t w : State}

/-- The caller has resumed and can query the actual buffered digest. -/
structure AfterWrite (m : Memory) (sig : List UInt8) (signature key : Script.Token)
    (u w v : State) : Prop where
  /-- The method was reached with valid permissions on the initialized state. -/
  request : WriteRequest w
  /-- The method returns to its caller with the Go ABI registers restored. -/
  abi : Next.Resumes (fun x => writeSize ≤ (x - 0x7000).toNat) w v
  /-- The reply resumes at the instruction following the checked CALL. -/
  pc : v.pc = btcdAMD64Ripemd160Base + 156
  /-- The link is preserved between scratch and argument spills. -/
  link : readLE v.mem (w.regs 4) 8 = btcdAMD64Ripemd160Base + 156
  /-- The method reports 32 bytes written and a nil error. -/
  result : v.regs 0 = 32 ∧ v.regs 3 = 0 ∧ v.regs 1 = 0
  /-- The receiver, input pointer and input length occupy their three slots. -/
  spills : SliceAt v.mem (w.regs 4 + 8) (w.regs 0) (w.regs 3) (w.regs 1)
  /-- The two counts and pending bytes have been installed. -/
  buffered : Ripemd.Buffered v.mem (methodBase + 64) (Sha256.sha256 key.data)
  /-- The surrounding frames and scriptSig items are unchanged. -/
  held : RipemdLive m v.mem sig signature key u

/-- The modeled Write service called from this exact invocation
returns to +156 with the initial state and 32 pending message bytes. -/
theorem WriteAt.finish (run : WriteAt m sig signature key u back t w)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (scratch : Memory) :
    ∃ v, writeReply scratch w = some v ∧ AfterWrite m sig signature key u w v := by
  have call := run.2.1
  have frame := call.frame scratch
  have yes := call.reply scratch
  have link := call.linkAfter scratch
  have spills := call.spills scratch
  have data := call.buffered scratch
  generalize writeEffect scratch w = heap at yes link spills data frame
  exact ⟨_, yes, run.request, methodReturn_abi (w.regs 1) 0 0 frame,
    call.link, link, ⟨call.size.1, rfl, rfl⟩, spills, data, run.savedState.after src frame⟩

/-- The actual constructor evidence, SHA response and checked wrapper
precede the concrete Write response on the same received input. -/
def WriteResult (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
  ∃ u, ShaAt m i sig h signature key u ∧ ShaRequest u ∧
    ∀ first, ∃ back t w, shaReply first u = some back ∧
      WriteAt m sig signature key u back t w ∧
      ∀ second, ∃ v, writeReply second w = some v ∧ AfterWrite m sig signature key u w v

/-- For every pair of private scratch images the selected caller
resumes with its SHA-256 digest buffered by the modeled Write service. -/
theorem ripemdWriteReply (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    WriteResult i count sig h signature key := by
  have ok := DigestLayout.ordered valid fit (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide))
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses (unlock.pairLength.trans (by decide))
  obtain ⟨u, run, request, returns⟩ := ripemdWriteEntry valid fit unlock size
  refine ⟨u, run, request, ?_⟩
  intro first
  obtain ⟨back, t, w, reply, prev⟩ := returns first
  exact ⟨back, t, w, reply, prev, prev.finish src⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
