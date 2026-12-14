import BtcLean.Impl.ISA.X86.EngineWitnessRipemdSum

/-!
  # The reached x86-64 RIPEMD-160 Sum entry

  Checked claims:
  * Sum receives the receiver updated by Write and its own output
    area with room for exactly 20 bytes.
  * Every input, result, spill and private stack interval has the
    required permission, and the caller's saved state remains live.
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

open BtcLean.Impl.ISA.Scan (Framed)
variable {u w s : State}

/-- The mapped Sum call has a readable state, three writable spill
slots, and twenty separate bytes for the result. -/
def SumRequest (s : State) : Prop :=
  s.pc = btcdAMD64RipemdSumBase ∧
    Loaded live old s.mem btcdAMD64RipemdSumBase btcdAMD64RipemdSum
      (UserSpan permissions.executable btcdAMD64RipemdSumBase btcdAMD64RipemdSum.size) ∧
    s.regs 4 = methodBase ∧
    readLE s.mem (s.regs 4) 8 = btcdAMD64Ripemd160Base + 187 ∧
    UserSpan permissions.readable (s.regs 4) 8 ∧
    UserSpan permissions.writable 0x7000 (shaScratch (s.regs 4)) ∧
    UserSpan permissions.writable (s.regs 4 + 16) 24 ∧
    UserSpan permissions.readable (s.regs 0) 104 ∧
    s.regs 1 = 0 ∧ s.regs 7 = 20 ∧
    UserSpan permissions.writable (s.regs 3) 20 ∧
    DisjointRead (s.regs 3) 20 (s.regs 0) 104

/-- The reached Sum call has the required execution and data permissions. -/
theorem SumCall.request (call : SumCall key v s) (code : RipemdCode s.mem) : SumRequest s := by
  refine ⟨call.pc, code.sum, call.top, call.link, ?_, ?_, ?_, ?_,
    call.size.1, call.size.2, ?_, ?_⟩
  · rw [call.top]
    exact readable (by decide)
  · rw [call.top]
    exact writable (by decide) (by decide)
  · rw [call.top]
    exact writable (by decide) (by decide)
  · rw [call.ctx]
    exact readable (by decide)
  · rw [call.dest]
    exact writable (by decide) (by decide)
  rw [call.dest, call.ctx]
  exact separate (by decide) (by decide) (by decide)

/-- The received Sum state retains the earlier wrapper and all
active script data on the same hash path. -/
def SumAt (m : Memory) (sig : List UInt8) (signature key : Script.Token) (u v s : State) : Prop :=
  SumCall key v s ∧ RipemdLive m s.mem sig signature key u ∧ SumRequest s

/-- The actual Write return leads to the checked Sum call. -/
theorem AfterWrite.toSum {t : State} (result : AfterWrite m sig signature key u w v)
    (call : WriteCall key t w)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig) :
    ∃ s, SumAt m sig signature key u v s := by
  obtain ⟨s, enter⟩ := result.invoke call
  have frame : Framed v.mem s.mem 0x7000 writeSize :=
    fun a n gap => enter.effect a n (gap.storeField (shaScratch methodBase) 64
      (by unfold writeSize; omega))
  have kept := result.held.after src frame
  exact ⟨s, enter, kept, enter.request kept.code⟩

/-- For every SHA and Write scratch choice, Sum starts with the
selected digest in the receiver and a separate destination slice. -/
def SumEntry (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
  ∃ u, ShaAt m i sig h signature key u ∧ ShaRequest u ∧
    ∀ first, ∃ back t w, shaReply first u = some back ∧
      WriteAt m sig signature key u back t w ∧
      ∀ second, ∃ v s, writeReply second w = some v ∧ AfterWrite m sig signature key u w v ∧
        SumAt m sig signature key u v s

/-- The selected caller reaches the mapped Sum entry with all
of the buffered SHA-256 bytes of the second push. -/
theorem ripemdSumEntry (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    SumEntry i count sig h signature key := by
  have ok := DigestLayout.ordered valid fit (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide))
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses (unlock.pairLength.trans (by decide))
  obtain ⟨u, run, request, returns⟩ := ripemdWriteReply valid fit unlock size
  refine ⟨u, run, request, ?_⟩
  intro first
  obtain ⟨back, t, w, reply, prev, next⟩ := returns first
  refine ⟨back, t, w, reply, prev, ?_⟩
  intro second
  obtain ⟨v, yes, after⟩ := next second
  obtain ⟨s, enter⟩ := after.toSum prev.2.1 src
  exact ⟨v, s, yes, after, enter⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
