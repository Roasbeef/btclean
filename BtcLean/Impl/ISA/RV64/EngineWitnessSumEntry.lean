import BtcLean.Impl.ISA.RV64.EngineWitnessRipemdSum

/-!
  # The mapped RV64 Sum entry on the selected input

  Checked claims:
  * The wrapper reaches Sum with the actual buffered key digest,
    the mapped method, and the permissions for input and output.
  * This holds for every pair of private stack contents admitted
    by the earlier SHA-256 and Write contracts.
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

/-- Sum has executable text, readable receiver storage and a separate
empty destination, plus stack space for its private frame and spills. -/
def SumRequest (s : State) : Prop :=
  s.pc = btcdRV64RipemdSumBase ∧
  Loaded live old s.mem btcdRV64RipemdSumBase btcdRV64RipemdSum
    (TextAccess permissions btcdRV64RipemdSumBase btcdRV64RipemdSum.size) ∧
  s.regs 1 = btcdRV64Ripemd160Base + 346 ∧ s.regs 2 = methodBase ∧
  s.regs 27 = 0x6000 ∧ readLE s.mem (s.regs 27 + 16) 8 = 0x7000 ∧
  0x7000 < (s.regs 2 - 160).toNat ∧
  Span permissions.writable 0x7000 methodScratch ∧
  Span permissions.writable (s.regs 2 + 16) 24 ∧
  Span permissions.readable (s.regs 10) 104 ∧
  s.regs 12 = 0 ∧ s.regs 13 = 20 ∧ Span permissions.writable (s.regs 11) 20 ∧
  DisjointRead (s.regs 11) 20 (s.regs 10) 104

/-- The actual arguments admit Sum without a stack move or slice growth. -/
theorem SumCall.request (call : SumCall key v s)
    (held : RipemdLive m s.mem sig signature key u) : SumRequest s := by
  refine ⟨call.pc, held.code.sum, call.link, call.top, call.thread, ?_, ?_,
    writable (by decide) (by decide), ?_, ?_, call.size.1, call.size.2, ?_, ?_⟩
  · rw [call.thread]
    exact held.guard
  · rw [call.top]
    decide
  · rw [call.top]
    exact writable (by decide) (by decide)
  · rw [call.ctx]
    exact readable (by decide)
  · rw [call.dest]
    exact writable (by decide) (by decide)
  rw [call.dest, call.ctx]
  exact separate (by decide) (by decide) (by decide)

/-- The Sum call, its reached request and all live caller data hold together. -/
def SumAt (m : Memory) (sig : List UInt8) (signature key : Script.Token) (u v s : State) : Prop :=
  SumCall key v s ∧ RipemdLive m s.mem sig signature key u ∧ SumRequest s

/-- Reaching Sum leaves the saved links, earlier stack items and
allocated result intact on the same calling path. -/
theorem AfterWrite.toSum (result : AfterWrite m sig signature key u w v) :
    ∃ s, SumAt m sig signature key u v s := by
  obtain ⟨s, enter⟩ := result.invoke
  have frame : Framed v.mem s.mem 0x7000 writeSize :=
    fun a n gap => enter.effect a n (gap.storeField (methodScratch + 44) 20
      (by unfold writeSize; omega))
  have link := (enter.effect _ _ (separate (by decide) (by decide) (by decide))).trans
    result.held.saved
  have held := result.held.after frame link
  exact ⟨s, enter, held, enter.request held⟩

/-- The selected caller reaches Sum for each pair of earlier scratch contents. -/
def SumEntryIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  ∃ u, ShaAt m i sig h signature key u ∧ ShaRequest u ∧
    ∀ first, ∃ back t w, shaReply first u = some back ∧
      WriteAt m sig signature key u back t w ∧
      ∀ second, ∃ v s, writeReply second w = some v ∧ AfterWrite m sig signature key u w v ∧
        SumAt m sig signature key u v s

/-- The same checkpoint in the original zero-filled caller. -/
def SumEntry (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  SumEntryIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- The second push's SHA-256 bytes are the actual pending message in
the receiver of the linked Sum call. -/
theorem ripemdSumEntryIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    SumEntryIn initial i sig h signature key := by
  obtain ⟨u, run, request, returns⟩ := ripemdWriteReplyIn valid fit unlock size ok
  refine ⟨u, run, request, ?_⟩
  intro first
  obtain ⟨back, t, w, reply, prev, next⟩ := returns first
  refine ⟨back, t, w, reply, prev, ?_⟩
  intro second
  obtain ⟨v, yes, after⟩ := next second
  obtain ⟨s, enter⟩ := after.toSum
  exact ⟨v, s, yes, after, enter⟩

/-- The original caller specializes this path to its initial memory. -/
theorem ripemdSumEntry (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    SumEntry i count sig h signature key :=
  ripemdSumEntryIn valid fit unlock size (stock valid fit unlock size)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
