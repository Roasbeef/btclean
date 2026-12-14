import BtcLean.Impl.ISA.RV64.EngineWitnessRipemdCall

/-!
  # The RIPEMD-160 wrapper on the selected key in RV64 btcd

  The checked caller resumes from the modeled SHA-256 return.
  All bytes transferred by the copy loop are readable at the
  wrapper entry, where no RIPEMD-160 code has run yet.

  Checked claims:
  * The wrapper and both method images remain mapped.
  * The wrapper receives the exact digest of the second push.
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

/-- All three linked images needed by Ripemd160 are executable. -/
structure RipemdCode (m : Memory) : Prop where
  /-- The wrapper is ready to run. -/
  wrapper : Loaded live old m btcdRV64Ripemd160Base btcdRV64Ripemd160
    (TextAccess permissions btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
  /-- The digest's Write method is mapped at its linked address. -/
  write : Loaded live old m btcdRV64RipemdWriteBase btcdRV64RipemdWrite
    (TextAccess permissions btcdRV64RipemdWriteBase btcdRV64RipemdWrite.size)
  /-- The digest's Sum method is mapped at its linked address. -/
  sum : Loaded live old m btcdRV64RipemdSumBase btcdRV64RipemdSum
    (TextAccess permissions btcdRV64RipemdSumBase btcdRV64RipemdSum.size)

/-- All three routine images survive writes outside their protected ranges. -/
theorem RipemdCode.after {heap : Memory} (code : RipemdCode m)
    (kept : Core.Heap.Preserved live old 296 m heap) : RipemdCode heap :=
  ⟨code.wrapper.after kept, code.write.after kept, code.sum.after kept⟩

/-- The ordered caller memory contains the exact wrapper and method images. -/
theorem ripemdCodeIn {initial : Memory} {pk : List UInt8}
    (ok : Segment.Installed initial (DigestLayout.parts i count sig pk)) :
    RipemdCode initial := by
  exact ⟨DigestLayout.codeIn ok 24 rfl (by decide +kernel),
    DigestLayout.codeIn ok 22 rfl (by decide +kernel),
    DigestLayout.codeIn ok 23 rfl (by decide +kernel)⟩

/-- The original caller specializes this path to its initial memory. -/
theorem ripemdCode {pk : List UInt8}
    (ok : Segment.ordered 0 (DigestLayout.parts i count sig pk) = true) :
    RipemdCode (DigestLayout.memory i count sig pk) :=
  ripemdCodeIn (.stock ok)

/-- Ripemd160 receives the live digest while the engine, both original
payloads, the routines and the stack guard remain available. -/
def RipemdAt (m : Memory) (sig : List UInt8) (signature key : Script.Token)
    (u back t : State) : Prop :=
  AfterSha m sig signature key u back ∧ RipemdCall key u back t ∧
  HashLive m t.mem sig signature key ∧ RipemdCode t.mem ∧
  readLE t.mem (t.regs 27 + 16) 8 = 0x7000

/-- From the SHA return the checked copy and call preserve all the
data needed at the start of the RIPEMD-160 wrapper. -/
theorem AfterSha.arrive (prev : AfterSha m sig signature key u back)
    (code : RipemdCode m) (guard : readLE m (0x6000 + 16) 8 = 0x7000) :
    ∃ t, RipemdAt m sig signature key u back t := by
  obtain ⟨t, call⟩ := prev.invoke
  have data := prev.2.1.afterStack (by decide) (by decide) call.effect
  refine ⟨t, prev, call, data, code.after data.kept, ?_⟩
  rw [call.thread]
  exact (data.kept _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans guard

/-- Every choice of scratch for the explicit SHA-256 return leads from
the same original caller to a mapped RIPEMD-160 entry. -/
def RipemdEntryIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  ∃ u, ShaAt m i sig h signature key u ∧ ShaRequest u ∧
    ∀ scratch, ∃ back t, shaReply scratch u = some back ∧ RipemdAt m sig signature key u back t

/-- The same checkpoint in the original zero-filled caller. -/
def RipemdEntry (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  RipemdEntryIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- On any selected input with two nonempty pushes the linked caller
copies the SHA-256 digest of the second push into the Ripemd160 argument. -/
theorem ripemdIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    RipemdEntryIn initial i sig h signature key := by
  obtain ⟨u, run, request, returns⟩ := sha256ReplyIn valid fit unlock size ok
  refine ⟨u, run, request, ?_⟩
  intro scratch
  obtain ⟨back, reply, prev⟩ := returns scratch
  obtain ⟨t, enter⟩ := prev.arrive (ripemdCodeIn ok) (DigestLayout.guardIn ok)
  exact ⟨back, t, reply, enter⟩

/-- The original caller specializes this path to its initial memory. -/
theorem ripemd (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    RipemdEntry i count sig h signature key :=
  ripemdIn valid fit unlock size (stock valid fit unlock size)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
