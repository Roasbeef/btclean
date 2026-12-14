import BtcLean.Impl.ISA.X86.EngineWitnessRipemdCall

/-!
  # The x86-64 caller reaches the mapped Ripemd160 routine

  Checked claims:
  * The linked caller supplies the complete SHA-256 result from the
    explicit service, even when that service overwrites its scratch area.
  * Ripemd160, Write and Sum remain mapped at their pinned addresses
    at the call. Both original items and the engine counter survive.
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

/-- The mapped RIPEMD-160 wrapper and its two methods are executable. -/
structure RipemdCode (m : Memory) : Prop where
  /-- The linked hash wrapper is executable. -/
  wrapper : Loaded live old m btcdAMD64Ripemd160Base btcdAMD64Ripemd160
    (UserSpan permissions.executable btcdAMD64Ripemd160Base btcdAMD64Ripemd160.size)
  /-- The digest's Write method is executable. -/
  write : Loaded live old m btcdAMD64RipemdWriteBase btcdAMD64RipemdWrite
    (UserSpan permissions.executable btcdAMD64RipemdWriteBase btcdAMD64RipemdWrite.size)
  /-- The digest's Sum method is executable. -/
  sum : Loaded live old m btcdAMD64RipemdSumBase btcdAMD64RipemdSum
    (UserSpan permissions.executable btcdAMD64RipemdSumBase btcdAMD64RipemdSum.size)

/-- All three images survive any path that keeps the loaded text. -/
theorem RipemdCode.after {heap : Memory} (code : RipemdCode m)
    (kept : Core.Heap.Preserved live old 296 m heap) : RipemdCode heap :=
  ⟨code.wrapper.after kept, code.write.after kept, code.sum.after kept⟩

/-- The ordered overlay includes all three images before execution. -/
theorem ripemdCode {pk : List UInt8}
    (ok : Segment.ordered 0 (DigestLayout.parts i count sig pk) = true) :
    RipemdCode (DigestLayout.memory i count sig pk) :=
  ⟨DigestLayout.code ok 19 rfl (by decide +kernel),
    DigestLayout.code ok 17 rfl (by decide +kernel),
    DigestLayout.code ok 18 rfl (by decide +kernel)⟩

/-- The reached Ripemd160 entry retains both scriptSig items, every
input digest byte, the loaded routines and the active stack guard. -/
def RipemdAt (m : Memory) (sig : List UInt8) (signature key : Script.Token)
    (u back t : State) : Prop :=
  AfterSha m sig signature key u back ∧ RipemdCall key u back t ∧
    HashLive m t.mem sig signature key ∧ RipemdCode t.mem ∧
    readLE t.mem (t.regs 14 + 16) 8 = 0x7000

/-- The actual copy and CALL leave the selected stack, guard and
three linked routines ready at the RIPEMD-160 wrapper entry. -/
theorem AfterSha.arrive {u back : State} (prev : AfterSha m sig signature key u back)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (code : RipemdCode m) (guard : readLE m (0x6000 + 16) 8 = 0x7000)
    (image : ParserImage permissions live m old 0x6000) :
    ∃ t, RipemdAt m sig signature key u back t := by
  obtain ⟨t, call⟩ := prev.invoke
  have data := prev.2.1.after (next := t.mem) src
    (by rw [call.memory]; exact ripemdStores_framed _ _)
  refine ⟨t, prev, call, data, code.after data.kept, ?_⟩
  rw [call.thread.1]
  exact (data.kept _ _ image.guard image.apart).trans guard

/-- The exact selected caller reaches the mapped Ripemd160 entry
for every choice of scratch in the modeled SHA-256 return. -/
def RipemdEntry (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
  ∃ u, ShaAt m i sig h signature key u ∧ ShaRequest u ∧
    ∀ scratch, ∃ back t, shaReply scratch u = some back ∧ RipemdAt m sig signature key u back t

/-- For a two-push scriptSig the linked caller supplies the exact
SHA-256 digest of the second push to the pinned Ripemd160 routine. -/
theorem ripemd (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    RipemdEntry i count sig h signature key := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have pkSmall := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := DigestLayout.ordered valid fit small pkSmall
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  obtain ⟨u, run, request, returns⟩ := sha256Reply valid fit unlock size
  refine ⟨u, run, request, ?_⟩
  intro scratch
  obtain ⟨back, reply, prev⟩ := returns scratch
  obtain ⟨t, enter⟩ := prev.arrive src (ripemdCode ok)
    (Segment.readField (i := 6) ok rfl) (DigestLayout.parser ok)
  exact ⟨back, t, reply, enter⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
