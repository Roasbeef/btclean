import BtcLean.Impl.ISA.X86.EngineWitnessDigestLive

/-!
  # The selected x86-64 key at scriptcrypto.Hash160

  Checked claims:
  * Both original scriptSig slots survive the checked call and the
    callee sees exactly the second payload in its incoming slice.
  * The allocator supplies zeroed storage and both hash images remain
    executable. The claim stops before the first hash instruction.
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

/-- The checked constructor and interpreter reach the linked hash
routine with a fresh result area and a copy of the actual key header. -/
def HashAt (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (t : State) : Prop :=
  (∃ v out, RequestAt m i sig h signature key v out ∧ DigestCall sig signature key out t) ∧
    Core.Heap.Preserved live old 296 m t.mem ∧
    Loaded live old t.mem btcdAMD64Hash160Base btcdAMD64Hash160
      (UserSpan permissions.executable btcdAMD64Hash160Base btcdAMD64Hash160.size) ∧
    Loaded live old t.mem btcdAMD64Sha256Base btcdAMD64Sha256
      (UserSpan permissions.executable btcdAMD64Sha256Base btcdAMD64Sha256.size) ∧
    readLE t.mem (window 0 + 376) 8 = 2 ∧ readLE t.mem (window 0 + 160) 8 = 1 ∧
    SliceAt t.mem (window 0 + 288) (window 2) 2 1003 ∧
    PushItem permissions t.mem (window 2) 0xc000 sig.length 0 sig.length 0 signature ∧
    PushItem permissions t.mem (window 2) 0xc000 sig.length signature.byteSize sig.length 1 key ∧
    (∀ j : Nat, j < 20 → t.mem (window 4 + word j) = 0) ∧
    ∀ j (hj : j < key.data.length), t.mem (t.regs 0 + word j) = key.data[j].toBitVec

/-- The hash entry is reachable from the extended concrete fixture. -/
def HashEntry (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  ∃ t, HashAt (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key t

/-- From the reached allocator request and the subsequent checked CALL,
the two original items, key bytes and zero result area all agree. -/
theorem RequestAt.enteredHash {t : State}
    (request : RequestAt m i sig h signature key v out)
    (call : DigestCall sig signature key out t)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (small : sig.length ≤ 10000)
    (images :
      Loaded live old m btcdAMD64Hash160Base btcdAMD64Hash160
        (UserSpan permissions.executable btcdAMD64Hash160Base btcdAMD64Hash160.size) ∧
      Loaded live old m btcdAMD64Sha256Base btcdAMD64Sha256
        (UserSpan permissions.executable btcdAMD64Sha256Base btcdAMD64Sha256.size)) :
    HashAt m i sig h signature key t := by
  obtain ⟨_, _, before, _, _, _, _, charge, index, head, first, second, _⟩ := id request
  have kept := call.preserved before
  have top := call.item src small before second (by decide)
  refine ⟨⟨v, out, request, call⟩, kept, images.1.after kept, images.2.after kept,
    (call.engine 376 8 (by decide)).trans charge, (call.engine 160 8 (by decide)).trans index,
    ⟨(call.engine 288 8 (by decide)).trans head.1,
      (call.engine 296 8 (by decide)).trans head.2.1,
      (call.engine 304 8 (by decide)).trans head.2.2⟩,
    call.item src small before first (by decide), top, ?_, ?_⟩
  · intro j hj
    have gap : DisjointRead hashFrame 448 (window 4) 20 :=
      separate (by decide) (by decide) (by decide)
    exact (call.writes.byte gap hj).trans (zeroDigest_at out.mem j hj)
  · intro j hj
    rw [call.ptr]
    exact top.contents j hj

/-- The selected key enters scriptcrypto.Hash160 after one explicit
newobject reply. The two live slots retain both original payloads. -/
theorem hash (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    HashEntry i count sig h signature key := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have pkSmall := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := DigestLayout.ordered valid fit small pkSmall
  obtain ⟨v, out, request⟩ := DigestLayout.start valid fit unlock size
  obtain ⟨t, call⟩ := request.invoke ok
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  exact ⟨t, request.enteredHash call src small (DigestLayout.hashes ok)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
