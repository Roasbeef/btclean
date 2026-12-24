import BtcLean.Impl.ISA.Core.StackItemsBackedFrame
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerEntry
import BtcLean.Impl.ISA.Spend.KeyShape

/-!
  # The public key vector at the transaction checker

  The second vector starts 24 bytes after the first. Its begin and
  end pointers remain in the caller's array across the encoding calls.

  Checked claims:
  * The public key header supplies both aligned pointer reads.
  * The first data byte of a nonempty vector is the original tag.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checker can load both pointers of the second vector, which
holds the key in the original stack allocation. -/
theorem CodeMemory.keyHeader (h : CodeMemory hash signature key ptr address array r m) :
    SignatureHeader m (array + 24) address key.length := by
  obtain ⟨contents, _, slots⟩ := h.store.contents
  have align : array.toNat % 8 = 0 := by have := slots.2.2.1; omega
  have read := slots.1.2.1
  have second := contents.tail.head.1
  refine ⟨second.1, second.2.1,
    Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [BitVec.add_assoc]
  exact Spend.rvSlot read align (by decide) (by decide) (by decide)

/-- The first key byte can be read from the original vector, and it is
the exact leading byte of the second pushed element. -/
theorem CodeMemory.keyTag {tag : UInt8} {rest : List UInt8}
    (h : CodeMemory hash signature (tag :: rest) ptr address array r m)
    (bound : (tag :: rest).length ≤ 520) :
    DataAccess permissions.readable address 1 ∧ readLE m address 1 = word tag.toNat := by
  obtain ⟨contents, owned, _⟩ := h.store.contents
  have pos : 0 < (tag :: rest).length := by simp
  have fresh := owned.tail.head pos
  have fits := fresh.2.2.2.1
  have source : Core.ScriptRange m address (address + word (tag :: rest).length)
      (tag :: rest) := by
    refine ⟨?_, by omega, contents.tail.head.2⟩
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (tag :: rest).length < 2 ^ 64), Nat.mod_eq_of_lt fits]
  exact ⟨⟨Nat.mod_one _, by simpa using fresh.1.2.1.field 0 1 (by omega)⟩, source.opcode⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
