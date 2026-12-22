import BtcLean.Impl.ISA.RV64.VerifyBackupMethodWeight

/-!
  # Reusing the RV64 signature writer with the original witness

  The writer reads the transaction image and the two selected operands.
  Its static byte set excludes all three witness cursor words. This
  lets the writer use its original image predicate on the very same
  states that carry the witness view for VerifyScript.

  Checked claims:
  * Installing the witness leaves every static byte unchanged.
  * The original SignatureHash states meet the writer's entry condition.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open KeyHash (deleteFrame)
open Core.Legacy (image)
open BtcLean.Secp256k1

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {block : BtcLean.Block}

open KeyHash (AtSignatureHash ImageAt)
open Core.Legacy (caller)
variable {empty : Bool} {r rs : Nat → Word}

/-- On the writer's static addresses the installed witness and the ordinary
transaction loader give the same bytes. The current heap is unchanged. -/
theorem writerImage (h : ImageAt (supplied := ⟨Core.SequenceWitness.install m empty⟩) hash heap) :
    ImageAt (supplied := ⟨m⟩) hash heap := by
  intro a fixed
  have gap : DisjointRead Core.SequenceWitness.address 24 a 1 := by
    apply Core.SequenceWitness.apart
    unfold KeyHash.staticByte at fixed
    omega
  have same := (Core.SequenceWitness.frame m empty).byte gap (by decide : 0 < 1)
  have byte : Core.SequenceWitness.install m empty a = m a := by simpa [word] using same
  refine (h a fixed).trans ?_
  unfold VerifySequenceFixture.memory EngineWitness.Segment.loadWith
  simp only [byte]

/-- The witness-bearing transaction passes the original writer entry
predicate without replacing either physical state, register file or heap. -/
theorem writerCall
    (h : AtSignatureHash (supplied := ⟨Core.SequenceWitness.install (image tx.body i coin) empty⟩)
      hash left right ptr address array r rs method b q) :
    AtSignatureHash (supplied := caller tx i coin)
      hash left right ptr address array r rs method b q := by
  obtain ⟨path, pc, args, localState, mem, fields, data, saved, inputs, key⟩ := h
  obtain ⟨stack, guard, version, len, code, store, installed⟩ := inputs
  let _ := caller tx i coin
  exact ⟨path, pc, args, localState, mem, fields, data, saved,
    ⟨stack, guard, version, len, code, store, writerImage (empty := empty) installed⟩, key⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
