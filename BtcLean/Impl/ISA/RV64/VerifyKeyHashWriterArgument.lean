import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterLocal

/-!
  # The actual RV64 signing request for the transaction version

  The retained caller supplies the header after initialization.
  The word loaded by SignatureHash and the address passed to Write
  determine the first four bytes without a separate data premise.

  Checked claims:
  * Every byte of the copied version agrees with the independent
    preimage of the selected P2PKH transaction.
  * The request satisfies the SHA-256 memory and entry conditions.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {hash signature key : List UInt8}
  {method : UInt8} {ptr address array : Word}

open BtcLean.Serialize

/-- The current version argument contains the first four bytes of
the independently computed signing preimage for the selected input. -/
theorem AtVersion.argument (h : AtVersion method s t)
    (image : ImageAt (supplied := caller tx i coin) hash s.mem) (size : hash.length = 20)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (code : List UInt8) :
    ShaReply.argument t.mem (t.regs 11) (t.regs 12) =
      (Script.Sighash.legacyPreimage code tx.body i method.toUInt32).take 4 := by
  let supplied := caller tx i coin
  have live := (ready_writes s.mem).image image
  have header := (Core.Legacy.fields limits selected (live.keepsCaller size)).2.toHeaderAt
  rw [h.mem, h.args.2.1, h.args.2.2]
  exact version_argument header method i code

/-- The linked Write call has a readable version, an empty receiver
and scratch below the local frame, all in disjoint regions. -/
theorem AtVersion.request (h : AtVersion method s t)
    (image : ImageAt (supplied := caller tx i coin) hash s.mem) (size : hash.length = 20)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (top : s.regs 2 = hashFrame) (signature : List UInt8) :
    Request [] (Codec.encode tx.body.version) (coreRV64SignatureHashBase + 254) t := by
  let supplied := caller tx i coin
  have current := image.trace h.trace
  have ex := (current.signatureHash size).2
  have src := h.argument image size limits selected (Spend.keyHashCode hash signature)
  rw [Core.Legacy.version_prefix] at src
  have stack := (h.live.2.2 2 (by decide)).trans top
  have count : (Codec.encode tx.body.version).length = 4 := rfl
  refine ⟨h.target, writeText current size, ⟨h.link, by decide, ex.2.field 254 2 (by decide)⟩,
    h.args.1, ⟨readable (by decide), writable (by decide) (by decide), by decide⟩,
    h.initial.buffered, ?_, ⟨?_, src⟩, ?_, ?_⟩
  · rw [count, h.args.2.2]
    decide
  · rw [count, h.args.2.1]
    exact readable (by decide)
  · rw [stack]
    exact ⟨by decide, by decide, readable (by decide), writable (by decide) (by decide)⟩
  rw [count, h.args.2.1, stack]
  exact ⟨away (by decide), away (by decide), away (by decide)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
