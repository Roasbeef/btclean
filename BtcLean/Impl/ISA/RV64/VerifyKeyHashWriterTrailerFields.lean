import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterTrailerWrite

/-!
  # The full lock time and method from the RV64 caller

  The transaction header supplies lock time. The signing routine
  saved the complete method at entry before it masked any bits.
  Both measured calls return to their original links.

  Checked claims:
  * The lock time contributes the exact four bytes of the selected transaction.
  * The full saved method contributes four little-endian bytes.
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
variable {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open BtcLean.Serialize
open Spend
variable {tx : Tx} {coin : Coin} {input : TxIn}

variable {P Q : State → Prop} {n : Nat} {size : script.length ≤ 10000}
variable {addr ret : Word} {chunk : List UInt8}


/-- The first trailer write appends the selected transaction's
lock time, preserving the saved method and its return address. -/
theorem OutputLive.lockTime (h : OutputLive entry tx.body bytes s)
    (image : ScriptImage (supplied := caller tx i coin) script entry.mem)
    (size : script.length ≤ 10000) (limits : TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (pc : s.pc = coreRV64SignatureHashBase + 710) (fits : bytes.length + 4 < 2 ^ 64) :
    WriteThrough bytes (Codec.encode tx.body.lockTime) (coreRV64SignatureHashBase + 726) s
      fun out => out.pc = coreRV64SignatureHashBase + 726 ∧
        OutputLive entry tx.body (bytes ++ Codec.encode tx.body.lockTime) out := by
  let supplied := caller tx i coin
  have current := h.writes.image image
  have header := (Core.Legacy.fields limits selected (current.keepsCaller size)).2.toHeaderAt
  obtain ⟨mapped, ex⟩ := current.signatureHash size
  have path := lockTimeCall mapped ex h.base.1 h.args.2.1 h.args.2.2
  rw [← pc] at path
  refine h.trailer image size path ⟨by decide, ex.2.field 726 2 (by decide)⟩ ?_
    ⟨readable (by decide), away (by decide), away (by decide)⟩
    (header.lockTime_copy (wordCopy_read _ _ _)) (encodeBitVecLE_length _ _) fits
  exact fun _ _ gap => (gap.storeField 64 4 (by decide)).read_store _ _

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The second trailer write appends the original method from the
saved argument, then returns to the digest initialization site. -/
theorem OutputLive.method (h : OutputLive entry body bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000) (mode : entry.regs 14 = 1)
    (pc : s.pc = coreRV64SignatureHashBase + 726) (fits : bytes.length + 4 < 2 ^ 64) :
    WriteThrough bytes (Codec.encode (1 : UInt32)) (coreRV64SignatureHashBase + 740) s
      fun out => out.pc = coreRV64SignatureHashBase + 740 ∧
        OutputLive entry body (bytes ++ Codec.encode (1 : UInt32)) out := by
  obtain ⟨mapped, ex⟩ := (h.writes.image image).signatureHash size
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, full⟩ := h.saved
  have path := methodCall mapped ex h.base.1 h.args.2.1 (full.trans mode)
  rw [← pc] at path
  refine h.trailer image size path ⟨by decide, ex.2.field 740 2 (by decide)⟩ ?_
    ⟨readable (by decide), away (by decide), away (by decide)⟩
    (Core.Legacy.method_copy (method := 1) (methodCopy _)) (encodeBitVecLE_length _ _) fits
  exact fun _ _ gap => (gap.storeField 56 4 (by decide)).read_store _ _

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
