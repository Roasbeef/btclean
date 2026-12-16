import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterSelectedWitness
import BtcLean.Impl.ISA.Spend.KeyHashTokens

/-!
  # The inline signing script in the RV64 loop

  CHECKSIG has already removed any matching signature pushes.
  The first signing pass and the payload pass both see this same
  inline object and its actual four-byte length field.

  Checked claims:
  * The caller supplies the exact script after signature removal.
  * The script occupies either four or twenty-five bytes.
  * Prior signing writes preserve its length and every byte.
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
variable {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}

open BtcLean.Impl.ISA.TokenizerImages
variable {code : List UInt8} {pos n : Nat} {second : Bool}
  {ptr address array : Word} {key : List UInt8} {method : UInt8}


variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The source connects the signing frame's original argument with
the script object, its checked extent and the linked image. -/
structure ScriptSource (hash code : List UInt8) (entry : State) : Prop where
  /-- The checker compares a HASH160 commitment. -/
  size : hash.length = 20
  /-- The inline script can be scanned without any external storage. -/
  bound : 0 < code.length ∧ code.length ≤ 25
  /-- Each complete token differs from the separator opcode. -/
  tokens : Spend.SeparatorFree code 0
  /-- The hash call receives the actual locking object. -/
  ptr : entry.regs 11 = checkFrame + 56
  /-- The selected checker supplies the linked text and data. -/
  image : ImageAt hash entry.mem
  /-- The process guard is present before the first scan. -/
  guard : readLE entry.mem 0x6028 8 = 0xc0ffee
  /-- The locking object carries the exact code size. -/
  length : readLE entry.mem (checkFrame + 84) 4 = word code.length
  /-- The full script occupies the original inline object. -/
  contents : Core.ScriptRange entry.mem (lockAt 0) (lockAt code.length) code

/-- The reached CHECKSIG call supplies the script produced by
signature removal, including the case where the push is deleted. -/
theorem scriptSource (h : AtSignatureHash hash signature key ptr address array r q method s entry)
    (size : hash.length = 20) : ScriptSource hash (Spend.keyHashCode hash signature) entry := by
  refine ⟨size, ?_, Spend.keyHashCode_tokens size, h.args.2.2.2.1, h.memory.inputs.image,
    h.memory.inputs.guard, h.memory.inputs.length, h.memory.inputs.code⟩
  rw [Spend.keyHashCode_length size]
  split <;> decide

/-- No previous signing write changes the inline length or any
byte of the suffix still to be parsed. -/
theorem ScriptSource.ready (source : ScriptSource hash code entry)
    (writes : PubWrites entry.mem m) (fit : pos ≤ code.length) :
    readLE m (checkFrame + 84) 4 = word code.length ∧
    Core.ScriptRange m (lockAt pos) (lockAt code.length) (code.drop pos) := by
  have live : Core.ScriptRange m (lockAt 0) (lockAt code.length) code :=
    source.contents.after fun _ lt =>
      Framed.byte writes (away (by decide)) (lt.trans_le source.bound.2)
  exact ⟨(writes _ _ (away (by decide))).trans source.length, live.drop fit⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
