import BtcLean.Impl.ISA.RV64.VerifyKeyHashPayloadWritten
import BtcLean.Impl.ISA.Core.CopyRange

/-!
  # The bytes returned by the RV64 signature builder

  A successful copy preserves the header written earlier. Joining it
  with the copied range proves agreement with the canonical encoding.

  Checked claims:
  * The size is exact and writes stay within the size field and payload.
  * The returned range contains the entire canonical signature push.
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

variable {data dst : Word}

/-- The stored count is the sum including any original storage bias.
The copy itself leaves that word unchanged. -/
theorem PayloadWritten.count (h : PayloadWritten r ptr dst width n s t)
    (apart : DisjointRead dst n (pushObject + 28) 4) (small : width + n ≤ 784) :
    readLE t.mem (pushObject + 28) 4 = word (width + n) := by
  rw [h.copied.1 _ _ apart, payloadCount, readStoredSize, (Spend.signatureWord small).1]

/-- Every read outside the count field and the payload observes the
value from before the copy. -/
theorem PayloadWritten.same (h : PayloadWritten r ptr dst width n s t) {a : Word} {k : Nat}
    (field : DisjointRead (pushObject + 28) 4 a k) (apart : DisjointRead dst n a k) :
    readLE t.mem a k = readLE s.mem a k :=
  (h.copied.1 _ _ apart).trans (field.read_store _ _)

/-- The count write and byte loop produce a contiguous canonical
push at the supplied storage address, including the hash type. -/
theorem PayloadWritten.range
    (h : PayloadWritten r ptr dst width signature.length s t)
    (bound : signature.length ≤ 520)
    (cursor : dst = data + word (Spend.signatureHeader signature).length)
    (header : Core.ScriptRange s.mem data (data + word (Spend.signatureHeader signature).length)
      (Spend.signatureHeader signature))
    (source : Core.ScriptRange s.mem ptr (ptr + word signature.length) signature)
    (headGap : DisjointRead (pushObject + 28) 4 data (Spend.signatureHeader signature).length)
    (bodyGap : DisjointRead (pushObject + 28) 4 ptr signature.length)
    (fits : data.toNat + (Script.pushEncoding signature).length < 2 ^ 64) :
    Core.ScriptRange t.mem data (data + word (Script.pushEncoding signature).length)
      (Script.pushEncoding signature) := by
  have limit := Spend.signatureTotal bound
  rw [Spend.signaturePush bound] at limit fits ⊢
  have update : Framed s.mem (payloadCount s.mem (width + signature.length))
      (pushObject + 28) 4 := fun _ _ gap => gap.read_store _ _
  subst dst
  exact h.copied.appendRange (header.after fun _ hi => update.byte headGap hi)
    (source.after fun _ hi => update.byte bodyGap hi) fits (by omega)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
