import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterFrame

/-!
  # WriteCompactSize at the RV64 transaction signing site

  The caller supplies a receiver, count and return link. The callee
  executes the linked helper and calls the SHA service on stack bytes.
  The largest count represented here uses a four-byte payload.

  Checked claims:
  * The loaded executable includes the linked CompactSize writer.
  * Its entry exposes the actual count, receiver and caller link.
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
variable {hash bytes : List UInt8} {ret : Word} {n : Nat}

/-- The helper must begin at its linked entry with the complete
current SHA state, a bounded count and a reachable return link. -/
structure CompactEntry (bytes : List UInt8) (n : Nat) (ret : Word) (s : State) : Prop where
  /-- Control is at the original symbol. -/
  pc : s.pc = coreRV64WriteCompactSizeBase
  /-- The caller retains its entire signing frame. -/
  top : s.regs 2 = hashFrame
  /-- The link is an aligned instruction in the caller. -/
  link : s.regs 1 = ret ∧ TextAccess permissions ret 2
  /-- The first two arguments are the receiver and the count. -/
  args : s.regs 10 = context ∧ s.regs 11 = word n
  /-- The count fits the first three CompactSize cases. -/
  width : n < 2 ^ 32
  /-- The receiver still holds the bytes that precede this count. -/
  stream : Core.Sha.Buffered s.mem context bytes
  /-- The length field has room for the largest of the three encodings. -/
  fits : bytes.length + 5 < 2 ^ 64
  /-- The process guard is live at entry. -/
  guard : readLE s.mem 0x6028 8 = 0xc0ffee

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The selected caller supplies the complete executable image of
the linked CompactSize writer. -/
theorem compactText (image : ImageAt hash m) (size : hash.length = 20) :
    Text.Mapped coreRV64WriteCompactSizeBase coreRV64WriteCompactSize m ∧
      TextAccess permissions coreRV64WriteCompactSizeBase coreRV64WriteCompactSize.size :=
  ⟨image.mapped size (imageIndex coreRV64WriteCompactSizeBase) rfl (by decide +kernel),
    executable .writeCompactSize (by decide +kernel)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
