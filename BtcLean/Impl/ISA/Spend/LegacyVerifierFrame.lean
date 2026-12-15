import BtcLean.Impl.ISA.Spend.LegacyVerifier

/-!
  # The legacy verifier across a call frame

  Both Go targets adjust their stack before entering the method for
  the embedded verifier. The previous receiver and its slice headers
  remain accessible throughout these changes.

  Checked claims:
  * A frame disjoint from a slice and its bytes retains its contents.
  * If the engine still represents the transaction, the embedded
    receiver and its four slices select the same signing arguments.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyVerifier

open BtcLean.Script BtcLean.Script.Interpreter BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend.TxRead (slice)

variable {m : Memory} {base : Word} {body : TxBody} {i : Nat}
  {hash sig pub : List UInt8} {method : UInt8}

open BtcLean.Impl.ISA.Scan (Framed)

variable {heap : Memory} {sp : Word} {size : Nat}

/-- Both header reads and every received byte are unchanged by a
frame disjoint from those reads. -/
theorem framedSlice {bytes : List UInt8} (before : slice m base = bytes)
    (frame : Framed m heap sp size) (header : DisjointRead sp size base 16)
    (data : DisjointRead sp size (readLE m base 8) bytes.length) :
    slice heap base = bytes := by
  subst bytes
  have first : DisjointRead sp size base 8 := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using header.field 0 8 (by decide)
  have len : readLE heap (base + 8) 8 = readLE m (base + 8) 8 :=
    frame _ _ (header.field 8 8 (by decide))
  rw [slice, frame _ _ first, len]
  apply List.ext_getElem
  · simp only [slice, ShaReply.argument, List.length_ofFn]
  intro j _ hj
  simp only [slice, ShaReply.argument, List.getElem_ofFn, frame.byte data hj]

/-- The receiver keeps the same transaction and signing operands
across a disjoint stack frame, provided the engine's transaction
and nested arrays remain represented. -/
theorem At.after (before : At m base body i hash sig pub method) (frame : Framed m heap sp size)
    (receiver : DisjointRead sp size base 116)
    (engine : DisjointRead sp size (readLE m (base + 8) 8) 80)
    (full : DisjointRead sp size (readLE m (base + 16) 8) sig.length)
    (der : DisjointRead sp size (readLE m (base + 40) 8) sig.dropLast.length)
    (key : DisjointRead sp size (readLE m (base + 64) 8) pub.length)
    (program : DisjointRead sp size (readLE m (base + 88) 8) (payToPubKeyHashScript hash).length)
    (tx : TxFixture.BodyAt heap (readLE m (base + 8) 8 + 8) i body) :
    At heap base body i hash sig pub method := by
  have tag : DisjointRead sp size base 1 := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using receiver.field 0 1 (by decide)
  have vm : readLE heap (base + 8) 8 = readLE m (base + 8) 8 :=
    frame _ _ (receiver.field 8 8 (by decide))
  refine ⟨(frame _ _ tag).trans before.tag, ?_, ?_,
    framedSlice before.signature frame (receiver.field 16 16 (by decide)) full,
    framedSlice before.encoding frame (receiver.field 40 16 (by decide)) der,
    framedSlice before.key frame (receiver.field 64 16 (by decide)) key,
    framedSlice before.program frame (receiver.field 88 16 (by decide)) program,
    ?_, before.last⟩
  · rw [vm]
    exact tx
  · rw [vm]
    exact (frame _ _ (engine.field 72 8 (by decide))).trans before.selected
  exact (congrArg (BitVec.truncate 32) (frame _ _ (receiver.field 112 4 (by decide)))).trans
    before.hashType

end BtcLean.Impl.ISA.Spend.LegacyVerifier
