import BtcLean.Impl.ISA.X86.EvalSignatureEnter

/-!
  # The x86-64 linked insertion receives the first push byte

  The byte lives below the canary. The eight-byte link cannot cover
  that byte or the caller's destination script.

  Checked claims:
  * The referenced byte agrees with the head of pushEncoding.
  * The call installs the expected return address and preserves
    reads outside the frame and the new link.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array script guard : Word} {s t : State} {n : Nat}

/-- The caller can recover all reads outside the 72-byte frame and
the nested link, including the original signature vector. -/
theorem AtInsert.kept (h : AtInsert sp n s t) {a : Word} {k : Nat}
    (body : DisjointRead sp 72 a k) (link : DisjointRead (sp - 8) 8 a k) :
    readLE t.mem a k = readLE s.mem a k := by
  have byte : DisjointRead (sp + markerOffset n) 1 a k := by
    unfold markerOffset
    split_ifs
    · exact body.storeField 3 1 (by decide)
    · exact body.storeField 4 1 (by decide)
    · exact body.storeField 6 1 (by decide)
  rw [h.stores, marked, link.read_store, byte.read_store]
  unfold prologue
  erw [(body.storeField 8 8 (by decide)).read_store, (body.storeField 24 8 (by decide)).read_store,
    (body.storeField 32 8 (by decide)).read_store, (body.storeField 40 8 (by decide)).read_store,
    (body.storeField 48 8 (by decide)).read_store, (body.storeField 56 8 (by decide)).read_store,
    (body.storeField 64 8 (by decide)).read_store]

/-- The actual nested return link selects the continuation corresponding
to the observed signature length. -/
theorem AtInsert.link (h : AtInsert sp n s t) :
    readLE t.mem (t.regs 4) 8 = coreAMD64BuildSignatureScriptBase + continuation n := by
  rw [h.top, h.stores, marked, Scan.read_eight]

/-- The referenced marker is the head of the independently specified
signature encoding for each permitted length. -/
theorem AtInsert.value {bytes : List UInt8} (h : AtInsert sp bytes.length s t)
    (bound : bytes.length ≤ 520) :
    (Script.pushEncoding bytes).head? = some (UInt8.ofBitVec (t.mem (t.regs 2))) := by
  have addr : 8 ≤ (sp + markerOffset bytes.length - (sp - 8)).toNat := by
    have away : DisjointRead (sp - 8) 8 (sp + markerOffset bytes.length) 1 := by
      rw [BitVec.sub_eq_add_neg]
      unfold markerOffset
      split_ifs <;> exact .atOffsets sp (by decide)
    simpa using away 0 (by decide)
  rw [h.args.2.2, h.stores, marked]
  simp only [storeLE, ite_eq_right (Nat.not_lt.mpr addr), BitVec.sub_self]
  by_cases direct : bytes.length < 76
  · simp [Script.pushEncoding, marker, direct, word, BitVec.truncate]
    rfl
  by_cases small : bytes.length ≤ 255
  · simp only [Script.pushEncoding, marker, ite_eq_right direct, ite_eq_left small]
    rfl
  have fits : bytes.length ≤ 65535 := by omega
  simp only [Script.pushEncoding, marker, ite_eq_right direct, ite_eq_right small, ite_eq_left fits]
  rfl

end BtcLean.Impl.ISA.X86.Eval.Signature
