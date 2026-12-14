import BtcLean.Impl.ISA.X86.EvalCheckSigTransfer

/-!
  # The writes at the x86-64 signature builder call

  The 25 byte stores occur after the inline size write and before the
  blank object and nested link. Retaining these three stages separately
  makes both script headers and every earlier spill available.

  Checked claims:
  * The blank object and nested link are the only final writes.
  * All 25 copied bytes survive these last stores.
-/

namespace BtcLean.Impl.ISA.X86.Eval.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array checker err slot guard : Word} {s t : State}

open Scan (Framed)

variable {a : Word} {n : Nat}

/-- The blank CScript touches only its own 32 bytes. -/
theorem blankFrame (m : Memory) (sp : Word) : Framed m (blank m sp) (sp + 80) 32 := by
  have addr (i : Word) : sp + 80 + i = sp + (80 + i) := BitVec.add_assoc _ _ _
  intro a n gap
  have w0 : DisjointRead (sp + 80) 8 a n := fun i hi => le_trans (by decide) (gap i hi)
  have w1 : DisjointRead (sp + 88) 8 a n := by
    have field := gap.storeField 8 8 (by decide)
    rw [addr] at field
    exact field
  have w2 : DisjointRead (sp + 96) 8 a n := by
    have field := gap.storeField 16 8 (by decide)
    rw [addr] at field
    exact field
  have w3 : DisjointRead (sp + 104) 8 a n := by
    have field := gap.storeField 24 8 (by decide)
    rw [addr] at field
    exact field
  rw [blank, w3.read_store, w2.read_store, w1.read_store, w0.read_store]

/-- The new call leaves all reads disjoint from the destination and
the return link unchanged. -/
theorem builderRead (m : Memory)
    (link : DisjointRead (sp - 8) 8 a n) (dest : DisjointRead (sp + 80) 32 a n) :
    readLE (atBuilder m sp) a n = readLE m a n := by
  rw [atBuilder, link.read_store, blankFrame _ _ _ _ dest]

/-- The copied scriptCode bytes remain in place at the nested entry. -/
theorem BuilderAt.bytes (h : BuilderAt sp data s t) (i : Nat) (lt : i < 25) :
    t.mem (sp + 48 + word i) = s.mem (data + word i) := by
  obtain ⟨heap, _, bytes, store⟩ := h.stores
  rw [store, ← bytes i lt]
  have link : DisjointRead (sp - 8) 8 (sp + 48) 25 := by
    rw [BitVec.sub_eq_add_neg]
    exact .atOffsets sp (by decide)
  have obj : DisjointRead (sp + 80) 32 (sp + 48) 25 := .atOffsets sp (by decide)
  have eq := builderRead heap (link.field i 1 lt) (obj.field i 1 lt)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Eval.CheckSig
