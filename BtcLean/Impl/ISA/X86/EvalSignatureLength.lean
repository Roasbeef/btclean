import BtcLean.Impl.ISA.X86.EvalSignatureWide

/-!
  # The linked two-byte signature length store

  After the empty shift the builder increments the count by two.
  The low 16 bits of the signature length supply the little-endian
  bytes immediately after the PUSHDATA2 marker.

  Checked claims:
  * The count becomes three and the measured length fills bytes one and two.
  * The checked branch rejoins the payload code at +90.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n : Nat}

/-- The direct script gains the byte count and the two length bytes. -/
def withLength (m : Memory) (script : Word) (n : Nat) : Memory :=
  storeLE 2 (storeLE 4 m (script + 28) 3) (script + 1) (word n)

/-- The two linked stores reach the common payload code with the
script, input vector and stack registers retained. -/
theorem wideStore
    (code : Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript m)
    (ex : UserSpan p.executable coreAMD64BuildSignatureScriptBase
      coreAMD64BuildSignatureScript.size)
    (dst : r 3 = script) (pos : r 12 = script + 1) (len : r 13 = word n)
    (size : readLE m (script + 28) 4 = 1)
    (read : UserSpan p.readable (script + 28) 4)
    (write : UserSpan p.writable script 32) :
    CheckedArrives p ⟨coreAMD64BuildSignatureScriptBase + 677, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64BuildSignatureScriptBase + 90 ∧ t.fsBase = fs ∧
      t.mem = withLength m script n ∧
      t.regs 4 = r 4 ∧ t.regs 3 = script ∧ t.regs 5 = r 5) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [dst, zeroAdd, size]
  refine ⟨⟨read, Spend.xSlot write (by decide)⟩, ?_⟩
  have count := code.afterStore 4 3 (safe.storeField 28 4 (by decide))
  x86_block count
  simp only [pos, len, zeroAdd, addZero]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have field := count.afterStore 2 (word n) (safe.storeField 1 2 (by decide))
  x86_block field
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, dst, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Signature
