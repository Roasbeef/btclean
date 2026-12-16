import BtcLean.Impl.ISA.X86.EvalLegacyOne

/-!
  # Executing the x86-64 missing-output result block

  Both vector loads precede both stores. Each sixteen-byte read is
  checked against the pinned constant. Each write is checked against
  the result buffer obtained from the saved pointer at offset 48.

  Checked claims:
  * The four checked memory transfers write all 32 result bytes.
  * The linked jump reaches the common guard check at +1107.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

variable {out : Word}

/-- The linked result block copies both halves of the mapped integer
one to the saved destination and jumps to the guard comparison. -/
theorem constant
    (code : Mapped coreAMD64SignatureHashBase coreAMD64SignatureHash m)
    (ex : UserSpan p.executable coreAMD64SignatureHashBase coreAMD64SignatureHash.size)
    (top : r 4 = sp) (slot : UserSpan p.readable (sp + 48) 8)
    (dest : readLE m (sp + 48) 8 = out)
    (image : Mapped coreAMD64LegacyOneBase coreAMD64LegacyOne m)
    (read : UserSpan p.readable coreAMD64LegacyOneBase 32)
    (write : UserSpan p.writable out 32) :
    CheckedArrives p ⟨coreAMD64SignatureHashBase + 2143, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64SignatureHashBase + 1107 ∧ t.fsBase = fs ∧
      t.mem = oneStore m out ∧ t.regs 4 = sp) := by
  have low : UserSpan p.readable coreAMD64LegacyOneBase 16 := by
    simpa using read.field 0 16 (by decide)
  have left : UserSpan p.writable out 16 := by simpa using write.field 0 16 (by decide)
  obtain ⟨w0, w1, w2, w3⟩ := oneWords image
  x86_block code
  simp only [top, zeroAdd, addZero, dest, BitVec.reduceAdd]
  refine ⟨slot, low, read.field 16 16 (by decide), left, ?_⟩
  erw [w0, w1, w2, w3]
  have first : UserSpan p.writable out 8 := by simpa using write.field 0 8 (by decide)
  have a := Eval.mapStore (v := 1) code ex first
  have b := Eval.mapStore (v := 0) a ex (write.field 8 8 (by decide))
  x86_block b
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨write.field 16 16 (by decide), ?_⟩
  have c := Eval.mapStore (v := 0) b ex (write.field 16 8 (by decide))
  have d := Eval.mapStore (v := 0) c ex (write.field 24 8 (by decide))
  x86_block d
  exact ⟨(ex.2 1107 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, top⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
