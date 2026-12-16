import BtcLean.Impl.ISA.X86.EvalLegacyScanRegs

/-!
  # Beginning the selected script's counting pass

  The inline size test chooses the local data pointer. The caller
  records the original pointer and writer before the first read.

  Checked claims:
  * The counting pass starts at byte zero with separator count zero
    and the same transaction and index.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

variable {ptr tx ctx idx : Word} {n : Nat} {counting : Bool}

/-- The count setup records the source, writer and initial iterator. -/
def scanSetup (m : Memory) (sp ptr ctx : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 8) ptr) (sp + 56) ctx) (sp + 168) ptr

/-- The inline script takes the linked counting pass and leaves the
initial cursor and both reference addresses ready for the reader. -/
theorem startCountScan (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (script : r 3 = ptr) (writer : r 13 = ctx)
    (len : n = 4 ∨ n = 25) (size : readLE m (ptr + 28) 4 = word n)
    (obj : UserSpan p.readable (ptr + 28) 4) (read : UserSpan p.readable (sp + 8) 8)
    (write : UserSpan p.writable sp 176) :
    CheckedArrives p ⟨base + 397, r, f, m, fs⟩ (fun t =>
      t.pc = base + scanHead true ∧ t.fsBase = fs ∧ t.mem = scanSetup m sp ptr ctx ∧
      ScanRegs t.regs sp ptr (r 15) ctx (r 14) true ∧ t.regs 0 = word n) := by
  x86_block code
  simp only [script, zeroAdd, size, (scriptWord len).1]
  refine ⟨obj, ?_⟩
  simp only [scriptSmall len, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block code
  simp only [script, top, zeroAdd]
  have save : UserSpan p.writable (sp + 8) 8 := Spend.xSlot write (by decide)
  refine ⟨save, ?_⟩
  have a := Eval.mapStore (v := ptr) code ex save
  x86_block a
  simp only [top, writer, zeroAdd, Scan.read_eight]
  have spill : UserSpan p.writable (sp + 56) 8 := Spend.xSlot write (by decide)
  refine ⟨read, spill, ?_⟩
  have b := Eval.mapStore (v := ctx) a ex spill
  x86_block b
  simp only [top, script, zeroAdd]
  have slot : UserSpan p.writable (sp + 168) 8 := Spend.xSlot write (by decide)
  refine ⟨slot, ?_⟩
  have c := Eval.mapStore (v := ptr) b ex slot
  x86_block c
  exact ⟨(ex.2 484 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    ⟨top, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
