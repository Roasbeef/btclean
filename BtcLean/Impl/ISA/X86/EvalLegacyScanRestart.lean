import BtcLean.Impl.ISA.X86.EvalLegacyScanRegs

/-!
  # Restarting at the beginning of the script

  The length writer returns to a reload of the original pointer.
  The second pass reuses the same local iterator and opcode slots.

  Checked claims:
  * The write pass discards the exhausted iterator and begins
    at the saved pointer with unchanged nonvolatile registers.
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

/-- The caller copies the saved beginning to the live iterator and
enters the second scan with the original reference registers. -/
theorem startWriteScan (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (regs : ScanRegs r sp ptr tx ctx idx false)
    (saved : readLE m (sp + 8) 8 = ptr) (read : UserSpan p.readable (sp + 8) 8)
    (write : UserSpan p.writable (sp + 168) 8) :
    CheckedArrives p ⟨base + 553, r, f, m, fs⟩ (fun t =>
      t.pc = base + scanHead false ∧ t.fsBase = fs ∧ t.mem = storeLE 8 m (sp + 168) ptr ∧
      ScanRegs t.regs sp ptr tx ctx idx false) := by
  obtain ⟨top, bp, it, pos, arg, bx, obj⟩ := regs
  x86_block code
  simp only [top, zeroAdd, saved]
  refine ⟨read, write, ?_⟩
  have a := Eval.mapStore (v := ptr) code ex write
  x86_block a
  exact ⟨(ex.2 617 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    top, bp, it, pos, arg, bx, obj⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
