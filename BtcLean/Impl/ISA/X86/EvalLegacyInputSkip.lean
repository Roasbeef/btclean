import BtcLean.Impl.ISA.X86.EvalLegacyInputChoice

/-!
  # Following the empty script to the original sequence

  A zero size keeps the temporary inline and skips the data call.
  Method one then preserves this input's original sequence.

  Checked claims:
  * A zero-sized local and the saved mode lead to the original
    sequence with unchanged memory, index and receiver.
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

/-- The zero-sized script path omits payload and release calls and
selects the original sequence for method one. -/
theorem skipScript (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (len : readLE m (sp + 540) 4 = 0)
    (all : (readLE m (sp + 40) 4).truncate 32 = 0xffffffff)
    (read : UserSpan p.readable sp 544) :
    CheckedArrives p ⟨base + 750, r, f, m, fs⟩ (fun t =>
      t.pc = base + 903 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 4 = sp ∧
      t.regs 15 = r 15 ∧ t.regs 14 = r 14 ∧ t.regs 3 = r 3 ∧ t.regs 13 = r 13) := by
  x86_block code
  simp only [top, zeroAdd, len]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  split_ifs with tiny
  case neg => exact (tiny (by decide)).elim
  x86_block code
  x86_block code
  simp only [top, zeroAdd, all]
  exact ⟨Spend.xSlot read (by decide), (ex.2 903 (by decide +kernel)).1, _,
    .refl, rfl, rfl, rfl, top, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
