import BtcLean.Impl.ISA.X86.EvalCheckSigStart

/-!
  # The x86-64 arguments to EvalChecksig

  This caller selects the two live vector headers, initializes the
  Boolean output and passes its address as the final stack argument.

  Checked claims:
  * The linked call setup reads flags, execution data and script end
    from the frame and passes the signature before the public key.
  * Only the Boolean and its argument slot have changed by +13673.
-/

namespace BtcLean.Impl.ISA.X86.Eval.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {array left right fn : Word}

private def setup := isa_region coreAMD64EvalScript 13627 77

/-- The argument setup and linked EvalChecksig call. -/
def callCode := setup.val

/-- The call setup takes 77 bytes, ending just past the call. -/
theorem call_eq : callCode = region coreAMD64EvalScript 13627 77 := setup.property

/-- The first stack argument to be pushed is the Boolean output address. -/
def prepared (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (storeLE 1 m (sp + 178) 1) (sp - 8) (sp + 178)

/-- The checked instructions select the first two headers and push the
initialized output address. All frame inputs are read before this push. -/
theorem prepare (code : Mapped base callCode m)
    (ex : UserSpan p.executable base callCode.size)
    (bp : r 5 = sp + 1840) (top : r 4 = sp)
    (start : r 1 = array) (size : r 0 = 48)
    (access : UserSpan p.readable sp 1848)
    (write : UserSpan p.writable (sp + 178) 1) (save : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 46 ∧ t.mem = prepared m sp ∧ t.fsBase = fs ∧
      t.regs 4 = sp - 8 ∧ t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧
      t.regs 7 = array ∧ t.regs 6 = array + 24 ∧
      t.regs 9 = ((readLE m (sp + 104#64) 4).truncate 32).zeroExtend 64 ∧
      t.regs 8 = readLE m (sp + 80#64) 8 ∧ t.regs 1 = readLE m (sp + 144#64) 8) := by
  x86_block code
  simp only [bp, start, size, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨write, ?_⟩
  have mapped := code.afterStore 1 1 (Payload.textAway write ex)
  x86_block mapped
  simp only [bp, top, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  iterate 3 refine ⟨Spend.xSlot access (by decide), ?_⟩
  have flags : DisjointRead (sp + 178) 1 (sp + 104#64) 4 := .atOffsets sp (by decide)
  have data : DisjointRead (sp + 178) 1 (sp + 80#64) 8 := .atOffsets sp (by decide)
  have last : DisjointRead (sp + 178) 1 (sp + 144#64) 8 := .atOffsets sp (by decide)
  rw [flags.read_store, data.read_store, last.read_store]
  exact ⟨save, (ex.2 46 (by decide)).1, _, .refl,
    rfl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.CheckSig
