import BtcLean.Impl.ISA.X86.EvalLegacyModeOutputChoice
import BtcLean.Impl.ISA.X86.EvalRowWriterSave

/-!
  # Building the local blank output

  The marker is separate from both overlapping vector clears.
  Its zero byte count selects inline storage in the output helper.

  Checked claims:
  * The checked writes produce the blank amount and the zero marker.
  * The actual linked writer receives minus one and the inline object.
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

open BtcLean.Script.Sighash (isNone isSingle)

/-- The local substitute includes an all-ones amount and a cleared
inline script with a zero marker. -/
def blankObject (m : Memory) (sp : Word) : Memory :=
  let a := storeLE 8 (storeLE 8 m (sp + 520) 0) (sp + 528) 0
  let b := storeLE 4 a (sp + 548) 0
  let c := storeLE 8 b (sp + 512) (-1)
  storeLE 8 (storeLE 8 c (sp + 532) 0) (sp + 540) 0

/-- The checked substitution initializes the local object, loads the
amount and script arguments and calls the original serializer. -/
theorem blankOutputCall (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (write : UserSpan p.writable sp 552)
    (link : UserSpan p.writable (sp - 8) 8) (target : (base + -9696).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 1965, r, f, m, fs⟩ (fun t =>
      t.pc = base + -9696 ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 (blankObject m sp) (sp - 8) (base + 2031) ∧ t.regs 4 = sp - 8 ∧
      t.regs 7 = r 13 ∧ t.regs 6 = -1 ∧ t.regs 2 = sp + 520 ∧
      t.regs 3 = r 3 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [top, zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have lo := code.afterStore 8 0 (safe.storeField 520 8 (by decide))
  have hi := lo.afterStore 8 0 (safe.storeField 528 8 (by decide))
  x86_block hi
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have tag := hi.afterStore 4 0 (safe.storeField 548 4 (by decide))
  x86_block tag
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have row := tag.afterStore 8 (-1) (safe.storeField 512 8 (by decide))
  x86_block row
  simp only [top, zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have a := row.afterStore 8 0 (safe.storeField 532 8 (by decide))
  have b := a.afterStore 8 0 (safe.storeField 540 8 (by decide))
  x86_block b
  simp only [top]
  exact ⟨link, target, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
