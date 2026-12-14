import BtcLean.Impl.ISA.X86.EvalEqualLocate
import BtcLean.Impl.ISA.X86.EvalPayloadInputs
import BtcLean.Impl.ISA.CoreSignatureImages

/-!
  # The x86-64 CHECKSIG depth test

  The signature and public key occupy the first two slots. The handler
  saves the occupied end, measures the two headers and checks for
  underflow before it constructs the EvalChecksig arguments.

  Checked claims:
  * The linked test accepts two occupied slots and reaches +13627.
  * The saved end is the only write before this branch.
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

private def first := isa_region coreAMD64EvalScript 3420 68

/-- The CHECKSIG handler starts by testing for two input items. -/
def bounds := first.val

/-- The bounds test is the complete linked block up to the branch at +3482. -/
theorem bounds_eq : bounds = region coreAMD64EvalScript 3420 68 := first.property

/-- The two occupied slots pass both size checks and the interpreter
saves their end pointer in the frame at offset 56. -/
theorem locate (code : Mapped base bounds m)
    (ex : UserSpan p.executable base bounds.size)
    (bp : r 5 = sp + 1840) (access : UserSpan p.readable sp 1848)
    (save : UserSpan p.writable (sp + 56) 8)
    (obj : readLE m (sp + 160#64) 8 = stack)
    (read : UserSpan p.readable stack 24)
    (head : Output.Header m stack array (array + 48) (array + 96))
    (target : (base + 10207).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 10207 ∧ t.mem = storeLE 8 m (sp + 56) (array + 48) ∧
      t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧
      t.regs 1 = array ∧ t.regs 0 = 48) := by
  x86_block code
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, obj, addZero]
  have slot : UserSpan p.readable stack 8 := by simpa using read.field 0 8 (by decide)
  refine ⟨Spend.xSlot access (by decide), slot, Spend.xSlot read (by decide), save, ?_⟩
  have depth : array + 48 - array = 48 := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [head.1, head.2.1]
  have mapped := code.afterStore 8 (array + 48) (Payload.textAway save ex)
  x86_block mapped
  rw [depth, ite_eq_right (by decide)]
  x86_block mapped
  exact ⟨target, _, .refl, rfl, rfl, rfl, rfl, bp, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.CheckSig
