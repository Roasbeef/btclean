import BtcLean.Impl.ISA.X86.EvalCheckerReturn

/-!
  # The checker's sized delete after public verification

  The copy may already be empty. The checker subtracts its saved
  base from its capacity pointer, so it passes the allocation size
  before shortening to sized delete.

  Checked claims:
  * The checked call uses the vector base and original allocation size.
  * The low result byte and return address survive in the stack frame.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs ptr : Word} {len : Nat}

/-- The caller saves the allocation size, verifier result and return link. -/
def disposeSaves (m : Memory) (sp count value : Word) : Memory :=
  let a := storeLE 8 m (sp + 8) count
  let b := storeLE 1 a (sp + 7) value
  storeLE 8 b (sp - 8) (coreAMD64CheckECDSASignatureBase + 519)

/-- The checker passes the original allocation to sized delete,
retaining the low byte of the verifier's result in its local frame. -/
theorem dispose
    (code : Mapped coreAMD64CheckECDSASignatureBase coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable coreAMD64CheckECDSASignatureBase coreAMD64CheckECDSASignature.size)
    (stack : r 4 = sp) (bp : r 5 = sp + 208)
    (fields : UserSpan p.readable sp 40)
    (first : readLE m (sp + 16#64) 8 = ptr) (nonzero : ptr ≠ 0)
    (limit : readLE m (sp + 32#64) 8 = ptr + word len)
    (w : UserSpan p.writable sp 16) (link : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨coreAMD64CheckECDSASignatureBase + 432, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64SizedDeleteBase ∧ t.fsBase = fs ∧
      t.mem = disposeSaves m sp (word len) (r 0) ∧
      t.regs 4 = sp - 8 ∧ t.regs 5 = sp + 208 ∧ t.regs 7 = ptr ∧ t.regs 6 = word len) := by
  x86_block code
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  rw [first, limit,
    show ptr + word len - ptr = word len by rw [BitVec.add_comm, BitVec.add_sub_cancel]]
  refine ⟨Spend.xSlot fields (by decide), Spend.xSlot fields (by decide),
    Spend.xSlot w (by decide), ?_⟩
  have wa : UserSpan p.writable (sp + 8) 8 := Spend.xSlot w (by decide)
  have a := code.afterStore 8 (word len) (Payload.textAway wa ex)
  x86_block a
  rw [ite_eq_left (by simp only [BitVec.ofNat_eq_ofNat, Bool.not_eq_eq_eq_not,
    Bool.not_true, beq_eq_false_iff_ne, ne_eq]; exact nonzero)]
  x86_block a
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot fields (by decide), Spend.xSlot w (by decide), ?_⟩
  have wb : UserSpan p.writable (sp + 7) 1 := Spend.xSlot w (by decide)
  have b := a.afterStore 1 (r 0) (Payload.textAway wb ex)
  x86_block b
  simp only [stack]
  exact ⟨link, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, bp, rfl, Scan.read_eight ..⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
