import BtcLean.Impl.ISA.X86.CheckerInstructions
import BtcLean.Impl.ISA.X86.EvalCheckerShape

/-!
  # Passing the checker fields to SignatureHash on x86-64

  Base mode passes the amount by reference. The checker reads the
  transaction, input index and cache pointer from the object in RBX.
  Two stack arguments precede the link written by CALL.

  Checked claims:
  * The call enters SignatureHash and saves +393 as its return address.
  * The call passes the observed fields, hash type and script code.
  * The stack contains the link, version zero and original cache word.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs obj : Word}

/-- The three consecutive pushes record the cache pointer, version
and return address below the checker's local frame. -/
def hashSaves (m : Memory) (sp cache : Word) : Memory :=
  let a := storeLE 8 m (sp - 8) cache
  let b := storeLE 8 a (sp - 8 - 8) 0
  storeLE 8 b (sp - 8 - 8 - 8) (coreAMD64CheckECDSASignatureBase + 393)

/-- The callee can read the return address and both arguments at
offsets zero, eight and sixteen from its incoming stack pointer. -/
theorem hashSaves_read (m : Memory) (sp cache : Word) :
    let top := sp - 8 - 8 - 8
    let saved := hashSaves m sp cache
    readLE saved top 8 = coreAMD64CheckECDSASignatureBase + 393 ∧
    readLE saved (top + 8) 8 = 0 ∧ readLE saved (top + 16) 8 = cache := by
  simp only [hashSaves, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Btcd.RiscV.readLE_store64 .., ?_, ?_⟩
  · rw [(DisjointRead.atOffsets sp (by decide)).read_store]
    exact Btcd.RiscV.readLE_store64 ..
  · rw [(DisjointRead.atOffsets sp (by decide)).read_store,
      (DisjointRead.atOffsets sp (by decide)).read_store]
    exact Btcd.RiscV.readLE_store64 ..

/-- The base branch enters SignatureHash with the checker transaction,
input index and amount reference. The saved script, hash type, signature
header and result buffer retain their measured locations. -/
theorem hashCall
    (code : Mapped coreAMD64CheckECDSASignatureBase coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable coreAMD64CheckECDSASignatureBase coreAMD64CheckECDSASignature.size)
    (stack : r 4 = sp) (bp : r 5 = sp + 208) (checker : r 3 = obj) (ver : r 13 = 0)
    (fields : UserSpan p.readable obj 40)
    (w1 : UserSpan p.writable (sp - 8) 8)
    (w2 : UserSpan p.writable (sp - 8 - 8) 8)
    (w3 : UserSpan p.writable (sp - 8 - 8 - 8) 8) :
    CheckedArrives p ⟨coreAMD64CheckECDSASignatureBase + 349, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64SignatureHashBase ∧ t.fsBase = fs ∧
      t.mem = hashSaves m sp (readLE m (obj + 32) 8) ∧
      t.regs 4 = sp - 8 - 8 - 8 ∧ t.regs 5 = sp + 208 ∧ t.regs 3 = obj ∧
      t.regs 7 = sp + 48 ∧ t.regs 6 = r 14 ∧ t.regs 2 = readLE m (obj + 8) 8 ∧
      t.regs 1 = resize false (readLE m (obj + 20) 4) ∧ t.regs 8 = r 8 ∧
      t.regs 9 = obj + 24 ∧ t.regs 12 = sp + 48 ∧ t.regs 13 = sp + 16 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  x86_block code
  simp only [checker, stack, zeroAdd]
  refine ⟨Spend.xSlot fields (by decide), Spend.xSlot fields (by decide),
    ⟨Spend.xSlot fields (by decide), w1⟩, ?_⟩
  have a := code.afterStore 8 (readLE m (obj + 32) 8) (Payload.textAway w1 ex)
  x86_block a
  simp only [ver, checker, zeroAdd]
  refine ⟨w2, ?_⟩
  have b := a.afterStore 8 0 (Payload.textAway w2 ex)
  x86_block b
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨w3, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, bp, checker,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
