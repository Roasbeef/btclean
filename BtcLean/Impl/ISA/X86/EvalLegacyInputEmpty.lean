import BtcLean.Impl.ISA.X86.EvalLegacyInputChoice

/-!
  # The zero-length script call for a different input

  Two aligned stores clear the temporary script object before
  the call writes the empty byte count to the signing receiver.

  Checked claims:
  * The original cursor stays in R14, RSI is zero and the caller
    saves a return to the inline-size test.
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

/-- The two vector stores cover 32 bytes, including the size at offset 540. -/
def emptyScriptFrame (m : Memory) (sp base : Word) : Memory :=
  let a := storeLE 8 m (sp + 512) 0
  let b := storeLE 8 a (sp + 520) 0
  let c := storeLE 8 b (sp + 528) 0
  let d := storeLE 8 c (sp + 536) 0
  storeLE 8 d (sp - 8) (base + 750)

/-- The unselected arm calls WriteCompactSize on zero with the same
writer, index and transaction and with the local script cleared. -/
theorem emptyScriptCall (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (write : UserSpan p.writable sp 544)
    (aligned : (sp + 512).toNat % 16 = 0) (next : (sp + 528).toNat % 16 = 0)
    (link : UserSpan p.writable (sp - 8) 8) (user : (base + -6447504).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 720, r, f, m, fs⟩ (fun t =>
      t.pc = base + -6447504 ∧ t.fsBase = fs ∧ t.mem = emptyScriptFrame m sp base ∧
      t.regs 4 = sp - 8 ∧ t.regs 15 = r 15 ∧ t.regs 14 = r 14 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 13 ∧ t.regs 7 = r 13 ∧ t.regs 6 = 0) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [top, zeroAdd, aligned, true_and, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have a := (code.afterStore 8 0 (safe.storeField 512 8 (by decide))).afterStore 8 0
    (safe.storeField 520 8 (by decide))
  x86_block a
  simp only [top, zeroAdd, next, true_and, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have b := (a.afterStore 8 0 (safe.storeField 528 8 (by decide))).afterStore 8 0
    (safe.storeField 536 8 (by decide))
  x86_block b
  simp only [top, BitVec.reduceAdd]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
