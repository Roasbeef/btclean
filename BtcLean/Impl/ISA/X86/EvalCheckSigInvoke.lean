import BtcLean.Impl.ISA.X86.EvalCheckSigPrepare

/-!
  # The linked x86-64 EvalChecksig call

  The first push supplied the result address. The remaining instructions
  read the error pointer, signature version, script start and checker.

  Checked claims:
  * All four stack arguments precede the +13704 return address.
  * The checked call reaches the independently pinned EvalChecksig entry.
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

/-- The base signature version occupies a 32-bit field and is pushed zero-extended. -/
def versionWord (m : Memory) (sp : Word) :=
  ((readLE m (sp + 168#64) 4).truncate 32).zeroExtend 64

/-- The stack after pushing the last three words and the return link. -/
def called (m : Memory) (sp : Word) : Memory :=
  let first := storeLE 8 m (sp - 16) (readLE m (sp + 152#64) 8)
  let second := storeLE 8 first (sp - 24) (versionWord m sp)
  let third := storeLE 8 second (sp - 32) (readLE m (sp + 72#64) 8)
  storeLE 8 third (sp - 40) (coreAMD64EvalScriptBase + 13704)

/-- The final pushes and the linked call pass both vectors, the script
range and the caller's original checker, version and error destination. -/
theorem invoke (code : Mapped base callCode m)
    (site : base = coreAMD64EvalScriptBase + 13627)
    (ex : UserSpan p.executable base callCode.size)
    (bp : r 5 = sp + 1840) (top : r 4 = sp - 8)
    (access : UserSpan p.readable sp 1848)
    (save : UserSpan p.writable (sp - 40) 40) :
    CheckedArrives p ⟨base + 46, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64EvalCheckSigBase ∧ t.mem = called m sp ∧ t.fsBase = fs ∧
      t.regs 4 = sp - 40 ∧ t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧
      t.regs 7 = r 7 ∧ t.regs 6 = r 6 ∧ t.regs 9 = r 9 ∧ t.regs 8 = r 8 ∧
      t.regs 1 = r 1 ∧ t.regs 2 = readLE m (sp + 88#64) 8) := by
  have w1 : UserSpan p.writable (sp - 16) 8 := by
    simpa only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
      using save.field 24 8 (by decide)
  have w2 : UserSpan p.writable (sp - 24) 8 := by
    simpa only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
      using save.field 16 8 (by decide)
  have w3 : UserSpan p.writable (sp - 32) 8 := by
    simpa only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
      using save.field 8 8 (by decide)
  have w4 : UserSpan p.writable (sp - 40) 8 := by simpa using save.field 0 8 (by decide)
  have cut (a : Word) : sp - a - 8 = sp - (a + 8) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.neg_add]
  x86_block code
  simp only [bp, top, cut, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ⟨Spend.xSlot access (by decide), w1⟩, ?_⟩
  have c1 := code.afterStore 8 (readLE m (sp + 152#64) 8) (Payload.textAway w1 ex)
  x86_block c1
  simp only [bp, cut, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), w2, ?_⟩
  have c2 := c1.afterStore 8 (versionWord m sp) (Payload.textAway w2 ex)
  x86_block c2
  simp only [bp, cut, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨⟨Spend.xSlot access (by decide), w3⟩, ?_⟩
  have a : DisjointRead (sp - 16) 8 (sp + 88#64) 8 := by
    rw [BitVec.sub_eq_add_neg]
    exact .atOffsets sp (by decide)
  have b : DisjointRead (sp - 16) 8 (sp + 72#64) 8 := by
    rw [BitVec.sub_eq_add_neg]
    exact .atOffsets sp (by decide)
  have c : DisjointRead (sp - 24) 8 (sp + 72#64) 8 := by
    rw [BitVec.sub_eq_add_neg]
    exact .atOffsets sp (by decide)
  rw [a.read_store, c.read_store, b.read_store]
  have c3 := c2.afterStore 8 (readLE m (sp + 72#64) 8) (Payload.textAway w3 ex)
  x86_block c3
  rw [cut]
  subst base
  exact ⟨w4, show coreAMD64EvalCheckSigBase.toNat < 2 ^ 47 from by decide, _, .refl,
    rfl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.CheckSig
