import BtcLean.Impl.ISA.X86.EngineTokenizer
import BtcLean.Impl.ISA.RV64.EngineTransaction

/-!
  # Copying the x86-64 transaction into the engine

  Four vector loads and stores transfer the eight words of MsgTx.
  The original transaction stays live through both parser calls and
  all four successful allocations.

  Checked claims:
  * The linked vector stores copy the original transaction.
  * The index comes from the original argument saved on the stack.
  * The witness program pointer stays nil and the tokenizer stays fresh.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (txCopy tokenizer tokenFields stackStores assigned)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap out : Memory} {r : Nat → Word}
  {sp vm tx idx fs : Word} {f : Flags}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x
private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The caller's entire 64-byte MsgTx is readable and protected
outside the constructor's frame. -/
def Transaction (p : Permissions) (live : Word → Prop) (sp tx : Word) : Prop :=
  UserSpan p.readable tx 64 ∧ Span live tx 64 ∧ DisjointRead sp 296 tx 64

private theorem source {off : Word} (src : Transaction p live sp tx)
    (keep : Preserved live sp 296 m heap) (stores : Framed heap out vm 440)
    (sep : DisjointRead vm 440 tx 64) (fits : off.toNat + 8 ≤ 64) :
    readLE out (tx + off) 8 = readLE m (tx + off) 8 := by
  have field : Span live (tx + off) 8 := by simpa using src.2.1.field off.toNat 8 fits
  have apart : DisjointRead sp 296 (tx + off) 8 := by
    simpa using src.2.2.field off.toNat 8 fits
  exact (stores _ _ (by simpa using sep.field off.toNat 8 fits)).trans (keep _ _ field apart)

/-- The checked loads and stores copy the transaction from the
original caller memory even after the allocations and parser calls. -/
theorem copyTransaction (env : Setup p live sp m) (src : Transaction p live sp tx)
    (engine : Allocated p live sp vm 440) (keep : Preserved live sp 296 m heap)
    (slot : readLE heap (sp + 248#64) 8 = tx) (top : r 4 = sp + 8)
    (dst : r 2 = vm + 8) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 2005, r, f, heap, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 2051 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 3 = r 3 ∧ t.mem = txCopy m heap vm tx) := by
  have ready := env.after keep
  have mapped := ready.engine.1
  have ex := ready.engine.2.1
  have safe := engine.apart env.engine.2.2.1
  have sep := engine.apart src.2.1
  have write : UserSpan p.writable vm 440 := engine.2.1
  have initial : Framed heap heap vm 440 := fun _ _ _ => rfl
  x86_block mapped
  simp only [zeroAdd, addZero, top, dst, BitVec.add_assoc, BitVec.reduceAdd, slot]
  refine ⟨Spend.xSlot env.read (by decide), ?_⟩
  refine ⟨by simpa using src.1.field 0 16 (by decide), Spend.xSlot write (by decide), ?_⟩
  have head : readLE heap tx 8 = readLE m tx 8 := by
    simpa using source (off := 0) src keep initial sep (by decide)
  rw [head, source src keep initial sep (by decide)]
  iterate 3
    apply continueWrite mapped safe
    · exact Framed.write (by decide) (Framed.write (by decide) (by assumption))
    intro image stores
    x86_block image
    simp only [zeroAdd, dst, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.xSlot src.1 (by decide), Spend.xSlot write (by decide), ?_⟩
    rw [source src keep stores sep (by decide), source src keep stores sep (by decide)]
  refine ⟨?_, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, by simp [txCopy]⟩
  dsimp only
  decide

/-- The linked index store uses the unscaled argument from the
original caller's frame. -/
theorem installIndex (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine heap)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (read : UserSpan p.readable sp 296) (write : UserSpan p.writable vm 440)
    (top : r 4 = sp + 8) (ptr : r 3 = vm)
    (index : readLE heap (sp + 256#64) 8 = idx) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 2051, r, f, heap, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 2063 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 3 = vm ∧ t.mem = storeLE 8 heap (vm + 72) idx) := by
  x86_block mapped
  simp only [zeroAdd, top, ptr, BitVec.add_assoc, BitVec.reduceAdd, index]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_, _, .refl,
    rfl, top, rfl, rfl, rfl, rfl, rfl, ptr, rfl⟩
  dsimp only
  decide

/-- The final engine model includes the transaction and the original
input index. -/
def completed (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt : Word) : Memory :=
  storeLE 8 (txCopy m (tokenModel vm pair script len cap r main alt) vm (r 7))
    (vm + 72) (r 6)

/-- After the copy the selected index and the transaction's two input
slice fields are those supplied by the caller. -/
theorem completed_input (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt : Word) :
    let out := completed m vm pair script len cap r main alt
    readLE out (vm + 72) 8 = r 6 ∧ readLE out (vm + 16) 8 = readLE m (r 7 + 8) 8 ∧
    readLE out (vm + 24) 8 = readLE m (r 7 + 16) 8 := by
  simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil,
    BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, DisjointRead.read_field, Scan.read_eight]
  trivial

/-- No initialization store on this path changes the zero witness
program pointer, so the constructor skips previous-output collection. -/
theorem completed_noWitness (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt : Word) :
    readLE (completed m vm pair script len cap r main alt) (vm + 392) 8 = 0 := by
  simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil,
    tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores, scriptsModel,
    DisjointRead.read_field]
  unfold assigned
  split <;> simp (disch := decide) only [fields, DisjointRead.read_field]
  all_goals simp [readLE]

/-- The transaction copy and input index store leave the selected
tokenizer fresh in the final model. -/
theorem completed_fresh (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt : Word) :
    Scan.Fresh (completed m vm pair script len cap r main alt) (vm + 176)
      (if len = 0 then r 0 else script) (if len = 0 then r 3 else len)
      (if len = 0 then r 1 else cap) := by
  simp (disch := decide) only [Scan.Fresh, completed, txCopy, List.foldl_cons, List.foldl_nil,
    BitVec.add_assoc, DisjointRead.read_field]
  simpa only [Scan.Fresh, BitVec.add_assoc] using tokenModel_fresh vm pair script len cap r main alt

end BtcLean.Impl.ISA.X86.NewEngine
