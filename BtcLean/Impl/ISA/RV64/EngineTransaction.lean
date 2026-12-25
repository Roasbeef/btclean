import BtcLean.Impl.ISA.RV64.EngineTokenizer

/-!
  # Copying the RV64 transaction into the engine

  NewEngine copies the eight words of MsgTx and the selected input
  index. The original transaction must stay live throughout the four
  allocations. The copied input and output slices share their original
  backing arrays.

  Checked claims:
  * The linked transaction stores use every word of the original MsgTx.
  * The index comes from the original argument saved on the stack.
  * The witness program pointer stays nil and the tokenizer stays fresh.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap out model : Memory} {r : Nat → Word}
  {sp vm tx idx : Word}

/-- The caller's entire 64-byte MsgTx is readable, aligned and
protected outside the constructor's frame. -/
def Transaction (p : Permissions) (live : Word → Prop) (sp tx : Word) : Prop :=
  Span p.readable tx 64 ∧ tx.toNat % 8 = 0 ∧ Span live tx 64 ∧ DisjointRead sp 296 tx 64

/-- The eight original transaction words occupy offsets 8 through 71. -/
def txCopy (m heap : Memory) (vm tx : Word) : Memory :=
  ([0, 8, 16, 24, 32, 40, 48, 56] : List Word).foldl (fun mem off =>
    storeLE 8 mem (vm + (8 + off)) (readLE m (tx + off) 8)) heap

private theorem source {off : Word} (src : Transaction p live sp tx)
    (keep : Preserved live sp 296 m heap) (stores : Framed heap out vm 440)
    (sep : DisjointRead vm 440 tx 64) (fits : off.toNat + 8 ≤ 64) :
    readLE out (tx + off) 8 = readLE m (tx + off) 8 := by
  have field : Span live (tx + off) 8 := by simpa using src.2.2.1.field off.toNat 8 fits
  have apart : DisjointRead sp 296 (tx + off) 8 := by
    simpa using src.2.2.2.field off.toNat 8 fits
  exact (stores _ _ (by simpa using sep.field off.toNat 8 fits)).trans (keep _ _ field apart)

/-- The checked loads and stores copy the transaction from the
original caller memory even after the allocations and parser calls. -/
theorem copyTransaction (env : Setup p live sp m) (src : Transaction p live sp tx)
    (engine : Allocated p live sp vm 440) (keep : Preserved live sp 296 m heap)
    (slot : readLE heap (sp + 232) 8 = tx) (top : r 2 = sp) (dst : r 11 = vm + 8) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 1476, r, heap⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 1542 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.mem = txCopy m heap vm tx ∧ t.regs 10 = tx) := by
  have ready := env.after keep
  have mapped := ready.engine.1
  have ex := ready.engine.2.1
  have safe := engine.apart env.engine.2.2.1
  have sep := engine.apart src.2.2.1
  have initial : Framed heap heap vm 440 := fun _ _ _ => rfl
  rv_block mapped
  simp only [top, slot, dst, store64]
  refine ⟨Spend.rvSlot env.read env.aligned (by decide) (by decide) (by decide), ?_⟩
  refine ⟨⟨src.2.1, by simpa using src.1.field 0 8 (by decide)⟩, ?_⟩
  have head : readLE heap tx 8 = readLE m tx 8 := by
    simpa using source (off := 0) src keep initial sep (by decide)
  rw [head]
  iterate 7
    refine ⟨Spend.rvSlot engine.2.1 engine.2.2.1 (by decide) (by decide) (by decide), ?_⟩
    rv_engine_store mapped safe
    rename_i image stores
    simp only [dst, store64, BitVec.add_assoc]
    refine ⟨Spend.rvSlot src.1 src.2.1 (by decide) (by decide) (by decide), ?_⟩
    rw [source src keep stores sep (by decide)]
  refine ⟨Spend.rvSlot engine.2.1 engine.2.2.1 (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, top, rfl, by simp [txCopy], rfl⟩

/-- The constructor reloads the original input index and the engine
pointer from their saved slots and stores the index at offset 72. -/
theorem installIndex (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine heap)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (read : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = sp) (slot : readLE heap (sp + 192) 8 = vm)
    (index : readLE heap (sp + 240) 8 = idx) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 1542, r, heap⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 1550 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = vm ∧ t.mem = storeLE 8 heap (vm + 72) idx ∧ t.regs 10 = r 10 ∧
      t.regs 11 = idx) := by
  rv_block mapped
  simp only [top, slot, index]
  iterate 2 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩

/-- The transaction copy is confined to the engine. -/
theorem txCopy_framed (m heap : Memory) (vm tx : Word) :
    Framed heap (txCopy m heap vm tx) vm 440 := by
  simp only [txCopy, List.foldl_cons, List.foldl_nil]
  iterate 8
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The transaction copy into the machine and the model uses the
same eight words of original memory. -/
theorem EngineBytes.transaction (h : EngineBytes vm model heap) (m : Memory) (tx : Word) :
    EngineBytes vm (txCopy m model vm tx) (txCopy m heap vm tx) := by
  simp only [txCopy, List.foldl_cons, List.foldl_nil]
  iterate 8 apply EngineBytes.store
  exact h

/-- The final engine model includes the transaction and the original
input index. -/
def completed (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt : Word) : Memory :=
  storeLE 8 (txCopy m (tokenModel vm pair script len cap r main alt) vm (r 13))
    (vm + 72) (r 14)

/-- After the copy the selected index and the transaction's two input
slice fields are those supplied by the caller. -/
theorem completed_input (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt : Word) :
    let out := completed m vm pair script len cap r main alt
    readLE out (vm + 72) 8 = r 14 ∧ readLE out (vm + 16) 8 = readLE m (r 13 + 8) 8 ∧
    readLE out (vm + 24) 8 = readLE m (r 13 + 16) 8 := by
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
      (if len = 0 then r 10 else script) (if len = 0 then r 11 else len)
      (if len = 0 then r 12 else cap) := by
  simp (disch := decide) only [Scan.Fresh, completed, txCopy, List.foldl_cons, List.foldl_nil,
    BitVec.add_assoc, DisjointRead.read_field]
  simpa only [Scan.Fresh, BitVec.add_assoc, tokenModel] using
    tokenizer_fresh (stacksModel vm pair len r main alt) vm (if len = 0 then r 10 else script)
      (if len = 0 then r 11 else len) (if len = 0 then r 12 else cap)

end BtcLean.Impl.ISA.RV64.NewEngine
