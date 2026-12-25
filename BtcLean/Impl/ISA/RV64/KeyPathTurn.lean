import BtcLean.Impl.ISA.RV64.KeyPathRun
import BtcLean.Impl.ISA.RV64.ProgramPassed
import BtcLean.Impl.ISA.RV64.ProgramServed
import BtcLean.Impl.ISA.RV64.ScriptHashLock

/-!
  # From the end of a Taproot locking script to the verdict on RV64

  Step checks the top item, calls verifyWitnessProgram, and gets the verdict of
  the key spend. The premises hold at the return from the locking script.

  Checked claims:
  * Every run reaches the return address of the call in Step.
  * The error is nil exactly if checkSchnorrSignature of Script accepts the
    signature under the key.
  * The engine names the third script, and the words of Step's frame that its
    callers read are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.SavedStack (front)
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner inner)
open BtcLean.Impl.ISA.RV64.Taproot (BuildTools KeySpend spend)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify checkedRun witnessCall upper upperFrame
  upperOwned)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {a : StackArea}
  {g vm wit main buf icap : Word} {depth e fee most : Nat} {m heap : Memory} {r : Nat → Word}
  {ctx : SpendContext} {witness : List (List UInt8)} {key sig : List UInt8}

/-- The inputs and the header of the transaction inside the engine. -/
def Head (I : Word → Prop) (vm x : Word) : Prop := I x ∨ Inner (vm + 8) 64 x

/-- Step has the verdict of the key spend. -/
structure KeyTurned (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word) (I : Word → Prop)
    (vm o : Word) (cost : Nat) (ok : Prop) (m : Memory) (t : State) : Prop where
  /-- Step tests the returned error. -/
  pc : t.pc = btcdRV64EngineStepBase + 768
  /-- The stack pointer. -/
  stack : t.regs 2 = a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- The error is nil exactly if the signature is valid. -/
  verdict : t.regs 10 = 0 ↔ ok
  /-- The frame of Step, with its inputs unchanged. -/
  frame : GoFrame p H a g I m t.mem
  /-- The heap that was spent. -/
  grown : H.Grown cost m t.mem
  /-- The engine names the third script, and it has two scripts. -/
  index : readLE t.mem (vm + 152) 8 = 2 ∧ readLE t.mem (vm + 136) 8 = 2
  /-- The Taproot data can be read. It lies outside the engine and outside the
  slot that the last check uses. -/
  object : Span p.readable o 72 ∧ o ≠ 0 ∧ DisjointRead o 72 vm 440 ∧
    DisjointRead (a.sp + 208) 48 o 72
  /-- The engine holds it. -/
  held : readLE t.mem (vm + 424) 8 = o
  /-- After a nil error it has the mark that the spend succeeds. -/
  marked : t.regs 10 = 0 → readLE t.mem (o + 64) 1 = 1
  /-- The words of Step's frame above the argument space are unchanged. -/
  slot : ∀ off, off = 0 ∨ 40 ≤ off → off + 8 ≤ a.top →
    readLE t.mem (a.sp + word off) 8 = readLE m (a.sp + word off) 8

private theorem byte_same {x : Word} (h : readLE heap x 1 = readLE m x 1) : heap x = m x := by
  have h : (heap x).setWidth 64 = (m x).setWidth 64 := by simpa [readLE] using h
  simpa using congrArg (BitVec.setWidth 8) h

/-- The inputs and the header of the transaction keep their bytes. -/
theorem head_kept (same : ∀ x, I x → heap x = m x)
    (get : ∀ off k, 8 ≤ off → off + k ≤ 72 →
      readLE heap (vm + word off) k = readLE m (vm + word off) k) :
    ∀ x, Head I vm x → heap x = m x := by
  rintro x (mem | mem)
  · exact same x mem
  have at_ := ScriptHash.inner_at (o := vm + 8) x
  have low : (x - (vm + 8)).toNat < 64 := mem
  rw [show vm + 8 + word (x - (vm + 8)).toNat = vm + word (8 + (x - (vm + 8)).toNat) by
    rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]; rfl] at at_
  have one := get (8 + (x - (vm + 8)).toNat) 1 (by omega) (by omega)
  rw [at_] at one
  exact byte_same one

/-- The table of inputs still names the same record. -/
theorem entry_kept {start : Word} {i : Nat} {P : Word → Prop} (both : ∀ x, P x → heap x = m x)
    (tx : TxRead.Spans P m start) (lt : i < TxRead.count m (start + 8)) :
    TxRead.entry heap (start + 8) i = TxRead.entry m (start + 8) i := by
  rw [TxRead.entry, TxRead.entry, show readLE heap (start + 8) 8 = readLE m (start + 8) 8 from
    TxRead.Spans.keep both (tx.header.field 8 8 (by decide))]
  exact TxRead.Spans.keep both (tx.ins.field (8 * i) 8 (by omega))

/-- The arguments of the key spend are unchanged. -/
theorem passed_kept (get : ∀ off k, 72 ≤ off ∧ off + k ≤ 120 ∨ 392 ≤ off ∧ off + k ≤ 416 →
      readLE heap (vm + word off) k = readLE m (vm + word off) k)
    (item : ∀ off, off + 8 ≤ 24 → readLE heap (wit + word off) 8 = readLE m (wit + word off) 8) :
    ∀ k ∈ [10, 11, 12, 13, 14, 15, 16, 17, 8, 9, 19, 20],
      passed heap vm wit k = passed m vm wit k := by
  have item0 : readLE heap wit 8 = readLE m wit 8 := by simpa [word] using item 0 (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨get 392 8 (by decide), get 400 8 (by decide), get 408 8 (by decide), item0,
    item 8 (by decide), item 16 (by decide), rfl, get 72 8 (by decide), get 104 8 (by decide),
    get 112 8 (by decide), get 96 8 (by decide), get 88 8 (by decide)⟩

/-- Every run from the end of the locking script gets the verdict. -/
theorem keyTurn (f : GoFrame p H a g I m m) (cached : writerAssert.Cached p H m)
    (code : Linked p I m (verify, btcdRV64VerifyWitnessProgram))
    (spendCode : Linked p I m (spend, btcdRV64VerifyTaprootKeySpend))
    (tools : BuildTools p lib H depth I m e fee most)
    (own : GoOwned p H a I vm 440 m) (align : vm.toNat % 8 = 0)
    (items : GoOwned p H a I main (24 * 1003) m) (mainAligned : main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (deep : 8 ≤ e ∧ e + 1072 ≤ a.depth) (slots : 296 ≤ a.top)
    (step : Linked p I m (btcdRV64EngineStepBase, btcdRV64EngineStep))
    (check : Linked p I m (btcdRV64CheckErrorConditionBase, btcdRV64CheckErrorCondition))
    (pop : Linked p I m (btcdRV64PopBoolBase, btcdRV64PopBool))
    (nip : Linked p I m (btcdRV64NipNBase, btcdRV64NipN))
    (top : r 2 = a.sp) (thread : r 27 = g) (saved : readLE m (a.sp + word 264) 8 = vm)
    (index : readLE m (vm + word 152) 8 = 1) (unmarked : readLE m (vm + word 82) 1 = 0)
    (untapped : readLE m (vm + word 424) 8 = 0) (length : readLE m (vm + word 136) 8 = 2)
    (stack : readLE m (vm + word 288) 8 = main ∧ readLE m (vm + word 296) 8 = 2 ∧
      readLE m (vm + word 304) 8 = 1003)
    (last : NewEngine.SliceAt m (StackPush.slot main 1) buf (word key.length) icap)
    (result : Span I buf key.length ∧ Span p.readable buf key.length)
    (view : Stored buf key m) (yes : Script.castToBool key = true) (size : key.length = 32)
    (program : readLE m (vm + word 392) 8 ≠ 0 ∧ readLE m (vm + word 400) 8 = 32)
    (version : readLE m (vm + word 384) 8 = 1) (active : readLE m (vm + word 0) 4 &&& 65536 ≠ 0)
    (rows : Span (fun x => p.readable x ∧ I x) wit (24 * witness.length))
    (rowsAligned : wit.toNat % 8 = 0)
    (shape : witness.length = 1 ∨ witness.length = 2 ∧ ∃ a, annex? witness = some a)
    (args : KeySpend p (Head I vm) m (passed m vm wit) ctx witness key sig most)
    (table : readLE m (TxRead.entry m (vm + 8 + 8) ctx.index + 64) 8 = wit)
    (left : keyCost H fee (annex? witness) ≤ H.room m) :
    Served p lib (fun t => ∃ o, KeyTurned p H a g I vm o (keyCost H fee (annex? witness))
      (ctx.checkSchnorrSignature (annex? witness) none sig key = .ok ()) m t)
      ⟨btcdRV64EngineStepBase + 292, r, m⟩ := by
  refine .block (checkedRun f cached own align items mainAligned apart (by omega) slots step check
    pop nip top thread saved index unmarked untapped length stack last result view yes
    (by omega) program.1) fun s1 done => ?_
  obtain ⟨pc, r1, m1⟩ := s1
  obtain ⟨at1, sp1, g1, nil, f1, grown, cached1, index1, count1, field, slot⟩ := done
  dsimp only at at1 sp1 g1 nil f1 grown cached1 index1 count1 field slot
  subst pc
  have get (off k : Nat)
      (fits : off + k ≤ 440 ∧ (off + k ≤ 152 ∨ 168 ≤ off) ∧ (off + k ≤ 296 ∨ 304 ≤ off) ∧
        (off + k ≤ 376 ∨ 384 ≤ off)) : readLE m1 (vm + word off) k = readLE m (vm + word off) k :=
    field off k fits.1 fits.2.1 fits.2.2.1 fits.2.2.2
  have head : ∀ x, Head I vm x → m1 x = m x :=
    head_kept f1.same fun off k low high => get off k (by omega)
  have both : ∀ x, p.readable x ∧ Head I vm x → m1 x = m x := fun x h => head x h.2
  have wide : ∀ x, Head I vm x → Wide (fun x => I x ∨ upper a x) vm x := by
    rintro x (mem | mem)
    · exact .inl (.inl mem)
    refine .inr ?_
    change (x - (vm + 8)).toNat < 64 at mem
    change (x - vm).toNat < 424
    rw [show x - vm = x - (vm + 8) + 8 by
      rw [sub_add_eq_sub_sub, sub_add_cancel], BitVec.toNat_add,
      show BitVec.toNat (8 : Word) = 8 from rfl]
    omega
  have row : TxRead.entry m1 (vm + 8 + 8) ctx.index = TxRead.entry m (vm + 8 + 8) ctx.index :=
    entry_kept both args.tx args.index.2
  have count_ : readLE m (TxRead.entry m (vm + 8 + 8) ctx.index + 72) 8 = word witness.length :=
    args.witnessAt.count
  have record : Span (fun x => p.readable x ∧ Head I vm x)
      (TxRead.entry m (vm + 8 + 8) ctx.index) 96 := args.tx.input _ args.index.2
  have lined : (TxRead.entry m (vm + 8 + 8) ctx.index).toNat % 8 = 0 :=
    args.lined.input _ args.index.2
  have chosen : readLE m (vm + 72) 8 = word ctx.index := args.index.1
  have number : (word ctx.index).toNat < (readLE m (vm + 24) 8).toNat := by
    have lt := args.index.2
    have : TxRead.count m (vm + 8 + 8) = (readLE m (vm + 24) 8).toNat := by
      rw [TxRead.count, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    change ctx.index < TxRead.count m (vm + 8 + 8) at lt
    rw [this] at lt
    exact (Nat.mod_le _ _).trans_lt lt
  have f1' := f1.rebase
  have own1 := own.after grown
  have more : ∀ x, I x → I x ∨ upper a x := fun _ => .inl
  have now {b : Word × Array (BitVec 8)} (l : Linked p I m b) :
      Linked p (fun x => I x ∨ upper a x) m1 b := ⟨l.1, l.2.1.mono more, l.now f1⟩
  have slotAt : readLE m1 (readLE m1 (vm + 8 + 8) 8 + word (8 * ctx.index)) 8 =
      TxRead.entry m (vm + 8 + 8) ctx.index := row
  have pointer : DataAccess p.readable
      (readLE m1 (vm + 8 + 8) 8 + word (8 * ctx.index)) 8 := by
    have base : readLE m1 (vm + 8 + 8) 8 = readLE m (vm + 8 + 8) 8 :=
      TxRead.Spans.keep both (args.tx.header.field 8 8 (by decide))
    rw [base]
    have low := args.index.2
    have span := args.tx.ins.field (8 * ctx.index) 8 (by omega)
    have even : (readLE m (vm + 8 + 8) 8).toNat % 8 = 0 := args.lined.ins
    refine ⟨?_, span.mono fun _ h => h.1⟩
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  generalize TxRead.entry m (vm + 8 + 8) ctx.index = q at table row count_ record lined slotAt
  have rowHead (off k : Nat) (fits : off + k ≤ 96) :
      readLE m1 (q + word off) k = readLE m (q + word off) k :=
    TxRead.Spans.keep both (record.field off k fits)
  have read : Span p.readable a.sp 296 := front (f.held.base f.held.read) slots
  have header : NewEngine.SliceAt m1 (q + 64) wit (word witness.length) (readLE m1 (q + 80) 8) := by
    have x1 : readLE m1 (q + 64) 8 = wit := (rowHead 64 8 (by decide)).trans table
    have x2 : readLE m1 (q + 72) 8 = word witness.length :=
      (rowHead 72 8 (by decide)).trans count_
    simp only [NewEngine.SliceAt, BitVec.add_assoc]
    exact ⟨by simpa using x1, x2, rfl⟩
  refine Served.block (witnessCall (rows := readLE m1 (vm + 8 + 8) 8)
    (count := readLE m1 (vm + 24) 8) (n := ctx.index) (now step).2.2 step.1 read f.aligned own.read
    align sp1 nil ((slot 264 (by omega)).trans saved) ⟨by rw [BitVec.add_assoc]; rfl, rfl⟩
    ((get 72 8 (by decide)).trans chosen)
    (number.trans_eq (congrArg BitVec.toNat (get 24 8 (by decide)).symm)) pointer slotAt
    ((front record (by decide)).mono fun _ h => h.1) lined header) ?_
  rintro ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, b10, b11, b12, b13, mem2⟩
  dsimp only at pc2 link2 sp2 g2 b10 b11 b12 b13 mem2
  subst pc2 mem2
  have fit := passed_kept (heap := m2) (m := m) (vm := vm) (wit := wit)
    (fun off k part => get off k (by omega)) fun off fits =>
      f1.read ((rows.mono fun _ h => h.2).field off 8 (by omega))
  refine Served.mono (keyRun (e := e) (fee := fee) (most := most) (depth := a.depth) (ctx := ctx)
    (witness := witness) (key := key) (sig := sig) (wit := wit) (S := a.sp) (D := a.depth)
    (s := ⟨btcdRV64VerifyWitnessProgramBase, r2, m2⟩) (link := btcdRV64EngineStepBase + 768)
    (now code) (now spendCode) (tools.carry more f1.same (by omega)) rfl (upperFrame f1' slots)
    cached1 (upperOwned own1 f1' slots) align deep sp2 (g2.trans g1) link2 (by decide)
    ⟨b10, b11, b12, b13⟩ ⟨rfl, (get 400 8 (by decide)).trans program.2⟩
    (by rw [show readLE m2 (vm + 392) 8 = _ from get 392 8 (by decide)]; exact program.1)
    ((get 384 8 (by decide)).trans version) ((get 82 1 (by decide)).trans unmarked) ?_
    (rows.mono fun x h => ⟨h.1, .inl h.2⟩) rowsAligned shape
    (args.kept head wide fit) row (by simpa using header.1)
    (left.trans (by simpa using grown.room))) ?_
  · have := get 0 4 (by decide)
    rw [show vm + word 0 = vm from BitVec.add_zero _] at this active
    rw [this]
    exact active
  rintro t ⟨o, done⟩
  have total : H.Grown (keyCost H fee (annex? witness)) m t.mem := by
    simpa using grown.trans done.grown
  have area (off k : Nat) (above : 40 ≤ off) (fits : off + k ≤ a.top) :
      Span (fun x => I x ∨ upper a x) (a.sp + word off) k := by
    have h := inner (I := I) (o := a.sp + word 40) (k := a.top - 40) (off := off - 40) (size := k)
      ((f.held.base f.held.read).field 40 (a.top - 40) (by omega)).1 (by omega)
    rwa [BitVec.add_assoc, word, word, ← BitVec.ofNat_add, show 40 + (off - 40) = off by omega] at h
  refine ⟨o, done.pc, done.stack, done.thread, done.verdict,
    f.grow total fun x mem => (done.frame.same x (.inl mem)).trans (f1.same x mem), total,
    ⟨(done.field 152 8 (by decide) (by decide)).trans index1.1,
      (done.field 136 8 (by decide) (by decide)).trans ((get 136 8 (by decide)).trans length)⟩,
    ⟨done.object.1, done.object.2.2.1, done.object.2.2.2.1, ?_⟩, done.held, done.marked, ?_⟩
  · have gap : DisjointRead o 72 (a.sp + word 208) 48 := fun i hi =>
      done.object.2.2.2.2 _ ((area 208 48 (by decide) (by omega)).2 i hi)
    exact gap.flip
  rintro off (rfl | above) fits
  · rw [show a.sp + word 0 = a.sp from BitVec.add_zero _, done.outer]
    simpa [word] using slot 0 fits
  exact (done.frame.read (area off 8 above fits)).trans (slot off fits)

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
