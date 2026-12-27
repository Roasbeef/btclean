import BtcLean.Impl.ISA.RV64.EngineLateNeeds
import BtcLean.Impl.ISA.Ranges

/-!
  # NewEngine computes the signature hashes on RV64

  The caller passes no cached hashes, and the engine holds a witness program.
  btcd's block validation does this for a transaction without witness data. The
  run starts at the test for a witness program.

  Checked claims:
  * NewEngine returns the engine and a nil error for a transaction with any
    number of inputs.
  * The engine points to a new object. If a spent output is not a Taproot
    output, the object holds the hashes for the version 0 rules. If an input
    spends a Taproot output, it holds the hashes for the Taproot rules.
  * The engine also points to the table of the spent outputs.
  * The run changes only these words of the engine, the argument slots of
    NewEngine and unused heap.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.FetchAll (Fetched fetchCost fetchRun)
open BtcLean.Impl.ISA.RV64.SigHashes (Computed fullCost hashesRun lined_word)
open BtcLean.Serialize

/-- A byte that NewEngine lends to newTxSigHashes. It is readable and lies outside
the frame. No object that existed in the memory `first` lies there. -/
def Loaned (p : Permissions) (H : GoHeap) (sp : Word) (D : Nat) (I : Word → Prop)
    (first m : Memory) (y : Word) : Prop := Lent p H ⟨sp, D, 296⟩ m y ∧ Unowned H I first y

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm link tx itab obj method q x n y
  : Word} {D e fee most cost k : Nat} {I : Word → Prop} {first start model : Memory}
  {a : Word} {l : Segwit.Fields} {answer : OutPoint → Option TxOut} {outs : List TxOut}
  {s : State}

/-- Such a byte keeps its value until the return. -/
theorem Late.keeps (h : Late p H sp g D I start vm model a l cost s)
    (own : GoOwned p H ⟨sp, D, 296⟩ I vm 440 first) (mem : Loaned p H sp D I first start y) :
    Loaned p H sp D I first s.mem y ∧ s.mem y = start y := by
  obtain ⟨lent, from_⟩ := mem
  have far : 440 ≤ (y - vm).toNat := by
    rcases from_ with mem | free
    · exact own.apart y mem
    by_contra! inside
    have busy := (own.safe.2 _ inside).live
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at busy
    exact free busy
  refine ⟨⟨⟨lent.read, lent.safe.grown h.total.grown, lent.off⟩, from_⟩,
    h.total.kept y lent.safe fun r mem => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact h.ready.locals.frame.held.off_high lent.off (by change 8 + 32 ≤ 296; decide)
  dsimp only
  have := (y - vm).isLt
  rw [← BitVec.sub_sub, BitVec.toNat_sub, word, BitVec.toNat_ofNat]
  omega

/-- NewEngine finds an output for each input, so it calls newTxSigHashes. -/
theorem lateTurns {k : Nat} {s : State} (code : Linked p I start engineCode)
    (h : Late p H sp g D I start vm model (btcdRV64NewEngineBase + 1782)
      (lateFields vm link itab obj tx) cost s) (regs : RowRegs tx q n k s)
    (few : n.toNat < 2 ^ 63) (le : k ≤ n.toNat)
    (cells : ∀ j < n.toNat, DataAccess p.readable (q + word (8 * j)) 8 ∧
      readLE s.mem (q + word (8 * j)) 8 ≠ 0) :
    Served p lib (fun u =>
      Late p H sp g D I start vm model SigHashes.body
        (lateFields vm link itab obj tx) cost u ∧ u.regs 1 = btcdRV64NewEngineBase + 1810 ∧
        u.regs 10 = tx ∧ u.regs 11 = q ∧ u.regs 12 = n ∧ u.regs 13 = n) s := by
  by_cases lt : k < n.toNat
  · refine .block (lateNext code h regs few lt (cells k lt).1 (cells k lt).2)
      fun u ⟨hu, same, regs⟩ => lateTurns code hu regs few lt ?_
    rw [same]
    exact cells
  exact .block (lateAsk code h regs (by
    rw [show k = n.toNat by omega, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]))
    fun u ⟨hu, _, regs⟩ => .done ⟨hu, regs⟩
termination_by n.toNat - k
decreasing_by omega

/-- The heap that NewEngine takes for the spent outputs and the hashes. -/
def lateCost (H : GoHeap) (fee ins outs : Nat) : Nat :=
  fetchCost H fee ins + fullCost H fee ins outs

/-- NewEngine returned the engine at `vm` with a nil error. The engine points to
the hashes at `x` and to the table at `q` with the outputs `outs` that the
transaction `body` spends. -/
structure LateDone (p : Permissions) (H : GoHeap) (sp g : Word) (D : Nat) (I : Word → Prop)
    (start : Memory) (vm link : Word) (model : Memory) (body : TxBody) (outs : List TxOut)
    (most cost : Nat) (q x : Word) (s : State) : Prop where
  /-- The bytes of the engine. -/
  bytes : EngineBytes vm (storeLE 8 (withOutputs model vm q (word outs.length) (word outs.length))
    (vm + 96) x) s.mem
  /-- All changes. -/
  total : GoEffect p writerAssert H sp (lateRanges sp vm) cost start s.mem
  /-- The caller continues. -/
  run : s.pc = link ∧ s.regs 2 = sp + word 200 ∧ s.regs 27 = g
  /-- The result is the engine. -/
  engine : s.regs 10 = vm
  /-- The error is nil. -/
  success : s.regs 11 = 0 ∧ s.regs 12 = 0
  /-- The hashes lie in a new object of 256 bytes. -/
  own : GoLocals.Fresh p H ⟨sp, D, 296⟩ I start s.mem [(x, 256)]
  /-- The table of the spent outputs is aligned. -/
  lined : q.toNat % 8 = 0
  /-- It holds the outputs. -/
  rows : SpentTable (Loaned p H sp D I start s.mem) s.mem q outs most
  /-- The object has the hashes for the version 0 rules. -/
  old : ∀ out ∈ outs, ¬TapScript out.scriptPubKey.code.val →
    CachedHashes (fun y => p.readable y ∧ Hits (x, 256) y) s.mem x body
  /-- It has the hashes for the Taproot rules. -/
  new : ∀ (j : Nat) (input : TxIn) (out : TxOut), body.inputs.val[j]? = some input →
    outs[j]? = some out → TapScript out.scriptPubKey.code.val → ¬NullPoint input.prevout →
      ISA.Taproot.Hashed (fun y => p.readable y ∧ Hits (x, 256) y) s.mem x body outs

/-- From its test for a witness program, NewEngine computes the hashes and
returns the engine. -/
theorem lateRun (sup : HashSupplies p lib H I s.mem e fee most tx itab obj method answer outs)
    (h : Late p H sp g D I s.mem vm model (btcdRV64NewEngineBase + 1550)
      (lateFields vm link itab obj tx) 0 s) (deep : e + 176 + 280 ≤ D ∧ 40 ≤ e)
    (lined : vm.toNat % 8 = 0) (r5 : s.regs 5 = vm) (r10 : s.regs 10 = tx)
    (program : readLE model (vm + 392) 8 ≠ 0) (even : link &&& ~~~1 = link)
    (room : lateCost H fee outs.length (TxRead.count s.mem (tx + 32)) ≤ H.room s.mem) :
    Served p lib (fun t => ∃ q x, LateDone p H sp g D I s.mem vm link model
      (TxRead.body s.mem tx) outs most
      (lateCost H fee outs.length (TxRead.count s.mem (tx + 32))) q x t) s := by
  have own := h.own
  unfold lateCost at room ⊢
  refine .block (lateFetch sup.engine h lined r5 r10 program)
    fun u ⟨h1, r1, r10, r11, r12⟩ => ?_
  -- fetchPrevOuts makes the table.
  have room1 := h1.total.grown.room
  have f1 := h1.ready.locals.frame
  have sup1 := sup.now f1
  have stack1 := h1.ready.stack
  have thread1 := h1.ready.thread
  refine (fetchRun (D := D) sup1.given sup1.rows sup1.hops sup1.make sup1.type h1.ready.pc
    (by rw [stack1, thread1]; exact f1.rebase.enter (Nat.le_refl _) (by dsimp only; decide))
    h1.ready.locals.cached (by omega) (by rw [r1]; decide) r10 r11 r12 (by omega)).bind
    fun v F => ?_
  have effect := F.effect
  have fetched := F.rows
  rw [stack1] at effect fetched
  have h2 := h1.restart.moved r1 F.back (n := 24) effect (by decide) (of_decide_eq_true rfl)
  have rows : SpentTable (Loaned p H sp D I s.mem v.mem) v.mem (v.regs 10) outs most :=
    fetched.kept fun y ⟨lent, from_⟩ => ⟨⟨⟨lent.read, lent.safe, by
      rcases from_ with mem | free
      · exact f1.off y mem
      exact f1.used.free_off f1.held free⟩, from_.imp_right fun free was =>
        free (h1.total.grown.live y was)⟩, rfl⟩
  have h12 := h1.follow h2
  have sup2 := sup.now h12.ready.locals.frame
  have small : (word outs.length).toNat = outs.length := by
    have := sup.given.whole.inputs
    have := sup.given.size
    exact Nat.mod_eq_of_lt (by omega)
  have few : (word outs.length).toNat < 2 ^ 63 := by
    have := sup.given.whole.inputs
    have := sup.given.size
    omega
  have count : readLE v.mem (tx + 16) 8 = word outs.length := by
    rw [sup2.given.size, TxRead.count, word, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.add_assoc]
    rfl
  -- NewEngine stores the table and tests its entries.
  have quiet : Quiet p H sp g D I v.mem := ⟨⟨by decide, sup2.given.barrier.1.mono fun _ h =>
    h.1⟩, fun m f => (f.read (sup2.given.barrier.1.mono fun _ h => h.2)).trans sup2.given.barrier.2⟩
  refine Served.block (lateStore sup2.engine h2.restart lined rfl F.size.1 F.size.2 quiet
    ⟨⟨lined_word (k := 16) sup2.given.whole.lined.header rfl,
      (sup2.given.whole.spans.header.field 16 8 (by decide)).mono fun _ h => h.1⟩, fun m f =>
      (sup2.given.whole.field f 16 (by decide) (by decide)).2.trans count⟩)
    fun w ⟨h3, _, regs⟩ => ?_
  have cells : ∀ j < (word outs.length).toNat,
      DataAccess p.readable (v.regs 10 + word (8 * j)) 8 ∧
        readLE w.mem (v.regs 10 + word (8 * j)) 8 ≠ 0 := fun j lt => by
    have rows := rows.kept fun y => h3.keeps own
    rw [small] at lt
    exact ⟨⟨lined_word F.lined (by omega), (rows.cell lt).mono fun _ mem => mem.1.read⟩,
      (rows.row j lt).some⟩
  refine (lateTurns sup2.engine h3 regs few (Nat.zero_le _) cells).bind
    fun y ⟨h4, r1, r10, r11, r12, r13⟩ => ?_
  have h14 := h12.follow h4
  have rows := rows.kept fun y => h4.keeps own
  have f4 := h14.ready.locals.frame
  have sup4 := sup.now f4
  have cost2 := h14.total.grown.room
  have sameBody : TxRead.body y.mem tx = TxRead.body s.mem tx := sup.given.whole.same f4
  have sameCount : TxRead.count y.mem (tx + 32) = TxRead.count s.mem (tx + 32) := by
    rw [← TxRead.body_outputs, sameBody, TxRead.body_outputs]
  have stack4 := h4.ready.stack
  have thread4 := h4.ready.thread
  -- newTxSigHashes returns the hashes.
  refine (hashesRun (D := D) (I := fun z => I z ∨ Loaned p H sp D I s.mem y.mem z)
    (sup4.wider f4.rebase) h4.ready.pc (by
      rw [stack4, thread4]
      exact (f4.rebase.protect (fun z mem => mem.1.off) fun z mem => mem.1.safe).enter
        (Nat.le_refl _) (by dsimp only; decide)) h4.ready.locals.cached deep (by rw [r1]; decide)
    r10 r11 r12 r13
    (sup4.inputs f4.rebase F.lined (rows.kept fun z mem => ⟨⟨mem.1.read, mem⟩, rfl⟩))
    (by rw [sameCount]; omega)).bind fun z C => ?_
  rw [sameBody, sameCount] at C
  have effect := C.effect
  have made := C.own
  rw [stack4] at effect made
  have h5 := h4.restart.moved r1 C.back (n := 32) effect (by decide) (of_decide_eq_true rfl)
  have h15 := h14.follow h5
  have sup5 := sup.now h15.ready.locals.frame
  have quiet : Quiet p H sp g D I z.mem := ⟨⟨by decide, sup5.given.barrier.1.mono fun _ h =>
    h.1⟩, fun m f => (f.read (sup5.given.barrier.1.mono fun _ h => h.2)).trans sup5.given.barrier.2⟩
  refine Served.block (lateReturn sup5.engine h5.restart lined rfl quiet even)
    fun t ⟨h6, run, engine, r11, r12⟩ => .done ?_
  obtain ⟨object, free⟩ := made _ (List.mem_singleton_self _)
  have start : ∀ i, i < 256 → ¬H.live s.mem (z.regs 10 + word i) := fun i hi was =>
    free i hi (h14.total.grown.live _ was)
  have own' : GoOwned p H ⟨sp, D, 296⟩ I (z.regs 10) 256 z.mem :=
    ⟨object.read, object.write, object.safe, ⟨object.off.1, fun i hi =>
      f4.used.free_off f4.held (free i hi)⟩, fun x mem => object.apart x (.inl mem)⟩
  -- The store to the engine keeps the hashes.
  have still : ∀ b, p.readable b ∧ Hits (z.regs 10, 256) b →
      (p.readable b ∧ Hits (z.regs 10, 256) b) ∧ t.mem b = z.mem b := fun b ⟨read, hit⟩ => by
    obtain ⟨i, hi, rfl⟩ := hit.offset
    exact ⟨⟨read, hit⟩, (h6.keeps own ⟨⟨read, own'.safe.2 i hi, own'.off.2 i hi⟩,
      .inr (start i hi)⟩).2⟩
  have part (off n : Nat) (fits : off + n ≤ 256) :
      Span (fun b => p.readable b ∧ Hits (z.regs 10, 256) b) (z.regs 10 + word off) n :=
    ⟨(object.read.field off n fits).1, fun i hi => ⟨(object.read.field off n fits).2 i hi, by
      have := hits_offset (a := z.regs 10) (n := 256) (i := off + i) (by omega)
      rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this⟩⟩
  have all := h15.follow h6
  refine ⟨v.regs 10, z.regs 10, all.bytes, ?_, run, engine, ⟨r11, r12⟩, fun r mem => ?_, F.lined,
    (rows.kept fun b => h5.keeps own).kept fun b => h6.keeps own, fun out mem kind => ?_,
    fun j input out at_ one kind some => ?_⟩
  · simpa [Nat.add_assoc] using all.total
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨own'.after h6.total.grown, start⟩
  · have old := C.old out mem kind
    refine CachedHashes.now (P := fun b => p.readable b ∧ Hits (z.regs 10, 256) b) ⟨?_,
      old.prevouts, old.sequences, old.outputs⟩ (fun _ => id) fun b mem => (still b mem).2
    have := part 0 96 (by decide)
    rwa [show z.regs 10 + word 0 = z.regs 10 from BitVec.add_zero _] at this
  have new := C.new j input out at_ one kind some
  exact Taproot.Hashed.kept (P := fun b => p.readable b ∧ Hits (z.regs 10, 256) b) ⟨new.some,
    part 96 160 (by decide), new.prevouts, new.sequences, new.outputs, new.scripts, new.amounts⟩
    still

end BtcLean.Impl.ISA.RV64.NewEngine
