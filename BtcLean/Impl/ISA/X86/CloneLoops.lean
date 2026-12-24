import BtcLean.Impl.ISA.X86.CloneBlocks
import BtcLean.Impl.ISA.X86.CloneTurn
import BtcLean.Impl.ISA.X86.ExecuteCloneByte
import BtcLean.Impl.ISA.X86.ExecuteCloneOutputPut
import BtcLean.Impl.ISA.X86.ExecuteCloneOutputCopy
import BtcLean.Impl.ISA.X86.ExecuteClonePut
import BtcLean.Impl.ISA.X86.ExecuteCloneRecord
import BtcLean.Impl.ISA.X86.GoOpcodes

/-!
  # The two copy loops of shallowCopyTx on x86-64

  Checked claims:
  * The first loop copies every input record and stores a pointer to each
    copy.
  * The second loop does the same for the output records.
-/

namespace BtcLean.Impl.ISA.X86.Clone

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Spend (TableCopy)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link tx from_ : Word}
  {depth cost j n : Nat} {I : Word → Prop} {start mem heap m : Memory} {l : Fields}
  {c : TableCopy} {t : State}

private theorem small_word (lt : j < 2 ^ 64) : (word j).toNat = j := Nat.mod_eq_of_lt lt

private theorem next_index : word j + 1 = word (j + 1) := by
  rw [word, word, BitVec.ofNat_add]
  rfl

private theorem times (k : Nat) : BitVec.ofNat 64 k * word j = word (k * j) := by
  rw [word, word, ← BitVec.ofNat_mul]

private theorem shift_row : word j <<< 5 = word (32 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The frame of the routine in the numbering of its caller. -/
private theorem shifted (h : Kept p H layout sp g depth I start mem l cost m)
    (user : Canonical p) (deep : 8 ≤ depth) : UserSpan p.readable (sp - 8) 256 :=
  user.read (h.frame.held.low (k := 8) (n := 256) h.frame.held.read deep
    (by dsimp only [layout]; decide))

/-- The originals and the table that leads to them. -/
def Origin (p : Permissions) (H : GoHeap) (sp : Word) (depth : Nat) (mem : Memory)
    (from_ : Word) (c : TableCopy) : Prop :=
  Source p H ⟨sp, depth, layout.top⟩ mem from_ (8 * c.size) ∧
    ∀ q < c.size, readLE mem (from_ + word (8 * q)) 8 = c.src q

/-- One turn of the first loop. -/
theorem inputTurn (code : Linked p I start (here, btcdAMD64ShallowCopyTx)) (user : Canonical p)
    (flag : Opcodes p I start) (deep : 8 ≤ depth) (wide : c.width = 96) (small : c.size < 2 ^ 62)
    (origin : Origin p H sp depth mem from_ c) (ins : (136, 8, c.table) ∈ l)
    (len : (144, 8, word c.size) ∈ l) (lt : j < c.size)
    (at_ : Turn p H layout sp g depth I start mem heap l cost c (here + 320)
      [(2, tx), (6, from_), (7, word c.size), (8, word c.size)] j t) :
    CheckedArrives p t (Turn p H layout sp g depth I start mem heap l cost c (here + 320)
      [(2, tx), (6, from_), (7, word c.size), (8, word c.size)] (j + 1)) := by
  obtain ⟨run, row, cursor, regs, copying⟩ := at_
  have text := code.now copying.kept.frame
  have ex := code.1
  dsimp only at text ex
  have r2 := regs (2, tx) (by simp)
  have r6 := regs (6, from_) (by simp)
  have r7 := regs (7, word c.size) (by simp)
  have r8 := regs (8, word c.size) (by simp)
  dsimp only at r2 r6 r7 r8
  have barrier : UserSpan p.readable btcdAMD64Barrier 4 :=
    user.read (flag.barrier.mono fun _ r => r.1)
  have slot : t.regs 6 + 8 * t.regs 1 = from_ + word (8 * j) := by
    rw [r6, cursor]
    exact congrArg (from_ + ·) (times 8)
  have source := copying.src j lt
  have lead : readLE t.mem (from_ + word (8 * j)) 8 = c.src j :=
    (copying.kept.load origin.1 (8 * j) 8 (by omega)).trans (origin.2 j lt)
  have active := Execute.cloneActive (r := t.regs) (f := t.flags) (fs := t.fsBase) (m := t.mem)
    text ex
    (by rw [cursor, r7, word_signed (by omega), word_signed (by omega)]; exact_mod_cast lt)
    (by rw [cursor, r8, small_word (by omega), small_word (by omega)]; exact lt)
    (by rw [slot]; exact user.read (origin.1.1.field (8 * j) 8 (by omega)))
    (by
      rw [slot, lead]
      exact user.read (by simpa using source.1.field 0 1 (by omega)))
    barrier (flag.now copying.kept.frame).2
  refine arrives_bind (from_pc run.pc active) ?_
  rintro u ⟨upc, u4, -, u14, -, u46, u47, u0, u1, u2, u6, u7, u8, u9, u3, umem⟩
  have apart := copying.apart
  have row_ : u.regs 3 = c.row j := by
    rw [u3, row, cursor, TableCopy.row, Spend.rowAt, wide]
    exact congrArg (c.rows + ·) (times 96)
  have inside : c.width * j + c.width ≤ c.width * c.size := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ lt
  have write : UserSpan p.writable (c.row j) 96 :=
    user.write (wide ▸ copying.rows.write.field (c.width * j) c.width inside)
  have clear : DisjointRead (c.row j) 96 (c.src j) 96 := by
    rw [← wide]
    exact (apart.src j lt _ (.head _)).storeField (c.width * j) c.width inside
  have record := Execute.cloneRecord (r := u.regs) (f := u.flags) (fs := u.fsBase) (m := u.mem)
    (umem ▸ text) ex clear (wide ▸ user.read source.1) write
    (by rw [u9, slot, lead]) row_
  refine arrives_bind (from_pc upc record) ?_
  rintro v ⟨vpc, v4, -, v14, -, v46, v47, v0, v1, v2, v6, v7, v8, v3, vmem⟩
  rw [umem] at vmem
  have writes : Changes [(c.row j, c.width)] t.mem v.mem := by
    rw [vmem, wide]
    exact Changes.framed (Execute.copyFields_span _ _ _ 12 12 le_rfl (by decide))
      (List.mem_singleton_self _)
  have copied : ∀ b < c.width, v.mem (c.row j + word b) = t.mem (c.src j + word b) := by
    intro b hb
    rw [vmem]
    exact Execute.cloneByte (n := 12) (by decide) (by omega)
  have next := copying.step lt writes copied
  have all : Changes [(c.rows, c.width * c.size)] t.mem v.mem := fun x off =>
    writes x fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact Spend.row_inside apart.rows lt (off _ (List.mem_singleton_self _))
  have kept := (copying.fill all).1
  have up (k : Word) : sp - 8 + k = sp + (k - 8) := by bv_decide
  have put := Execute.clonePut (sp := sp - 8) (dst := c.slot j) (r := v.regs) (f := v.flags)
    (fs := v.fsBase) (m := v.mem) (code.now kept.frame) ex
    (by rw [v4, u4, run.stack, BitVec.sub_add_cancel]) (shifted kept user deep)
    (by
      rw [v1, u1, cursor, up, show readLE v.mem (sp + (152 - 8)) 8 = word c.size from
        kept.holds _ len, small_word (by omega), small_word (by omega)]
      exact lt)
    barrier (flag.now kept.frame).2
    (by
      rw [v1, u1, cursor, up, show readLE v.mem (sp + (144#64 - 8)) 8 = c.table from
        kept.holds _ ins]
      exact congrArg (c.table + ·) (times 8))
    (user.write (copying.table.write.field (8 * j) 8 (by omega)))
  refine arrives_mono (from_pc vpc put) ?_
  rintro w ⟨wpc, w4, -, w14, -, w46, w47, w0, w1, w2, w6, w7, w8, wmem⟩
  rw [v3] at wmem
  refine ⟨⟨wpc, w4.trans (v4.trans (u4.trans run.stack)),
    w14.trans (v14.trans (u14.trans run.thread)),
    w46.trans (v46.trans (u46.trans run.low)), w47.trans (v47.trans (u47.trans run.high))⟩,
    w0.trans (v0.trans (u0.trans row)), ?_, ?_, wmem ▸ next⟩
  · rw [w1, v1, u1, cursor, next_index]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨w2.trans (v2.trans (u2.trans r2)), w6.trans (v6.trans (u6.trans r6)),
    w7.trans (v7.trans (u7.trans r7)), w8.trans (v8.trans (u8.trans r8))⟩

/-- One turn of the second loop. -/
theorem outputTurn (code : Linked p I start (here, btcdAMD64ShallowCopyTx)) (user : Canonical p)
    (flag : Opcodes p I start) (deep : 8 ≤ depth) (wide : c.width = 32) (small : c.size < 2 ^ 62)
    (origin : Origin p H sp depth mem from_ c) (outs : (160, 8, c.table) ∈ l)
    (len : (168, 8, word c.size) ∈ l) (lt : j < c.size)
    (at_ : Turn p H layout sp g depth I start mem heap l cost c (here + 640)
      [(2, word c.size), (6, from_), (7, word c.size)] j t) :
    CheckedArrives p t (Turn p H layout sp g depth I start mem heap l cost c (here + 640)
      [(2, word c.size), (6, from_), (7, word c.size)] (j + 1)) := by
  obtain ⟨run, row, cursor, regs, copying⟩ := at_
  have text := code.now copying.kept.frame
  have ex := code.1
  dsimp only at text ex
  have r2 := regs (2, word c.size) (by simp)
  have r6 := regs (6, from_) (by simp)
  have r7 := regs (7, word c.size) (by simp)
  dsimp only at r2 r6 r7
  have barrier : UserSpan p.readable btcdAMD64Barrier 4 :=
    user.read (flag.barrier.mono fun _ r => r.1)
  have slot : t.regs 6 + 8 * t.regs 1 = from_ + word (8 * j) := by
    rw [r6, cursor]
    exact congrArg (from_ + ·) (times 8)
  have source := copying.src j lt
  have lead : readLE t.mem (from_ + word (8 * j)) 8 = c.src j :=
    (copying.kept.load origin.1 (8 * j) 8 (by omega)).trans (origin.2 j lt)
  have apart := copying.apart
  have inside : c.width * j + c.width ≤ c.width * c.size := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ lt
  have write : UserSpan p.writable (c.row j) 32 :=
    user.write (wide ▸ copying.rows.write.field (c.width * j) c.width inside)
  have away : DisjointRead c.rows (c.width * c.size) btcdAMD64Barrier 4 := fun i hi =>
    copying.rows.apart _ (flag.barrier.2 i hi).2
  have clear : DisjointRead (c.row j) 32 btcdAMD64Barrier 4 := by
    rw [← wide]
    exact away.storeField (c.width * j) c.width inside
  have record := Execute.cloneOutputCopy (r := t.regs) (f := t.flags) (fs := t.fsBase)
    (m := t.mem) (dst := c.row j) text ex
    (by rw [cursor, r2, word_signed (by omega), word_signed (by omega)]; exact_mod_cast lt)
    (by rw [cursor, r7, small_word (by omega), small_word (by omega)]; exact lt)
    (by rw [slot]; exact user.read (origin.1.1.field (8 * j) 8 (by omega)))
    (by rw [slot, lead])
    (by rw [row, cursor, shift_row, TableCopy.row, Spend.rowAt, wide])
    (wide ▸ user.read source.1) write barrier (flag.now copying.kept.frame).2 clear
  refine arrives_bind (from_pc run.pc record) ?_
  rintro v ⟨vpc, v4, -, v14, -, v46, v47, v0, v2, v6, v7, v12, v8, vmem⟩
  have writes : Changes [(c.row j, c.width)] t.mem v.mem := by
    rw [vmem, wide]
    exact Changes.framed Spend.TxCopy.outputWrites_frame (List.mem_singleton_self _)
  have copied : ∀ b < c.width, v.mem (c.row j + word b) = t.mem (c.src j + word b) := by
    intro b hb
    rw [vmem]
    exact Spend.TxCopy.outputWrites_byte (by omega)
  have next := copying.step lt writes copied
  have all : Changes [(c.rows, c.width * c.size)] t.mem v.mem := fun x off =>
    writes x fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact Spend.row_inside apart.rows lt (off _ (List.mem_singleton_self _))
  have kept := (copying.fill all).1
  have up (k : Word) : sp - 8 + k = sp + (k - 8) := by bv_decide
  have put := Execute.cloneOutputPut (sp := sp - 8) (dst := c.slot j) (r := v.regs) (f := v.flags)
    (fs := v.fsBase) (m := v.mem) (code.now kept.frame) ex
    (by rw [v4, run.stack, BitVec.sub_add_cancel]) (shifted kept user deep)
    (by
      rw [v12, cursor, up, show readLE v.mem (sp + (176 - 8)) 8 = word c.size from
        kept.holds _ len, small_word (by omega), small_word (by omega)]
      exact lt)
    barrier (flag.now kept.frame).2
    (by
      rw [v12, cursor, up, show readLE v.mem (sp + (168#64 - 8)) 8 = c.table from
        kept.holds _ outs]
      exact congrArg (c.table + ·) (times 8))
    (user.write (copying.table.write.field (8 * j) 8 (by omega)))
  refine arrives_mono (from_pc vpc put) ?_
  rintro w ⟨wpc, w4, -, w14, -, w46, w47, w0, w1, w2, w6, w7, w8, wmem⟩
  rw [v8] at wmem
  refine ⟨⟨wpc, w4.trans (v4.trans run.stack), w14.trans (v14.trans run.thread),
    w46.trans (v46.trans run.low), w47.trans (v47.trans run.high)⟩,
    w0.trans (v0.trans row), ?_, ?_, wmem ▸ next⟩
  · rw [w1, v12, cursor, next_index]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨w2.trans (v2.trans r2), w6.trans (v6.trans r6), w7.trans (v7.trans r7)⟩

/-- A loop whose every turn goes from one test to the next runs to its end. -/
private theorem all {pc : Word} {rs : List (Nat × Word)}
    (turn : ∀ j t, j < c.size → Turn p H layout sp g depth I start mem heap l cost c pc rs j t →
      CheckedArrives p t (Turn p H layout sp g depth I start mem heap l cost c pc rs (j + 1)))
    (le : j ≤ c.size) (at_ : Turn p H layout sp g depth I start mem heap l cost c pc rs j t) :
    Served p lib (Turn p H layout sp g depth I start mem heap l cost c pc rs c.size) t := by
  induction more : c.size - j generalizing j t with
  | zero =>
    obtain rfl : j = c.size := by omega
    exact .done at_
  | succ k ih =>
    exact .block (turn j t (by omega) at_) fun u next => ih (by omega) next (by omega)

/-- The first loop copies every input. -/
theorem inputs (code : Linked p I start (here, btcdAMD64ShallowCopyTx)) (user : Canonical p)
    (flag : Opcodes p I start) (deep : 8 ≤ depth) (wide : c.width = 96) (small : c.size < 2 ^ 62)
    (origin : Origin p H sp depth mem from_ c) (ins : (136, 8, c.table) ∈ l)
    (len : (144, 8, word c.size) ∈ l)
    (at_ : Turn p H layout sp g depth I start mem heap l cost c (here + 320)
      [(2, tx), (6, from_), (7, word c.size), (8, word c.size)] 0 t) :
    Served p lib (Turn p H layout sp g depth I start mem heap l cost c (here + 320)
      [(2, tx), (6, from_), (7, word c.size), (8, word c.size)] c.size) t :=
  all (fun _ _ lt now => inputTurn code user flag deep wide small origin ins len lt now)
    (Nat.zero_le _) at_

/-- The second loop copies every output. -/
theorem outputs (code : Linked p I start (here, btcdAMD64ShallowCopyTx)) (user : Canonical p)
    (flag : Opcodes p I start) (deep : 8 ≤ depth) (wide : c.width = 32) (small : c.size < 2 ^ 62)
    (origin : Origin p H sp depth mem from_ c) (outs : (160, 8, c.table) ∈ l)
    (len : (168, 8, word c.size) ∈ l)
    (at_ : Turn p H layout sp g depth I start mem heap l cost c (here + 640)
      [(2, word c.size), (6, from_), (7, word c.size)] 0 t) :
    Served p lib (Turn p H layout sp g depth I start mem heap l cost c (here + 640)
      [(2, word c.size), (6, from_), (7, word c.size)] c.size) t :=
  all (fun _ _ lt now => outputTurn code user flag deep wide small origin outs len lt now)
    (Nat.zero_le _) at_

end BtcLean.Impl.ISA.X86.Clone
