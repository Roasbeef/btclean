import BtcLean.Impl.ISA.LoopBody
import BtcLean.Impl.ISA.LoopOnStack
import BtcLean.Impl.ISA.X86.LoopNop
import BtcLean.Impl.ISA.X86.NipBlocks
import BtcLean.Impl.ISA.X86.SliceCopy
import BtcLean.Impl.ISA.X86.StackMethod

/-!
  # The data pushes on x86-64

  The opcodes from OP_0 to OP_PUSHDATA4 push the bytes that the tokenizer read.
  btcd stores a slice that points into the script. The empty push of OP_0 has
  its own copy of the code.

  Checked claims:
  * Each copy makes the four stores of a push, and it never calls
    runtime.growslice, because the array has room.
  * The dispatcher does what the Script rule says for these 79 opcodes. The
    opcode table, the code of the dispatcher and a write barrier that is off are
    the only premises about btcd.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler (Ground Items Stage ground home slot_part)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Nip (triple octuple below_slot)
open BtcLean.Script (Context Opcode)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {op : UInt8} {v : Visit} {s : State} {off : Nat}

/-- The addresses of the three words of the new row, as the code computes them
from the row above. -/
theorem row_words (main : Word) (k : Nat) :
    main + (word (8 * (3 * (k + 1))) + 18446744073709551592#64) = StackPush.slot main k ∧
    main + (word (8 * (3 * (k + 1))) + 18446744073709551600#64) = StackPush.slot main k + 8#64 ∧
    main + (word (8 * (3 * (k + 1))) + 18446744073709551608#64) = StackPush.slot main k + 16#64 :=
  ⟨(below_slot main k).1.trans (BitVec.add_zero _), (below_slot main k).2⟩

/-- The four stores of a push with the addresses that the code computes. -/
theorem push_stores (m : Memory) (vm main ptr len cap : Word) (n : Nat) :
    storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 296#64) (word (n + 1)))
      (StackPush.slot main n + 8#64) len) (StackPush.slot main n + 16#64) cap)
      (StackPush.slot main n) ptr = StackPush.write m vm main n ptr len cap :=
  congrArg (storeLE 8 _ · ptr) (BitVec.add_zero _).symm

/-- What the stores of a push need. -/
structure PushSpot (p : RV64.Permissions) (m : Memory) (vm main : Word) (rows n : Nat) :
    Prop where
  /-- The words of the slice can be read. -/
  read : UserSpan p.readable (vm + 288#64) 8 ∧ UserSpan p.readable (vm + 296#64) 8 ∧
    UserSpan p.readable (vm + 304#64) 8
  /-- The slice of the stack. -/
  header : readLE m (vm + 288#64) 8 = main ∧ readLE m (vm + 296#64) 8 = word n ∧
    readLE m (vm + 304#64) 8 = word rows
  /-- There is room for one more item. -/
  space : n < rows
  /-- The table has a capacity that btcd can address. -/
  wide : rows < 2 ^ 31
  /-- The depth can be written. -/
  count : UserSpan p.writable (vm + 296#64) 8
  /-- The next row can be written. -/
  row : ∀ o, o + 8 ≤ 24 → UserSpan p.writable (StackPush.slot main n + BitVec.ofNat 64 o) 8
  /-- The flag of the write barrier can be read. -/
  flag : UserSpan p.readable btcdAMD64Barrier 4
  /-- The write barrier is off, also after the first three stores. -/
  quiet : ∀ len cap, readLE (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 296#64) (word (n + 1)))
    (StackPush.slot main n + 8#64) len) (StackPush.slot main n + 16#64) cap) btcdAMD64Barrier 4 = 0

/-- The first word of the row can be written. -/
theorem PushSpot.first {p : RV64.Permissions} {m : Memory} {vm main : Word} {rows n : Nat}
    (w : PushSpot p m vm main rows n) : UserSpan p.writable (StackPush.slot main n) 8 :=
  BitVec.add_zero (StackPush.slot main n) ▸ w.row 0 (by decide)

/-- The main stack is ready for one more item. -/
theorem pushSpot (h : AtBlock j v off s) (quiet : Quiet j.p v.I s.mem) {items : List Item}
    (stack : Items (ground (j.under 104) v s.mem) items s.mem) (few : items.length < j.pl.rows) :
    PushSpot j.p s.mem j.pl.vm j.pl.main j.pl.rows items.length := by
  have user := h.user
  have e := h.given.holds.engine
  have st := h.given.stage
  have wide : j.pl.rows < 2 ^ 31 := e.short
  have far (o : Nat) (fits : o + 8 ≤ 24) :
      DisjointRead (StackPush.slot j.pl.main items.length + BitVec.ofNat 64 o) 8
        btcdAMD64Barrier 4 :=
    (((Apart.of_reads (r := (btcdAMD64Barrier, 4))
      fun i hi => st.rows.apart _ (quiet.1.2 i hi).2).mono (slot_part few wide)).reads).storeField
        o 8 fits
  have near : DisjointRead (j.pl.vm + 296) 8 btcdAMD64Barrier 4 :=
    fun i hi => st.depth.apart _ (quiet.1.2 i hi).2
  exact {
    read := ⟨user.read (e.read.field 288 8 (by decide)), user.read (e.read.field 296 8 (by decide)),
      user.read (e.read.field 304 8 (by decide))⟩
    header := ⟨e.main.1, stack.1, e.main.2⟩
    space := few
    wide
    count := user.write st.depth.write
    row := fun o fits => user.write ((st.rows.write.field (24 * items.length) 24
      (by change _ ≤ 24 * j.pl.rows; omega)).field o 8 fits)
    flag := user.read (quiet.1.mono fun _ r => r.1)
    quiet := fun len cap => ((far 16 (by decide)).read_store _ _).trans
      (((far 8 (by decide)).read_store _ _).trans ((near.read_store _ _).trans quiet.2)) }

private theorem data_table : ∀ i : Fin 79, leaf (UInt8.ofNat i) = (if i.val = 0 then 61 else 236) ∧
    Opcode.ofByte (UInt8.ofNat i) = .pushData := by decide +kernel

/-- A data push has the block of OP_0 or the block for the pushed bytes. -/
theorem data_opcode (small : op.toNat ≤ 78) :
    leaf op = (if op.toNat = 0 then 61 else 236) ∧ Opcode.ofByte op = .pushData := by
  have := data_table ⟨op.toNat, by omega⟩
  rwa [UInt8.ofNat_toNat] at this

/-- A data push puts its bytes on the main stack. -/
theorem data_rule (ctx : Context) (small : op.toNat ≤ 78) :
    OnStack ctx op fun data stack => .ok (data :: stack) := by
  rw [OnStack, (data_opcode small).2]
  exact ⟨rfl, fun _ _ _ => rfl⟩

/-- The code of a push after the first three stores. The base of the array and
the index of the row above are in registers. -/
def RowFilled (off base idx : Nat) (sp g main : Word) (n : Nat) (m : Memory)
    (t : State) : Prop :=
  Runs (btcdAMD64DispatchOpcodeBase + word off) sp g t ∧ t.regs base = main ∧
    t.regs idx = word (3 * (n + 1)) ∧ t.mem = m ∧
    Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode t.mem

variable {q : Word}

/-- The code of a data push makes its first three stores. -/
private theorem bytes_first (h : AtBlock j v 236 s) (text : Linked j.p v.I s.mem
      (btcdAMD64DispatchOpcodeBase, btcdAMD64DispatchOpcode)) {n : Nat}
    (w : PushSpot j.p s.mem j.pl.vm j.pl.main j.pl.rows n) (sp : v.a.sp - word 104 = q) :
    CheckedArrives j.p s fun t => t.regs 1 = v.data.ptr ∧ RowFilled 391 8 2 q v.g j.pl.main n
      (storeLE 8 (storeLE 8 (storeLE 8 s.mem (j.pl.vm + 296#64) (word (n + 1)))
        (StackPush.slot j.pl.main n + 8#64) (word v.data.bytes.length))
        (StackPush.slot j.pl.main n + 16#64) (word v.data.cap)) t := by
  obtain ⟨vm, -, ptr, len, cap⟩ := h.args
  have ex := text.1
  have text := text.2.2
  dsimp only at text ex
  obtain ⟨⟨r288, r296, r304⟩, ⟨h288, h296, h304⟩, space, wide, count, row, -, -⟩ := w
  have one : word n + 1#64 = word (n + 1) := (BitVec.ofNat_add n 1).symm
  refine from_pc h.run.pc ?_
  x86_block text 370
  x86_norm [vm, h288, h296, h304, one]
  refine ⟨r304, r296, r288, ?_⟩
  rw [ite_eq_left (fits_array space wide)]
  x86_block text 381
  x86_norm [vm, triple, octuple, row_words]
  refine store_next text ex count fun text => ?_
  x86_block text 386
  x86_norm [vm, triple, octuple, row_words, len, cap]
  refine store_next text ex (row 8 (by decide)) fun text => ?_
  x86_block text 391
  x86_norm [vm, triple, octuple, row_words, len, cap]
  refine store_next text ex (row 16 (by decide)) fun text => ?_
  exact ⟨by dsimp only; decide, _, .refl, ptr, ⟨rfl, h.run.stack.trans sp, h.run.thread, h.run.low,
    h.run.high⟩, rfl, rfl, rfl, text⟩

/-- The code of a data push stores the pointer. -/
private theorem bytes_last {n : Nat} {m : Memory} {ptr : Word} (ex : UserSpan j.p.executable
      btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (h : RowFilled 391 8 2 q v.g j.pl.main n m s) (at_ : s.regs 1 = ptr)
    (flag : UserSpan j.p.readable btcdAMD64Barrier 4) (quiet : readLE m btcdAMD64Barrier 4 = 0)
    (row : UserSpan j.p.writable (StackPush.slot j.pl.main n) 8) :
    CheckedArrives j.p s (NilAt 426 q v.g (storeLE 8 m (StackPush.slot j.pl.main n) ptr)) := by
  obtain ⟨run, base, idx, rfl, text⟩ := h
  have place : btcdAMD64DispatchOpcodeBase + 8656720#64 = btcdAMD64Barrier := by decide
  refine from_pc run.pc ?_
  x86_block text 417
  x86_norm [base, idx, octuple, row_words]
  rw [place, quiet, ite_eq_left (by decide)]
  refine ⟨flag, ?_⟩
  x86_block text 422
  x86_norm [base, idx, octuple, row_words, at_]
  refine store_next text ex row fun text => ?_
  x86_block text 426
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl,
    rfl⟩

/-- The code of OP_0 makes its first three stores. -/
private theorem empty_first (h : AtBlock j v 61 s) (text : Linked j.p v.I s.mem
      (btcdAMD64DispatchOpcodeBase, btcdAMD64DispatchOpcode)) {n : Nat}
    (w : PushSpot j.p s.mem j.pl.vm j.pl.main j.pl.rows n) (sp : v.a.sp - word 104 = q) :
    CheckedArrives j.p s (RowFilled 195 2 1 q v.g j.pl.main n
      (storeLE 8 (storeLE 8 (storeLE 8 s.mem (j.pl.vm + 296#64) (word (n + 1)))
        (StackPush.slot j.pl.main n + 8#64) 0) (StackPush.slot j.pl.main n + 16#64) 0)) := by
  have vm := h.args.1
  have ex := text.1
  have text := text.2.2
  dsimp only at text ex
  obtain ⟨⟨r288, r296, r304⟩, ⟨h288, h296, h304⟩, space, wide, count, row, -, -⟩ := w
  have one : word n + 1#64 = word (n + 1) := (BitVec.ofNat_add n 1).symm
  refine from_pc h.run.pc ?_
  x86_block text 166
  x86_norm [vm, h288, h296, h304, one]
  refine ⟨r304, r296, r288, ?_⟩
  rw [ite_eq_left (fits_array space wide)]
  x86_block text 177
  x86_norm [vm, triple, octuple, row_words]
  refine store_next text ex count fun text => ?_
  x86_block text 186
  x86_norm [vm, triple, octuple, row_words]
  refine store_next text ex (row 8 (by decide)) fun text => ?_
  x86_block text 195
  x86_norm [vm, triple, octuple, row_words]
  refine store_next text ex (row 16 (by decide)) fun text => ?_
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, h.run.stack.trans sp, h.run.thread, h.run.low,
    h.run.high⟩, rfl, rfl, rfl, text⟩

/-- The code of OP_0 stores the pointer. -/
private theorem empty_last {n : Nat} {m : Memory} (ex : UserSpan j.p.executable
      btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (h : RowFilled 195 2 1 q v.g j.pl.main n m s)
    (flag : UserSpan j.p.readable btcdAMD64Barrier 4) (quiet : readLE m btcdAMD64Barrier 4 = 0)
    (row : UserSpan j.p.writable (StackPush.slot j.pl.main n) 8) :
    CheckedArrives j.p s (NilAt 230 q v.g (storeLE 8 m (StackPush.slot j.pl.main n) 0)) := by
  obtain ⟨run, base, idx, rfl, text⟩ := h
  have place : btcdAMD64DispatchOpcodeBase + 8656720#64 = btcdAMD64Barrier := by decide
  refine from_pc run.pc ?_
  x86_block text 217
  x86_norm [base, idx, octuple, row_words]
  rw [place, quiet, ite_eq_left (by decide)]
  refine ⟨flag, ?_⟩
  x86_block text 226
  x86_norm [base, idx, octuple, row_words]
  refine store_next text ex row fun text => ?_
  x86_block text 230
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl,
    rfl⟩

/-- The code of a data push stores the slice in the registers. -/
theorem push_bytes (h : AtBlock j v 236 s) (text : Linked j.p v.I s.mem
      (btcdAMD64DispatchOpcodeBase, btcdAMD64DispatchOpcode)) {n : Nat}
    (w : PushSpot j.p s.mem j.pl.vm j.pl.main j.pl.rows n) :
    CheckedArrives j.p s (NilAt 426 (v.a.sp - word 104) v.g
      (StackPush.write s.mem j.pl.vm j.pl.main n v.data.ptr (word v.data.bytes.length)
        (word v.data.cap))) := by
  refine arrives_bind (bytes_first h text w rfl) fun t ⟨ptr, at_⟩ => ?_
  rw [← push_stores]
  exact bytes_last text.1 at_ ptr w.flag (w.quiet _ _) (w.first)

/-- The code of OP_0 stores the empty slice. -/
theorem push_empty (h : AtBlock j v 61 s) (text : Linked j.p v.I s.mem
      (btcdAMD64DispatchOpcodeBase, btcdAMD64DispatchOpcode)) {n : Nat}
    (w : PushSpot j.p s.mem j.pl.vm j.pl.main j.pl.rows n) :
    CheckedArrives j.p s (NilAt 230 (v.a.sp - word 104) v.g
      (StackPush.write s.mem j.pl.vm j.pl.main n 0 0 0)) := by
  refine arrives_bind (empty_first h text w rfl) fun t at_ => ?_
  rw [← push_stores]
  exact empty_last text.1 at_ w.flag (w.quiet _ _) (w.first)

/-- The end of a block that works on the main stack and returns nil. -/
theorem AtLeave.stack {rule : StackRule} {back n : Nat} {t : State} {heap : Memory}
    (resumes : Resumes back n) (at_ : NilAt back (v.a.sp - word 104) v.g heap t)
    (given : Given (j.under 104) v s.mem) (same : OnStack j.ctx v.op rule)
    (done : StackAfter (j.under 104) v s.mem (rule v.data.bytes v.st.stack) 0 heap) :
    AtLeave j v s t := by
  refine ⟨back, n, resumes, at_.1, ?_⟩
  rw [at_.2.1, at_.2.2]
  exact OnStack.after (j := j.under 104) same given done

/-- The dispatcher pushes the bytes of a data push. -/
theorem dispatch_data (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (quiet : ∀ I m, j.extra I m → Quiet j.p I m) (small : op.toNat ≤ 78) :
    Handles (j.under 104) lib btcdAMD64DispatchOpcodeBase dispatchArgs op := by
  have at_ := (data_opcode small).1
  by_cases zero : op.toNat = 0
  · rw [ite_eq_left zero] at at_
    refine dispatch_inline known at_ fun v s same h => ?_
    subst same
    obtain ⟨items, eq, stack, few⟩ := h.given.items
    have few : items.length < j.pl.rows := by rw [adds_data small] at few; exact few
    have spot := pushSpot h (quiet _ _ h.given.extra) stack few
    refine .block (push_empty h (known _ _ h.given.extra).code spot) fun t out => .done ?_
    have b := h.given.body (size := 104) (args := 40) (d := j.need) (by
      have : j.need + 104 ≤ v.a.depth := h.given.area.1
      omega) (by decide) fun _ h => h
    obtain ⟨b, push⟩ := b.write (x := ⟨0, 0, []⟩) stack few
      ⟨⟨by simp, by simp⟩, by simp, by simp, by simp, by simp⟩ rfl (by decide)
    have done := b.pushed (j := j.under 104) (Nat.zero_le _) eq push
    refine .stack (n := 0) (by decide +kernel) out h.given (data_rule _ small) ?_
    rw [h.given.plain (.inl (UInt8.toNat_inj.mp zero))]
    exact done
  rw [ite_eq_right zero] at at_
  refine dispatch_inline known at_ fun v s same h => ?_
  subst same
  obtain ⟨items, eq, stack, few⟩ := h.given.items
  have few : items.length < j.pl.rows := by rw [adds_data small] at few; exact few
  have spot := pushSpot h (quiet _ _ h.given.extra) stack few
  refine .block (push_bytes h (known _ _ h.given.extra).code spot) fun t out => .done ?_
  have b := h.given.body (size := 104) (args := 40) (d := j.need) (by
    have : j.need + 104 ≤ v.a.depth := h.given.area.1
    omega) (by decide) fun _ h => h
  obtain ⟨b, push⟩ := b.write (x := v.data) stack few
    h.given.data rfl (by decide)
  have done := b.pushed (j := j.under 104) (Nat.zero_le _) eq push
  exact .stack (n := 0) (by decide +kernel) out h.given (data_rule _ small) done

end BtcLean.Impl.ISA.X86.Loop
