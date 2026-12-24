import BtcLean.Impl.ISA.X86.VerifyStackRegion
import BtcLean.Impl.ISA.X86.EvalPayloadInherited
import BtcLean.Impl.ISA.X86.VerifyDupPool

/-!
  # A pushed key and OP_CHECKSIG on any x86-64 stack

  P2PK locking scripts push a public key and then run OP_CHECKSIG. This
  module follows the locking interpreter through the push and up to the
  opcode's handler, on top of any legal inherited stack.

  Checked claims:
  * The push reads the key into a new buffer and copies it to the stack.
  * The opcode is read, charged and dispatched to its linked handler.
  * The stack then holds the inherited items and the key.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (headers Earlier reader)
open Core.SplitScript (src)
open VerifyWitness (low)
open KeyHash (flagMemory flagRegisters)
open StackItems (Items)
open Eval (InputSlots)
open Eval.Payload (Allocated)
open Eval.Payload.Sequence (Point Placed inserting)

variable {flags : Script.Flags} {sig tail rest : List UInt8} {op : UInt8}
  {capacity : Nat} {items : Items} {m : Memory} {empty : Bool} {s : State}
  {token : Script.Token} {pk : List UInt8}

/-- The run of the locking interpreter from its entry `s` to the handler of
OP_CHECKSIG after the first push. -/
structure Handled (flags : Script.Flags) (pk : List UInt8) (token : Script.Token)
    (capacity : Nat) (items : Items) (next : Nat) (s c z : State) : Prop where
  /-- The reader allocates its buffer, the push copies the key, and the second
  read runs without further requests. -/
  path : ∃ a b, Allocated permissions
      (Eval.Payload.Sequence.occupied lockLive (headers capacity) capacity items) respond
      (0 + coreAMD64EvalScriptBase) sp low (reader token.data.length) token.data.length s a ∧
    Placed permissions (inserting lockLive (reader token.data.length) token.data.length items)
      respond 0 move sp low 0x6000 (s.regs 7) (headers capacity) (headers next)
      (reader token.data.length) (Core.SequencePool.payload items.length) items.length capacity next
      token.data.length a b ∧
    CheckedTrace permissions b c
  /-- The opcode is read and the key is on the stack. -/
  point : Point permissions lockLive s.regs s.mem low sp 0x6000 (registers 9)
    (0 + coreAMD64VerifyScriptBase + 523) (data + word pk.length) (headers next) next
    (items ++ [(Core.SequencePool.payload items.length, token.data)]) (reader token.data.length)
    token.data.length (0 + coreAMD64EvalScriptBase + 533) (data + word token.byteSize + 1) 1 [] c
  /-- The opcode slot of the frame holds OP_CHECKSIG. -/
  code : readLE c.mem (sp + 180#64) 4 = 172
  /-- The dispatch runs after that read. -/
  dispatch : CheckedTrace permissions c z
  /-- Control is at the handler that the linked table names. -/
  pc : z.pc = coreAMD64EvalScriptBase + 3420
  /-- The thread base is unchanged. -/
  tls : z.fsBase = 0x6000
  /-- The script register and interpreter frame survive. -/
  regs : Eval.Live sp (s.regs 6) z.regs
  /-- RSI distinguishes OP_CHECKSIG from OP_CHECKSIGVERIFY. -/
  opcode : z.regs 6 = 172
  /-- The count update is the only write of the dispatch. -/
  mem : z.mem = Eval.charge c.mem sp
  /-- One opcode has been charged. -/
  count : (readLE z.mem (sp + 100#64) 4).truncate 32 = 1
  /-- The checker, execution data, script start and flags are saved. -/
  slots : InputSlots z.mem sp data (s.regs 1) s.regs
  /-- The pool has issued one more payload. -/
  supply : Supply z.mem (items.length + 1)
  /-- The header array still fits the pool. -/
  most : next ≤ 2000

/-- The verifier's stack is legal for a fresh locking script. -/
theorem Lock.prior (h : Lock flags pk capacity items m s) (early : Earlier live items)
    (small : items.length ≤ 1000) (bound : capacity ≤ 2000) :
    Eval.Payload.Split.Prior permissions lockLive s.mem s.regs low (registers 9)
      (headers capacity) capacity items := by
  have stack := lockedStack early small bound h.main
  obtain ⟨_, _, _, _, _, dst, _, _, _, _, record, _⟩ := h.call
  refine ⟨List.length_pos_of_ne_nil stack.nonempty, stack.fits, stack.storage, ?_,
    (held (by decide)).mono moreLive, ?_, ?_⟩
  · rw [dst]
    exact stack.header
  · rw [record]
    exact (held (by decide)).mono moreLive
  rw [dst, record]
  exact ⟨separate (by decide) (by decide) (by decide), separate (by decide) (by decide) (by decide),
    fun _ => separate (by decide) (by decide) (by decide)⟩

/-- Every locking script that pushes a nonempty key and runs OP_CHECKSIG
reaches the opcode's handler with the key on the stack. -/
theorem Lock.handled
    (h : Lock flags (op :: tail) capacity items (flagMemory m empty sig (op :: tail)) s)
    (early : Earlier live items) (few : items.length < 1000) (bound : capacity ≤ 2000)
    (small : (op :: tail).length ≤ 10000)
    (parse : Script.Token.read op tail = some (token, [172]))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520) :
    ∃ next c z, Handled flags (op :: tail) token capacity items next s c z := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have prog := h.program
  have env : Eval.Payload.Inputs permissions lockLive s.mem s.regs (0 + coreAMD64EvalScriptBase)
    sp low 0x6000 (registers 9) 0xc0ffee data (op :: tail).length := h.inputs.extend moreLive
  have prior := h.prior early few.le bound
  have start : (⟨0 + coreAMD64EvalScriptBase, s.regs, s.flags, s.mem, 0x6000⟩ : State) = s := by
    have pc := h.call.1
    rw [eval_location] at pc
    rw [← pc, ← h.call.2.1]
  have policy : (s.regs 2).truncate 32 &&& 64 = 0 := by
    rw [h.call.2.2.2.2.2.2.2.1]
    exact (KeyHash.flagRegisters.push flags).2.1
  have object : Eval.Numeric.Outside lockLive low (s.regs 7) (s.regs 6) 32 := by
    rw [h.call.2.2.2.2.2.1, h.call.2.2.2.2.2.2.1]
    change Eval.Numeric.Outside lockLive low (sp + 1984) (registers 6) 32
    exact ⟨(held (by decide)).mono moreLive, separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide)⟩
  obtain ⟨buf, a, _, alloc, point, yes, opcode, _, slots⟩ :=
    Eval.Payload.Split.readWithInputs (f := s.flags) prog env prior small policy parse pos
      (reader_runtime early few.le bound _)
  rw [start] at alloc
  obtain ⟨rfl, supply⟩ := h.supply.reader size alloc
  have now : Eval.Payload.Inputs permissions lockLive a.mem s.regs
      (0 + coreAMD64EvalScriptBase) sp low 0x6000 (registers 9) 0xc0ffee data
      (op :: tail).length := by
    simpa [word] using point.frame.inputs prog env
      (show 0 + (op :: tail).length ≤ (op :: tail).length by omega)
  obtain ⟨array, next, ptr, b, placed, ready, pushed, writes⟩ :=
    Eval.Payload.Sequence.place point prog now parse yes opcode few.le ⟨pos, size, le_rfl⟩
      (insertion supply early few.le bound size size)
  obtain ⟨rfl, most, rfl, stock⟩ := supply.placed few.le bound rfl placed
  have whole : Eval.Payload.Sequence.Suffix data (op :: tail) data (op :: tail) :=
    ⟨0, by simp [word], by simp, rfl⟩
  have last : Script.Token.read 172 [] = some (⟨172, []⟩, []) := by decide +kernel
  obtain ⟨c, more, at', ok, code, kept⟩ :=
    pushed.next prog env object ready few le_rfl (whole.drop parse) last rfl
      (Eval.Payload.Sequence.slots_after slots fun off j lo hi _ =>
        writes.slot now off j (by omega) (by omega))
  obtain ⟨table, apart, gap, _⟩ :=
    DupTable.atCall (r := flagRegisters flags) (Dup.tableFor (sig := sig) small) h.frame.1 h.call
  have region : Eval.Numeric.Outside lockLive low (s.regs 7)
      (0 + coreAMD64EvalScriptBase + 1094 + 0x45e312#64) coreAMD64EvalDispatch.size := by
    rw [h.call.2.2.2.2.2.1]
    exact ⟨(held (by decide +kernel)).mono moreLive, gap,
      separate (by decide) (by decide +kernel) (by decide +kernel)⟩
  obtain ⟨z, run, pc, tls, regs, rsi, mem, count⟩ :=
    at'.dispatch (i := 93) (off := 3420) prog env ok code (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) region apart table (readable (by decide))
  refine ⟨next, c, z, ⟨a, b, alloc, placed, more⟩, at', code, run, pc, tls,
    regs, rsi, mem, count, ?_,
    (stock.path more).path run, most⟩
  rw [mem, Eval.charge]
  refine Eval.Payload.Sequence.slots_after kept fun off j lo hi gap => ?_
  refine DisjointRead.read_store (DisjointRead.atOffsets sp ?_) _ _
  intro i
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  norm_num
  omega

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
