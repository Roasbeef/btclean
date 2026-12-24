import BtcLean.Impl.ISA.RV64.VerifyStackContext

/-!
  # A locking script that pushes one item and runs an opcode

  P2PK locking scripts push a public key and then run OP_CHECKSIG. This
  module follows the locking interpreter through the push and up to the
  handler of the opcode, on top of any legal inherited stack.

  Checked claims:
  * The push reads the item into a new buffer and copies it to the stack.
  * The opcode is read, charged and dispatched to its linked handler.
  * The stack then holds the inherited items and the pushed item.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Flags)
open SequencePool (headers Earlier reader)
open StackItems (Items)
open Eval (chargedOffset charged DispatchRegs)
open Eval.Payload (Allocated)
open Eval.Payload.Sequence (Place Position Source protect retain)
open VerifySequenceFixture (regs kept)
open VerifySequencePool (permissions respond index)
open VerifyWitness (sp away)
open Verify (child)

set_option maxRecDepth 65536

variable {s t z : State} {sig tail rest : List UInt8} {flags : Flags} {op code : UInt8}
  {tokens : List Script.Token} {token : Script.Token} {array : Word} {capacity : Nat}
  {items : Items}

/-- The run of the locking interpreter from its entry `t` to the handler of
the opcode after the first push. -/
structure Handled (items : Items) (array : Word) (capacity : Nat) (program : List UInt8)
    (token : Script.Token) (code : UInt8) (fresh ptr : Word) (room : Nat) (t z : State) :
    Prop where
  /-- The reader allocates its buffer, the push copies the item, and the
  second read and the dispatch run without further requests. -/
  path : ∃ a b c, Allocated permissions (protect lockLive items array capacity) respond
      (0 + coreRV64EvalScriptBase) (child sp) (reader token.data.length) token.data.length t a ∧
    Place permissions (retain lockLive items (reader token.data.length) token.data.length)
      respond (0 + coreRV64EvalScriptBase) 0x5300 array fresh (reader token.data.length) ptr
      items.length capacity room token.data.length a b ∧
    Returns permissions b (· = c) ∧ CheckedTrace permissions c z ∧
    Position permissions lockLive (0 + coreRV64EvalScriptBase) (child sp) 0x6028 0xc0ffee
      (0x10000 + word program.length) t.regs t.mem (items ++ [(ptr, token.data)]) fresh room
      (reader token.data.length) token.data.length (0x10000 + word token.byteSize + 1) c 1 ∧
    readLE c.mem (child sp + 204) 4 = word code.toNat ∧
    z.mem = charged c.mem (child sp) 0 ∧ DispatchRegs code 0 c.regs z.regs
  /-- Control is at the handler that the linked table names. -/
  pc : z.pc = 0 + coreRV64EvalScriptBase + chargedOffset code

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every locking script that starts with a nonempty push and an ordinary
opcode reaches the opcode's handler with the pushed item on the stack. -/
theorem AtLock.handled (h : AtLock flags sig (op :: tail) tokens array capacity items t)
    (seq : Spend.PushSequence sig tokens) (limit : tokens.length < 1000)
    (small : (op :: tail).length ≤ 10000)
    (parse : Script.Token.read op tail = some (token, code :: rest))
    (plain : Script.Token.read code rest = some (⟨code, []⟩, rest))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (mark : items.length ≠ capacity → index t.mem = items.length)
    (high : 96 < code.toNat) (ordinary : code.toNat ≠ 171) :
    ∃ fresh ptr room z,
      Handled items array capacity (op :: tail) token code fresh ptr room t z := by
  have ctx := h.context small (by simp)
  have table := h.table small
  obtain ⟨len, early, rfl, most, prior⟩ := h.inherited seq limit.le small
  obtain ⟨target, regs, mem⟩ := t
  have loc := h.call.1
  dsimp only at loc
  subst loc
  have script : regs 11 = VerifySequenceFixture.regs 11 := h.call.2.2.2.1
  have dst : regs 10 = sp + 56 := h.call.2.2.1
  obtain ⟨buf, a, alloc, pc, ok, opcode, vec, state⟩ :=
    ctx.firstWithStack prior parse pos (VerifySequencePool.allocator (cap := 0)
      (below_reader early (by omega) most) (by decide) _ _)
  obtain ⟨rfl, same⟩ := VerifySequencePool.readerAddress alloc bound
  have src : Source permissions lockLive (child sp) (0x10000 + word (op :: tail).length) regs mem
      0x10000 (op :: tail) :=
    ⟨ctx.prog.view, ctx.env.script, ctx.readable, ctx.prog.reader.script.1,
      ctx.prog.script, ctx.away⟩
  have suffix := src.drop parse
  have member : token ∈ Script.Token.readAll (op :: tail) := by
    rw [Script.Token.readAll_of_read_some parse]
    simp
  obtain ⟨fresh, room, ptr, b, place, location, after⟩ :=
    state.insert ctx pc ok opcode vec (le_refl _) (by omega) (Nat.zero_le _) suffix parse member
      pos bound (insertion early (by omega) most bound bound fun spare => same.trans (mark spare))
  rw [Eval.Payload.Sequence.nextPC, ite_eq_right (List.cons_ne_nil _ _)] at location
  obtain ⟨before, c, run, ret, step, at', yes, byte, empty, there⟩ :=
    after.readOpcode ctx (by dsimp only; rw [script]; exact (kept (by decide)).mono moreLive)
      (by dsimp only; rw [script]; exact away (by decide))
      (by dsimp only; rw [script, dst]; exact away (by decide))
      location suffix plain
  obtain ⟨z, trace, handler, change, held⟩ :=
    there.dispatch ctx table at' yes byte empty high ordinary
  exact ⟨fresh, ptr, room, z, ⟨a, b, c, alloc, place, ⟨before, c, run, ret, step, rfl⟩, trace,
    there, byte, change, held⟩, handler⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
