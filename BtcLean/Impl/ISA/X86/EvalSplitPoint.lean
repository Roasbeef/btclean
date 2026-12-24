import BtcLean.Impl.ISA.X86.EvalSplitRead

/-!
  # The locking read at the x86-64 interpreter dispatch

  At the first iteration of a new script, zero is the opcode
  position regardless of the number of earlier stack items.
  Preserve the stack while the new reader allocates a buffer.

  Checked claims:
  * The first read on a represented nonempty stack reaches +533.
  * The stack depth, index zero and cursor after the actual token
    are represented separately.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Split

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)
open StackItems (Items Owned withItems)
open Sequence (Point Frame Stack occupied protect inserting)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs err ret canary fn old ptr buf data stop fresh cursor : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {op : UInt8} {tail bytes rest program : List UInt8} {token : Script.Token}
  {items : Items} {cap count k n : Nat}

/-- An existing nonempty stack and its array are separate from the
new execution record and reader scratch. -/
structure Prior (p : Permissions) (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (low err old : Word) (count : Nat) (items : Items) : Prop where
  /-- The earlier stack is nonempty. -/
  depth : 0 < items.length
  /-- Every payload fits the array. -/
  bound : items.length ≤ count
  /-- The stack owns all earlier payloads and its array. -/
  stored : Appended p live m old count items
  /-- The main vector points to this exact array. -/
  head : Output.Header m (r 7) old (old + word (24 * items.length)) (old + word (24 * count))
  /-- Reader scratch is reserved outside heap storage. -/
  scratch : Span live low 136
  /-- The execution record stays separate from all stack allocations. -/
  record : Span live (r 9) 40
  /-- The current outputs cannot touch the main header. -/
  outside : Eval.Outside err (r 9) (r 7) 24

/-- The linked first read of a fresh script sees its opcode and
advances the cursor while preserving every existing item and the saved
arguments of the interpreter call. -/
theorem readWithInputs
    (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (env : Inputs p live m r base sp low fs err canary data (op :: tail).length)
    (prior : Prior p live m r low err old count items)
    (small : (op :: tail).length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length)
    (runtime : Payload.Runtime p (occupied live old count items) response base sp low
      ⟨base, r, f, m, fs⟩) :
    ∃ buf s heap,
      Allocated p (occupied live old count items) response base sp low buf token.data.length
        ⟨base, r, f, m, fs⟩ s ∧
      Point p live r m low sp fs err ret stop old count items buf token.data.length
        (base + 533) (data + word token.byteSize) 0 token.data s ∧
      s.regs 0 = 1 ∧ readLE s.mem (sp + 180#64) 4 = word token.opcode.toNat ∧
      ExitFrame p heap base sp fs ret err r ∧ InputSlots s.mem sp data (r 1) r := by
  have keep : ∀ a, live a → occupied live old count items a :=
    fun _ h => .inl (.inl h)
  have more := env.extend keep
  obtain ⟨buf, s, first, ⟨ops, position⟩, inputs, heap,
    ⟨pc, tls, regs, kept, yes, opcode, iter, alloc, reader⟩,
    before, exit, depth, active, minimal, last, slot, ver, refs⟩ :=
    firstWithInputs (f := f) prog more small parse pos runtime
  have frame := readFrame (token := token) more off first before exit kept refs depth ops
    minimal last slot ver
  have state : Frame p live r m low sp fs err ret stop s.mem :=
    { frame with
      prior := fun _ _ field =>
        frame.prior _ _ ⟨field.1.mono keep, field.2⟩
      mapped := fun image ex span => frame.mapped image ex (span.mono keep) }
  have main := env.copy.output
  have outside := Output.narrow env.reserved.away.flip (show 1848 ≤ 1856 by decide)
  refine ⟨buf, s, heap, first, ⟨pc, tls, regs, state,
    readStack env prior.scratch prior.record prior.stored prior.depth prior.bound
      before kept alloc, ?_, reader, iter, position, active⟩, yes, opcode, exit, inputs⟩
  apply prior.head.after
  intro i hi
  exact (kept.external ((main.1.mono keep).field i 8 hi)
    (main.2.2.2.field i 8 hi) (outside.field i 8 hi)).trans
      ((before _ _ (outside.field i 8 hi)).trans (pending_read _ (prior.outside.field i 8 hi)))

/-- The first read of a fresh script preserves every existing item. -/
theorem read
    (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (env : Inputs p live m r base sp low fs err canary data (op :: tail).length)
    (prior : Prior p live m r low err old count items)
    (small : (op :: tail).length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length)
    (runtime : Payload.Runtime p (occupied live old count items) response base sp low
      ⟨base, r, f, m, fs⟩) :
    ∃ buf s heap,
      Allocated p (occupied live old count items) response base sp low buf token.data.length
        ⟨base, r, f, m, fs⟩ s ∧
      Point p live r m low sp fs err ret stop old count items buf token.data.length
        (base + 533) (data + word token.byteSize) 0 token.data s ∧
      s.regs 0 = 1 ∧ readLE s.mem (sp + 180#64) 4 = word token.opcode.toNat ∧
      ExitFrame p heap base sp fs ret err r := by
  obtain ⟨buf, s, heap, first, point, yes, opcode, exit, _⟩ :=
    readWithInputs prog env prior small off parse pos runtime
  exact ⟨buf, s, heap, first, point, yes, opcode, exit⟩

end BtcLean.Impl.ISA.X86.Eval.Payload.Split
