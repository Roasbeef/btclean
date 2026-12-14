import BtcLean.Impl.ISA.RV64.EvalPayloadRetained

/-!
  # The interpreter resumes after a growing second token

  Checked claims:
  * The second read allocates the exact new size and releases the old
    allocation before returning to the interpreter.
  * The same interpreter result predicate applies to both capacities.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m : Memory} {response : State → Option State}
  {base sp guard canary data stop buf fresh ptr fn : Word}
  {r : Nat → Word} {loop call entry copied : State} {op next : UInt8} {tail rest : List UInt8}
  {token : Script.Token}

/-- The reader's checked allocation, release and return use the same
old and new pointers as the two buffer headers. -/
def Replaces (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp old : Word) (cap : Nat) (dest : Word) (n : Nat) (call t : State) : Prop :=
  ∃ before, GetOp.ViaGrowth p live response (base + 0xa50a) (sp + -112)
      old cap dest n call before ∧
    (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧ CheckedStep p before t

/-- When the second token needs more room, the interpreter receives a
freshly allocated buffer while retaining the original stack item,
guard, references, execution counters and live caller bytes. -/
theorem Following.grow
    (state : Following p live base sp guard canary (data + word token.byteSize) stop
      buf fresh ptr r token.data m loop)
    (prog : Program p m base sp guard canary r data stop (op :: tail))
    (env : Inputs p live m base sp guard data (op :: tail).length)
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (readable : Span p.readable data (op :: tail).length)
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (view : ScriptRange loop.mem (data + word token.byteSize) stop (next :: rest))
    (args : ReaderCall base loop.regs loop.mem call)
    (code : Text.Mapped call.pc coreRV64GetOp call.mem)
    (first : Allocated p live response base sp buf token.data.length ⟨base, r, m⟩ entry)
    (insert : Insertion p live response base fn sp buf fresh ptr token.data.length entry copied)
    (trace : CheckedTrace p copied loop)
    (reader : Heap.Fresh live p.readable p.writable 0 0 buf token.data.length)
    (alloc : StackMove.Allocation (withBuffer live buf token.data.length) p fresh)
    (storage : Heap.Fresh (StackCopy.withHeader (withBuffer live buf token.data.length) fresh)
      p.readable p.writable 0 0 ptr token.data.length)
    (grow : token.data.length < (Output.payload (next :: rest)).length)
    (runtime : GetOp.Allocator response (withStack live fresh ptr token.data.length)
      p.readable p.writable (base + 0xa50a) (sp + -112) buf token.data.length call) :
    let more := withStack live fresh ptr token.data.length
    let n := (Output.payload (next :: rest)).length
    ∃ dest t, Replaces p more response base sp buf token.data.length dest n call t ∧
      Heap.Fresh more p.readable p.writable buf token.data.length dest n ∧
      ReadBack p live base sp guard canary (data + word token.byteSize) stop dest fresh ptr n
        r token.data (next :: rest) m t := by
  have original := state
  obtain ⟨_, ⟨top, _⟩, _, _, _, last, _, _, _, _, cur, _, _, vector, head, elem, effects,
    check, _⟩ := original
  rw [args.1, args.2.2.2.2.2.2.1] at code
  have count := (Script.Token.read_consumes parse).2.2.2
  have fits : token.byteSize + (next :: rest).length ≤ (op :: tail).length := by omega
  have read := readable.field _ _ fits
  have script := prog.script.1.field _ _ fits
  have below := prog.reader.script.1.field _ _ fits
  have byte : DataAccess p.readable (data + word token.byteSize) 1 :=
    ⟨by omega, by simpa using read.field 0 1 (by simp)⟩
  have ready : Reader p loop.mem base sp guard (data + word token.byteSize)
      (next :: rest).length :=
    ⟨code, prog.reader.exec, prog.reader.safe, clearSlots below script, byte,
      prog.reader.read, prog.reader.write,
      ⟨check.1, check.2.1, prog.reader.cell.2.2⟩, prog.reader.key⟩
  obtain ⟨_, _, old⟩ := stackLive reader alloc storage
  obtain ⟨dest, before, t, path, ret, step, addr, restored, held, space, bytes, result⟩ :=
    readLarger args top last prog.access prog.write prog.aligned prog.ready.exec.1
      ready view cur script prog.check.2.2.2.2.2.2.1 read (env.next first insert trace fits)
      old vector.1 grow runtime
  have keep := keptAfterRelease old held
  have fields : Kept live sp loop.mem t.mem := keep.prior fun _ h => .inl (.inl h)
  obtain ⟨stack, item⟩ := keptStack copy reader alloc storage head elem keep
  refine ⟨dest, t, ⟨before, path, ret, step⟩, space, state.recover prog env copy args addr
    restored fields bytes result stack item ?_⟩
  intro a k span low high away
  exact (fields.external span low high).trans (effects a k span low high away)

end BtcLean.Impl.ISA.RV64.Eval.Payload
