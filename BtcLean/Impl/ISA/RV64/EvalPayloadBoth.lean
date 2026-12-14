import BtcLean.Impl.ISA.RV64.EvalPayloadGrow

/-!
  # Two RV64 token reads with arbitrary second payload size

  The second reader may keep the existing buffer or replace it.
  Only the larger payload needs another allocation and sized delete.
  The result includes the original stack header and element, the
  reader result, the capacity and all checked instruction paths.

  Checked claims:
  * For any suffix after the first nonempty push, the linked interpreter
    reaches the second result test with a buffer of the larger length.
  * A second allocation is required precisely on the growth branch.
  * The reader returns the exact token or malformed read result and
    cannot overwrite the first stack item.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias fn sp guard canary data stop : Word} {r : Nat → Word} {m : Memory}
  {token : Script.Token} {op next : UInt8} {tail rest : List UInt8}

/-- The second reader needs the allocator contract only for a reached
call with insufficient capacity. Its old allocation may be overwritten
on release. Both stack allocations are live. -/
def Growth (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp : Word) (cap n : Nat) (start : State) : Prop :=
  cap < n → ∀ buf fresh ptr entry copied loop call,
    Allocated p live response base sp buf cap start entry →
    Insertion p live response base fn sp buf fresh ptr cap entry copied →
    Heap.Fresh live p.readable p.writable 0 0 buf cap →
    StackMove.Allocation (withBuffer live buf cap) p fresh →
    Heap.Fresh (StackCopy.withHeader (withBuffer live buf cap) fresh)
      p.readable p.writable 0 0 ptr cap →
    CheckedTrace p copied loop → loop.pc = base + 372 →
    CheckedTrace p loop call → ReaderCall base loop.regs loop.mem call →
    GetOp.Allocator response (withStack live fresh ptr cap) p.readable p.writable
      (base + 0xa50a) (sp + -112) buf cap call

/-- With enough capacity the second read executes only checked steps.
Otherwise its checked return follows a fresh allocation and release. -/
def SecondPath (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp old : Word) (cap : Nat) (dest : Word) (n : Nat) (call t : State) : Prop :=
  if n ≤ cap then
    dest = old ∧ Heap.Fresh live p.readable p.writable 0 0 old cap ∧
    ∃ before, CheckedTrace p call before ∧ (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧
      CheckedStep p before t
  else
    Replaces p live response base sp old cap dest n call t ∧
    Heap.Fresh live p.readable p.writable old cap dest n

/-- Starting at the interpreter entry, a first legal nonempty push
followed by any nonempty suffix reaches the second reader result test.
The data capacity is the maximum of the two payload lengths. -/
theorem second
    (prog : Program p m (bias + coreRV64EvalScriptBase) sp guard canary r data stop (op :: tail))
    (env : Inputs p live m (bias + coreRV64EvalScriptBase) sp guard data (op :: tail).length)
    (copy : Eval.Copy.Inputs p live m r (bias + coreRV64EvalScriptBase) sp guard canary)
    (maximum : Span live (bias + coreRV64EvalScriptBase + -0x4b752 + 0x2f9a5a#64)
      coreRV64VectorMax.size)
    (readable : Span p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000) (off : r 12 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (runtime : Runtime p live response (bias + coreRV64EvalScriptBase) sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩)
    (allocations : Allocations p live response (bias + coreRV64EvalScriptBase) sp
      token.data.length ⟨bias + coreRV64EvalScriptBase, r, m⟩)
    (lib : Library p live response bias fn sp r m token.data.length)
    (object : Span live (r 11) 32) (low : DisjointRead (sp + -112) 112 (r 11) 32)
    (stack : DisjointRead (r 10) 24 (r 11) 32)
    (away : DisjointRead (r 10) 24 data (op :: tail).length)
    (growth : Growth p live response (bias + coreRV64EvalScriptBase) fn sp token.data.length
      (Output.payload (next :: rest)).length ⟨bias + coreRV64EvalScriptBase, r, m⟩) :
    let base := bias + coreRV64EvalScriptBase
    let cap := token.data.length
    let n := (Output.payload (next :: rest)).length
    ∃ buf fresh ptr entry copied loop call dest t,
      Allocated p live response base sp buf cap ⟨base, r, m⟩ entry ∧
      Insertion p live response base fn sp buf fresh ptr cap entry copied ∧
      Heap.Fresh live p.readable p.writable 0 0 buf cap ∧
      StackMove.Allocation (withBuffer live buf cap) p fresh ∧
      Heap.Fresh (StackCopy.withHeader (withBuffer live buf cap) fresh)
        p.readable p.writable 0 0 ptr cap ∧
      CheckedTrace p copied loop ∧
      Following p live base sp guard canary (data + word token.byteSize) stop
        buf fresh ptr r token.data m loop ∧
      ScriptRange loop.mem (data + word token.byteSize) stop (next :: rest) ∧
      EndAt loop.mem (r 11) stop ∧ CheckedTrace p loop call ∧
      ReaderCall base loop.regs loop.mem call ∧
      SecondPath p (withStack live fresh ptr cap) response base sp buf cap dest n call t ∧
      ReadBack p live base sp guard canary (data + word token.byteSize) stop dest fresh ptr
        (max cap n) r token.data (next :: rest) m t := by
  obtain ⟨buf, fresh, ptr, entry, copied, loop, call, first, calls, reader, alloc, storage,
    trace, state, view, endAt, invoke, args, code⟩ :=
    secondReader prog env copy maximum readable small off parse pos size runtime allocations
      lib object low stack away
  by_cases fits : (Output.payload (next :: rest)).length ≤ token.data.length
  · obtain ⟨before, t, run, ret, step, checked⟩ :=
      state.readFits prog env copy readable parse view args code reader alloc storage fits
    refine ⟨buf, fresh, ptr, entry, copied, loop, call, buf, t, first, calls, reader, alloc,
      storage, trace, state, view, endAt, invoke, args, ?_, ?_⟩
    · rw [SecondPath, ite_eq_left fits]
      exact ⟨rfl, (stackLive reader alloc storage).2.2, before, run, ret, step⟩
    · rw [max_eq_left fits]
      exact checked
  · have large := Nat.lt_of_not_le fits
    have allocator := growth large buf fresh ptr entry copied loop call first calls reader alloc
      storage trace state.1 invoke args
    obtain ⟨dest, t, run, space, checked⟩ :=
      state.grow prog env copy readable parse view args code first calls trace reader alloc
        storage large allocator
    refine ⟨buf, fresh, ptr, entry, copied, loop, call, dest, t, first, calls, reader, alloc,
      storage, trace, state, view, endAt, invoke, args, ?_, ?_⟩
    · rw [SecondPath, ite_eq_right fits]
      exact ⟨run, space⟩
    · rw [max_eq_right large.le]
      exact checked

end BtcLean.Impl.ISA.RV64.Eval.Payload
