import BtcLean.Impl.ISA.RV64.EvalPayloadResume
import BtcLean.Script.Interpreter.Properties

/-!
  # A nonempty single-push program in the pinned RV64 interpreter

  The reader allocates its own buffer. The copy constructor allocates
  the stack element and its contents. The interpreter releases just
  the first allocation and leaves the stack copy for VerifyScript.

  Checked claims:
  * The real instruction path for one push of 1 to 520 bytes returns
    successfully with one new element, including nonminimal encodings
    when minimal-data policy is off.
  * The stack data equals the result of the independent base evaluator.
  * All three allocation requests, the conditional bulk copy and
    the sized delete are present in the execution.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias fn base sp guard canary data stop ptr buf fresh : Word} {n : Nat}
  {r : Nat → Word} {m : Memory} {s t : State} {token : Script.Token}
  {op : UInt8} {tail : List UInt8}

/-- The stack constructor may obtain its two allocations only after
the reader allocated the source and reached the stack helper. -/
def Allocations (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp : Word) (n : Nat) (start : State) : Prop :=
  ∀ buf s, Allocated p live response base sp buf n start s →
    s.pc = base + -0x4b752 → Heap.Fresh live p.readable p.writable 0 0 buf n →
    StackCopy.Runtime p (withBuffer live buf n) response (base + -0x4b752) (sp + -112) s ∧
      StackCopy.DataRuntime p (withBuffer live buf n) response (base + -0x4b752) (sp + -112) n s

/-- The release contract applies to the reached reader allocation
after stack insertion, leaving the two new allocations protected. -/
def Cleanup (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp : Word) (n : Nat) (start : State) : Prop :=
  ∀ buf fresh ptr s t, Allocated p live response base sp buf n start s →
    Insertion p live response base fn sp buf fresh ptr n s t →
    Heap.Fresh live p.readable p.writable 0 0 buf n →
    StackMove.Allocation (withBuffer live buf n) p fresh →
    Heap.Fresh (StackCopy.withHeader (withBuffer live buf n) fresh)
      p.readable p.writable 0 0 ptr n →
    Span (fun a => ¬retained live sp fresh ptr n a) buf n →
    Span (fun a => ¬retained live sp fresh ptr n a) (sp + -112) 112 →
    Releases p (retained live sp fresh ptr n) response base sp buf n t

/-- The execution contains the reader allocation, the two constructor
allocations, the length-dependent copy, the linked helper return and
the release of the reader's own allocation. -/
def Calls (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp buf fresh ptr : Word) (n : Nat) (s t : State) : Prop :=
  ∃ entry copied, Allocated p live response base sp buf n s entry ∧
    Insertion p live response base fn sp buf fresh ptr n entry copied ∧
    ViaDelete p (retained live sp fresh ptr n) response base sp buf n copied t

/-- With minimal-data policy off and a null initial stack, the linked
base interpreter runs one nonempty push within the element limit. It
returns true with the copied bytes and restores the caller. -/
theorem returns_single
    (prog : Program p m (bias + coreRV64EvalScriptBase) sp guard canary r data stop (op :: tail))
    (env : Inputs p live m (bias + coreRV64EvalScriptBase) sp guard data (op :: tail).length)
    (copy : Eval.Copy.Inputs p live m r (bias + coreRV64EvalScriptBase) sp guard canary)
    (maximum : Span live (bias + coreRV64EvalScriptBase + -0x4b752 + 0x2f9a5a#64)
      coreRV64VectorMax.size)
    (readable : Span p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000) (off : r 12 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (runtime : Runtime p live response (bias + coreRV64EvalScriptBase) sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩)
    (allocations : Allocations p live response (bias + coreRV64EvalScriptBase) sp
      token.data.length ⟨bias + coreRV64EvalScriptBase, r, m⟩)
    (lib : Library p live response bias fn sp r m token.data.length)
    (cleanup : Cleanup p live response (bias + coreRV64EvalScriptBase) fn sp
      token.data.length ⟨bias + coreRV64EvalScriptBase, r, m⟩) :
    ∃ buf fresh ptr back,
      Calls p live response (bias + coreRV64EvalScriptBase) fn sp buf fresh ptr
        token.data.length ⟨bias + coreRV64EvalScriptBase, r, m⟩ back ∧
      StackMove.Allocation live p fresh ∧
      Heap.Fresh (StackCopy.withHeader live fresh) p.readable p.writable 0 0 ptr token.data.length ∧
      Returns p back (Success live r sp fresh ptr token.data m) := by
  obtain ⟨buf, ⟨pc, regs, mem⟩, first, state⟩ :=
    ready prog env copy maximum readable small off parse pos size runtime
  have loc := state.1
  dsimp only at loc
  subst pc
  have setup := state
  obtain ⟨_, _, _, dst, _, _, _, _, _, _, _, _, _, empty, reader, payload,
    inputs, heap, saved, frame, exit, kept⟩ := setup
  obtain ⟨header, bytes⟩ := allocations _ _ first rfl reader
  have bulk := lib.after first copy.copy.write frame kept.1 reader
  obtain ⟨fresh, ptr, t, calls, alloc, storage, filled⟩ :=
    insert inputs (dst.symm ▸ empty) payload reader pos size header bytes bulk
  have endAt : data + word token.byteSize = stop := by
    have count := (Script.Token.read_consumes parse).2.2.2
    rw [List.length_nil, Nat.add_zero] at count
    rw [count, ← prog.view.distance, BitVec.add_comm, BitVec.sub_add_cancel]
  have release := cleanup _ _ _ _ _ first calls reader alloc storage
    (freeReader alloc storage reader) (freeFrame alloc storage env.child)
  obtain ⟨back, via, ret⟩ := resume env copy prog.ready.text (deleteAt bias) endAt first state
    calls alloc storage filled release
  exact ⟨buf, fresh, ptr, back, ⟨_, _, first, calls, via⟩, freshPrior alloc (fun _ h => .inl h),
    freshPrior storage (fun _ h => h.imp_left .inl), ret⟩

open BtcLean.Script BtcLean.Script.Interpreter

/-- The base evaluator produces precisely the one-element stack encoded
by the returned object, for every flag and signature checker. -/
theorem Success.refines
    (ok : Success live r sp fresh ptr token.data m t)
    (parse : Token.read op tail = some (token, []))
    (small : (op :: tail).length ≤ 10000)
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (flags : Flags) (checker : SignatureChecker) :
    Script.eval flags .base checker 0 (op :: tail) [] = .ok [token.data] ∧
      Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds t.mem fresh ptr (ptr + word token.data.length) token.data := by
  refine ⟨?_, ok.2.2.2.1, ok.2.2.2.2.1⟩
  simp only [Script.eval, evalState]
  simp only [List.length_cons] at small
  rw [ite_eq_right (by simp; omega), run_cons_of_read _ parse,
    step_push (push parse pos) size rfl (by simp [ExecState.initial])]
  simp [run_nil, ExecState.initial, Except.map]

end BtcLean.Impl.ISA.RV64.Eval.Payload
