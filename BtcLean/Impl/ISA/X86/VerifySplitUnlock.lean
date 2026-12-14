import BtcLean.Impl.ISA.X86.VerifySplitInputs

/-!
  # Returning an arbitrary unlocking push to x86-64 VerifyScript

  The verifier's first return address is +324. The linked base
  interpreter allocates its reader and stack, copies the payload
  and releases the reader. Each service obligation starts from the
  actual checked call rather than an assumed interpreter result.

  Checked claims:
  * The first call returns successfully with its own copy of the
    single, nonempty payload, including zero-valued payloads.
  * Every executable image protected by the caller survives.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {op : UInt8} {tail bytes : List UInt8} {token : Script.Token}

/-- The service handles the unlocking reader, insertion and reader
release at a reached first call. -/
def UnlockPushHeap (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp low fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) (n : Nat) : Prop :=
  let eval := bias + coreAMD64EvalScriptBase
  let base := bias + coreAMD64VerifyScriptBase
  ∀ s, CheckedTrace p ⟨base, r, f, m, fs⟩ s → EvalCall base sp fs r 324 (r 7) 2176 s →
    Eval.Payload.Runtime p live response eval sp low s ∧
    Eval.Payload.Allocations p live response eval sp low n s ∧
    Eval.Payload.Cleanup p live response eval move sp low n s

/-- The unlocking interpreter returns to +324 after the reader,
insertion and reader cleanup. The outer header and copied bytes
remain separately allocated. -/
def UnlockPushed (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp low fs err buf fresh ptr : Word) (bytes : List UInt8) (s t : State) : Prop :=
  (∃ back last, Eval.Payload.Calls p live response (bias + coreAMD64EvalScriptBase)
    move sp low buf fresh ptr bytes.length s back ∧ CheckedTrace p back last ∧
    firstDecode (parcels last.mem last.pc) 15 = some (.ret, 1) ∧ CheckedStep p last t) ∧
  StackMove.Allocation live p fresh ∧
  StackCopy.DataAllocation (StackCopy.withHeader live fresh) p ptr bytes.length ∧
  Eval.Payload.Success live s.regs sp low fs err (bias + coreAMD64VerifyScriptBase + 324)
    fresh ptr bytes s.mem t

/-- The reader, insertion, release and checked RET preserve every
live executable image. -/
theorem UnlockPushed.mapped {a err : Word} {code : Array (BitVec 8)}
    (h : UnlockPushed p live response bias move sp low fs err buf fresh ptr bytes s t)
    (write : UserSpan p.writable (low + 16) 120)
    (mapped : Mapped a code s.mem) (ex : UserSpan p.executable a code.size)
    (span : Span live a code.size) : Mapped a code t.mem := by
  obtain ⟨_, _, ⟨_, _, first, copy, del⟩, path, _, step⟩ := h.1
  have gap := Eval.Payload.textAway write ex
  unfold Eval.Payload.Allocated at first
  have initial := first.mapped mapped ex
    (Eval.Payload.readerSpan span (Output.narrow gap (by decide)))
  have keep := Eval.Payload.retainPrior fresh ptr bytes.length span (Output.narrow gap (by decide))
  exact Eval.preserve (path.tail step) (del.mapped (copy.mapped initial ex span) ex keep) ex

/-- A single well-formed data push in scriptSig returns to the
verifier with the exact payload copied into a one-item stack. -/
theorem unlock_payload (parse : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632) (off : r 1 = 0)
    (unlock : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 7)
      data stop (op :: tail))
    (span : Span live data (op :: tail).length)
    (gap : DisjointRead low 136 data (op :: tail).length)
    (read : UserSpan p.readable data (op :: tail).length)
    (reader : Span live (bias + coreAMD64EvalScriptBase + 0xd3b0)
      TokenizerImages.coreAMD64GetOp.size)
    (resources : Zero p live remaining m bias sp low fs canary r)
    (lib : PushLibrary p live response bias move sp low (r 9) m token.data.length)
    (heap : UnlockPushHeap p live response bias move sp low fs r f m token.data.length) :
    ∃ s t buf fresh ptr,
      CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
      UnlockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r m s ∧
      UnlockPushed p live response bias move sp low fs (r 9) buf fresh ptr token.data s t := by
  obtain ⟨_, s, path, start⟩ := reachUnlocking (f := f) ctx warm stack (by rw [off]; rfl)
  obtain ⟨prog, env, nulls, apart, policy, entry⟩ :=
    resources.unlockInputs ctx off unlock span gap read reader path start
  obtain ⟨runtime, alloc, cleanup⟩ := heap s path start.1
  have result := Eval.Payload.returns_single (f := s.flags) prog env nulls apart
    (Spend.payloadLength parse bound) policy parse pos bound (by rw [entry]; exact runtime)
    (by rw [entry]; exact alloc) (lib.unlocking path start) (by rw [entry]; exact cleanup)
  rw [entry] at result
  obtain ⟨buf, fresh, ptr, back, calls, header, storage, last, t, trace, retOp, step, done⟩ :=
    result
  exact ⟨s, t, buf, fresh, ptr, path, start, ⟨back, last, calls, trace, retOp, step⟩,
    header, storage, done⟩

end BtcLean.Impl.ISA.X86.Verify
