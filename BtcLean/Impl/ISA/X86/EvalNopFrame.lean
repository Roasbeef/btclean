import BtcLean.Impl.ISA.X86.EvalItemFrame

/-!
  # The shared x86-64 OP_NOP frame after OP_0

  The original frame tracks an empty vector. Its fields also satisfy
  the shared singleton invariant used by allocated numeric values.

  Checked claims:
  * The unallocated empty element survives each iteration.
  * The OP_0 frame and common singleton frame agree on all fields.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Copy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap : Memory}
  {base fs sp err ret stack fresh low canary data stop a : Word} {n k : Nat}
  {live : Word → Prop} {s t : State} {out : Memory} {response : State → Option State}
  {bytes : List UInt8}

/-- The represented loop data that remains fixed while the two
counters and the tokenizer cursor advance. -/
structure NopFrame (p : Permissions) (live : Word → Prop) (r : Nat → Word) (m : Memory)
    (base low sp fs err ret stop fresh : Word) (out : Memory) : Prop where
  /-- The interpreter can still return to its original caller. -/
  exit : ExitFrame p out base sp fs ret err r
  /-- The next call sees the same linked reader. -/
  reader : Mapped (base + 0xd3b0) coreAMD64GetOp out
  /-- The linked reader receives the same output locations. -/
  refs : References out sp
  /-- No conditional is open. -/
  depth : (readLE out (sp + 96#64) 4).truncate 32 = 0
  /-- The current branch is active. -/
  active : (readLE out (sp + 112#64) 4).truncate 32 = -1
  /-- The original script end is still in the frame. -/
  last : readLE out (sp + 144#64) 8 = stop
  /-- The caller's stack pointer is still in the frame. -/
  stack : readLE out (sp + 160#64) 8 = r 7
  /-- The caller selected the base script evaluator. -/
  version : (readLE out (sp + 168#64) 4).truncate 32 = 0
  /-- The reader can reuse the empty data vector. -/
  empty : Output.Header out (sp + 288#64) 0 0 0
  /-- The main stack has one element and capacity one. -/
  header : Output.Header out (r 7) fresh (fresh + 24) (fresh + 24)
  /-- OP_0 left a three-word empty vector in that element. -/
  item : Output.Header out fresh 0 0 0
  /-- Live reads outside the frames and main stack see only the
  initial execution data and optional status writes. -/
  prior : ∀ a n, Numeric.Outside live low (r 7) a n → DisjointRead sp 1848 a n →
    readLE out a n = readLE (pending err (r 9) m) a n

/-- The null stack element supplies the common singleton invariant. -/
theorem NopFrame.toItem (h : NopFrame p live r m base low sp fs err ret stop fresh out) :
    ItemFrame (fun mem => Output.Header mem fresh 0 0 0) p live r m base low sp fs err ret
      stop fresh out :=
  ⟨h.exit, h.reader, h.refs, h.depth, h.active, h.last, h.stack, h.version, h.empty, h.header,
    h.item, h.prior⟩

/-- A common frame with three null pointers is the OP_0 frame. -/
theorem NopFrame.ofItem
    (h : ItemFrame (fun mem => Output.Header mem fresh 0 0 0) p live r m base low sp fs err ret
      stop fresh out) : NopFrame p live r m base low sp fs err ret stop fresh out :=
  ⟨h.exit, h.reader, h.refs, h.depth, h.active, h.last, h.stack, h.version, h.empty, h.header,
    h.item, h.prior⟩

/-- Copy resources and a fresh singleton give the loop its read
permissions and keep the empty item clear of all loop writes. -/
theorem Resources.loopAccess
    (env : Resources p live m (base + 1094) sp low (r 7) fs canary)
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (alloc : StackMove.Allocation live p fresh) :
    LoopAccess p (fun mem => Output.Header mem fresh 0 0 0) low sp (r 7) fs := by
  refine ⟨env.depth, env.key.2.2.2.1, env.output.2.2.2, env.output.2.1, ?_⟩
  intro m out writes item
  have frame : Span live (sp - 96) 96 := by
    rw [Numeric.readerBase env.depth]
    have span := env.frame.field 24 96 (by decide)
    rw [BitVec.add_assoc] at span
    exact span
  apply Output.Header.after item
  intro i hi
  exact writes.externalRead ((alloc.apart frame).flip.field i 8 hi)
    (by simpa using (alloc.apart (reserved.frame.field 0 1848 (by decide))).flip.field i 8 hi)

/-- The position increment, linked reader and operation charge all
preserve the interpreter data and singleton stack. -/
theorem NopFrame.after (h : NopFrame p live r m base low sp fs err ret stop fresh s.mem)
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : Resources p live m (base + 1094) sp low (r 7) fs canary)
    (alloc : StackMove.Allocation live p fresh)
    (ex : UserSpan p.executable (base + 0xd3b0) coreAMD64GetOp.size)
    (path : CheckedTrace p s t) (writes : NopWrites sp s.mem t.mem) :
    NopFrame p live r m base low sp fs err ret stop fresh t.mem := by
  exact ofItem (h.toItem.after reserved (env.loopAccess reserved alloc) ex path writes)

end BtcLean.Impl.ISA.X86.Eval.Copy
