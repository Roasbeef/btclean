import BtcLean.Impl.ISA.X86.EvalNopAccess

/-!
  # A shared x86-64 OP_NOP frame for singleton stacks

  The loop reads the stack depth but leaves the item untouched.
  Its representation may be a null vector or an allocated number.

  Checked claims:
  * The loop references, linked images, singleton item and caller
    fields survive all writes of a counted OP_NOP.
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
structure ItemFrame (holds : Memory → Prop) (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (m : Memory)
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
  /-- The allocated item still has the same contents. -/
  item : holds out
  /-- Live reads outside the frames and main stack see only the
  initial execution data and optional status writes. -/
  prior : ∀ a n, Numeric.Outside live low (r 7) a n → DisjointRead sp 1848 a n →
    readLE out a n = readLE (pending err (r 9) m) a n

variable {holds : Memory → Prop}

/-- The position increment, linked reader and operation charge all
preserve the interpreter data and singleton stack. -/
theorem ItemFrame.after
    (h : ItemFrame holds p live r m base low sp fs err ret stop fresh s.mem)
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : LoopAccess p holds low sp (r 7) fs)
    (ex : UserSpan p.executable (base + 0xd3b0) coreAMD64GetOp.size)
    (path : CheckedTrace p s t) (writes : NopWrites sp s.mem t.mem) :
    ItemFrame holds p live r m base low sp fs err ret stop fresh t.mem := by
  have same := writes.slotRead
  have exit := writes.exit h.exit (Numeric.childGap env.depth env.key)
    (preserve path h.exit.image h.exit.exec)
  refine ⟨exit, preserve path h.reader ex, ?_, ?_, ?_,
    (same _ _ (by decide) (by decide)).trans h.last,
    (same _ _ (by decide) (by decide)).trans h.stack, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [References, same]
    exact h.refs
  · rw [same _ _ (by decide) (by decide), h.depth]
  · rw [same _ _ (by decide) (by decide), h.active]
  · rw [same _ _ (by decide) (by decide), h.version]
  · apply h.empty.after
    intro i hi
    rw [BitVec.add_assoc, same _ _ _ _]
    all_goals simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · apply h.header.after
    intro i hi
    exact writes.externalRead ((Numeric.childGap env.depth env.output).field i 8 hi)
      (by simpa using (reserved.away.field 0 1848 (by decide) |>.flip).field i 8 hi)
  · exact env.stable writes h.item
  intro a n region outside
  exact (writes.externalRead (Numeric.childGap env.depth region.2.1) outside).trans
    (h.prior _ _ region outside)

end BtcLean.Impl.ISA.X86.Eval.Copy
