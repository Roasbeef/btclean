import BtcLean.Impl.ISA.RV64.EvalCopyLoop
import BtcLean.Impl.ISA.RV64.EvalPositiveNops

/-!
  # Starting an RV64 NOP suffix after a positive constant

  The integer serializer uses 144 bytes below the interpreter. Only
  the top 112 bytes of that frame are reused for later token reads.

  Checked claims:
  * The two allocations preserve live reads outside both frames and
    the updated stack header, including the initial execution data.
  * A leading OP_1 through OP_16 reaches the reader loop with one
    encoded item, a one-byte cursor advance and zero operations.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload (CopiedReads)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap out saved : Memory}
  {r : Nat → Word} {base low sp guard canary data stop buf fresh : Word}
  {s t : State} {response : State → Option State} {op : UInt8} {n count : Nat}

/-- The live bytes outside the serializer frame can be reused for
all later token reads. -/
def retained (live : Word → Prop) (low x : Word) : Prop :=
  live x ∧ 144 ≤ (x - low).toNat

/-- Every live span disjoint from the serializer frame is retained. -/
theorem retainedSpan {a : Word} (h : Span live a n) (apart : DisjointRead low 144 a n) :
    Span (retained live low) a n :=
  ⟨h.1, fun i hi => ⟨h.2 i hi, apart i hi⟩⟩

/-- Following the first read by serialization and insertion preserves
the initial execution-data writes outside both frames and the stack. -/
theorem retainedReads (frame : AfterRead r m heap sp)
    (keep : Preserved live low (sp + 360) (r 10) heap out) :
    CopiedReads (retained live low) r sp m out := by
  intro a j span child parent stack
  have region : Outside live low (sp + 360) a j :=
    ⟨span.mono (fun _ h => h.1), fun i hi => (span.2 i hi).2, parent.storeField 360 24 (by decide)⟩
  exact (keep a j region stack).trans (frame a j child parent)

/-- The first positive push checks the stack limit and advances to
the next opcode. It leaves one item and keeps the operation count at
zero, with the linked reader's references intact. -/
theorem beginSuffix {next : UInt8} {tail : List UInt8}
    (prog : Program p m base sp guard canary r data stop (op :: next :: tail))
    (small : (op :: next :: tail).length ≤ 10000)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (env : Positive p live m r base sp low guard canary n)
    (runtime : Allocations p live response base low ⟨base, r, m⟩) :
    ∃ t buf fresh, Both p live response (base + 1318) low buf fresh ⟨base, r, m⟩ t ∧
      Number.Allocation live p buf ∧ StackMove.Allocation (owned live buf) p fresh ∧
      Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds t.mem fresh buf (buf + 1) (Script.ScriptNum.encode n) ∧
      CopiedReads (retained live low) r sp m t.mem ∧ Waiting base sp (data + 1) stop 1 0 r t ∧
      ∃ saved, ExitFrame p saved t.mem base sp guard canary r := by
  obtain ⟨⟨pc, regs, mem⟩, run, ⟨site, liveAt, ok, ver, index, active, last, refs, depth,
      countAt, policy, cursor, code, vec⟩, frame, saved, exit⟩ :=
    firstToken prog small (.inr (by omega))
  dsimp only at site liveAt ok ver index active last refs depth countAt policy
  dsimp only at cursor code vec frame exit
  subst pc
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have mapped := region_mapped exit.image 0 1408
  have fetch := region_span exit.exec.2 fits
  rw [BitVec.add_zero] at mapped fetch
  have size : (readLE mem (regs 2 + 320) 8 - readLE mem (regs 2 + 312) 8).toNat ≤ 520 := by
    have empty := vec.2.1
    rw [BitVec.add_assoc, show (312 : Word) + 8 = 320 by decide] at empty
    rw [liveAt.1, exit.empty, empty]
    decide
  rw [opcode] at code
  obtain ⟨⟨pc, rs, cur⟩, dispatchRun, addr, op1, op2, same, keep⟩ :=
    afterRead mapped (liveAt.1.symm ▸ exit.access) (liveAt.1.symm ▸ exit.aligned)
      ok ver active size (n := 80 + n) (by rw [liveAt.1]; exact code) (by omega)
      ⟨exit.exec.1, fetch⟩
  dsimp only at addr op1 op2 same keep
  rw [ite_eq_left (by omega)] at addr
  subst pc cur
  have start := run.trans dispatchRun
  have top := (keep 2 (by decide)).trans liveAt.1
  have stack := (keep 9 (by decide)).trans liveAt.2.2.2.1
  obtain ⟨table, number, move, empty⟩ := env.afterReadAt start frame exit top stack
  have entry : NumberEntry (base + 1318) (base + 1322) rs :=
    .inr ⟨by rw [BitVec.add_assoc]; rfl, op2.trans op1.symm⟩
  have first : FirstRuntime p (serializerLive live low) response (base + 1318) low rs mem
      (base + 1322) := by
    intro args path _ _ _ call afterCall
    exact runtime.1 call ((start.trans path).trans afterCall)
  have second : SecondRuntime p live response (base + 1318) low rs mem (base + 1322) := by
    intro byte args state path fresh link caller dst src
    have current := top.trans env.number.stack
    exact runtime.2 byte _ (path.prepend start) fresh rfl link (caller.trans current)
      (dst.trans stack) (src.trans (congrArg (· + 360) current))
  have fit : 1318 + 128 ≤ coreRV64EvalScript.size := by decide +kernel
  obtain ⟨image, exec⟩ :=
    executableWindow exit.image exit.exec handler_eq (by decide) (by decide) fit
  have span : Span live (base + 1318) handler.size := by
    rw [handler_eq]
    exact region_span env.reserved.image fit
  obtain ⟨⟨pc, pushed, out⟩, buf, fresh, both, placed, _⟩ :=
    push pos bound op1 image exec table env.read number span (by rw [top, stack]; exact env.safe)
      move empty first second entry
  obtain ⟨target, _, kept, byte, element, _, header, item, unchanged⟩ := placed
  dsimp only at target kept header item unchanged
  rw [top, stack] at unchanged
  rw [stack] at header
  rw [BitVec.add_assoc, show BitVec.ofNat 64 1318 + -858 = 460 by decide] at target
  subst pc
  have gap : DisjointRead (r 10) 24 guard 8 := env.move.key.2.2.2.2.1
  have high : sp = low + 144 := env.number.stack
  have savedAt := transfer exit env.reserved high env.safe gap
    (both.mapped exit.image exit.exec env.reserved.image) unchanged
  obtain ⟨inv, read⟩ := factor env.reserved env.safe move.inv.1 move.inv.2.1 unchanged
  have loc : base + 460 + 0x2ab2ac#64 = base + 0x2ab478#64 := by
    rw [BitVec.add_assoc]
    rfl
  rw [← loc] at inv read
  have slot := unchanged.slot env.reserved high
  have ptr := (slot 208 (by decide) (by decide)).trans cursor
  have more : (data + 1).toNat < stop.toNat := (prog.view.drop (k := 1) (by simp)).live
  have current := (kept 2 (by decide)).trans top
  have curStack := (kept 9 (by decide)).trans stack
  obtain ⟨limitMap, limitExec⟩ :=
    executableWindow savedAt.image savedAt.exec limitCode_eq
      (by decide) (by decide) (by decide +kernel)
  obtain ⟨⟨pc, nextRegs, updated⟩, trace, atLoop, same, advanced, held⟩ :=
    continueLoop (r := pushed) (a := fresh) (b := 0) (n := 1) (k := 0) (pos := 0)
      limitMap (current.symm ▸ exit.access) (current.symm ▸ exit.aligned)
      (by rw [curStack]; exact env.move.stackVec.2.1)
      (by rw [curStack]; exact env.move.stackVec.2.2.2.1) inv read
      (by rw [curStack]; exact header.1) (by rw [curStack]; exact header.2.1)
      (by rw [current]; exact savedAt.alt) (by rw [current]; exact savedAt.last)
      (by decide) (by rw [current, ptr, kept 27 (by decide), keep 27 (by decide), last]; exact more)
      ((kept 23 (by decide)).trans ((keep 23 (by decide)).trans index)) (by decide) limitExec
  dsimp only at atLoop same advanced held
  rw [BitVec.add_assoc] at atLoop
  subst pc updated
  refine ⟨_, buf, fresh, (both.prepend start).append trace, byte, element, header, item,
    retainedReads frame unchanged, ⟨rfl, ?_, ?_, advanced, ?_, ?_, ?_,
      (slot _ (by decide) (by decide)).trans depth,
      (slot _ (by decide) (by decide)).trans countAt,
      (slot _ (by decide) (by decide)).trans policy, ptr, ?_, savedAt.alt, savedAt.last⟩,
    saved, savedAt⟩
  · simp (disch := decide) only [Live, held, kept, keep]
    exact liveAt
  · simp (disch := decide) only [held, kept, keep]
    exact ver
  · simp (disch := decide) only [held, kept, keep]
    exact active
  · simp (disch := decide) only [held, kept, keep]
    exact last
  · simp (disch := decide) only [References, slot]
    exact refs
  · apply vec.after
    intro i hi
    rw [BitVec.add_assoc]
    apply slot <;>
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (312 : Word).toNat = 312 by decide] <;>
      omega

end BtcLean.Impl.ISA.RV64.Eval.Numeric
