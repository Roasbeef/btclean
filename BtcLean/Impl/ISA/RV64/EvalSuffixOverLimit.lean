import BtcLean.Impl.ISA.RV64.EvalCopyNops
import BtcLean.Impl.ISA.RV64.EvalOverCount

/-!
  # RV64 count failure with one allocated stack item

  The initial push does not count as an operation. The 202nd NOP
  fails after reading byte 203. It reports the count failure before
  dispatch and leaves the first element for the verifier to release.

  Checked claims:
  * The last read sees 201 counted operations. The count check
    charges operation 202 before returning false.
  * The optional status is six. The error report preserves both
    stack headers and external reads outside the report slot.
  * Copy.returns_zeroOverLimit leaves exactly one empty item after
    OP_0. Its only allocation is the 24-byte element.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload (CopiedReads)
open Verify (report)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap out saved : Memory}
  {r : Nat → Word} {base sp guard canary data stop fresh : Word}
  {s t : State} {response : State → Option State} {n : Nat}

/-- Starting with a stack depth of at most 1000 after a leading push,
the reader reaches NOP 202 with count 201. Charging this last NOP
selects the operation count error. -/
theorem overSuffix {op : UInt8}
    (prog : Program p m base sp guard canary r data stop (op :: List.replicate 202 97))
    (extra : Copy.Suffix p live m r base sp data (op :: List.replicate 202 97).length)
    (prior : CopiedReads live r sp m s.mem)
    (start : AfterRead r s.mem s.mem sp)
    (inputs : NopInputs p s.mem r base sp)
    (parse : Script.Token.read op (List.replicate 202 97) =
      some (⟨op, []⟩, List.replicate 202 97))
    (code : Text.Mapped (base + 0xa50a) TokenizerImages.coreRV64GetOp s.mem)
    (waiting : Waiting base sp (data + 1) stop 1 0 r s)
    (exit : ExitFrame p saved s.mem base sp guard canary r) :
    Returns p s (OverCount r s.mem sp) := by
  obtain ⟨u, path, decoded, after, keep⟩ :=
    Copy.Suffix.beforeLast (n := 201) prog inputs start
      (fun trace => extra.readWith prog prior start parse (trace.mapped code prog.reader.exec.2))
      waiting exit (by decide)
  exact Returns.prepend path (failCount prog decoded after keep (by decide))

/-- The caller receives false with optional status six and one
allocated item whose header still describes the original payload. -/
def OverItem (live : Word → Prop) (r : Nat → Word) (m : Memory)
    (sp fresh buf limit : Word) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧
  Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
  Output.Header t.mem fresh buf limit limit ∧
  (r 16 ≠ 0 → (readLE t.mem (r 16) 4).truncate 32 = 6) ∧ Copy.OutsideReads live r sp m t.mem

/-- The count report updates the optional status without changing
the two stack headers or other protected reads. -/
theorem overItem {buf limit : Word}
    (pc : t.pc = r 1) (saved : GetOp.Restored r t.regs) (failed : t.regs 10 = 0)
    (stack : Output.Header out (r 10) fresh (fresh + 24) (fresh + 24))
    (item : Output.Header out fresh buf limit limit)
    (reads : CopiedReads live r sp m out) (done : t.mem = report out (r 16) 6)
    (safe : r 16 ≠ 0 → DisjointRead (r 16) 4 (r 10) 24 ∧ DisjointRead (r 16) 4 fresh 24) :
    OverItem live r m sp fresh buf limit t := by
  have same {a : Word} {k : Nat} (away : r 16 ≠ 0 → DisjointRead (r 16) 4 a k) :
      readLE t.mem a k = readLE out a k := by
    rw [done]
    by_cases absent : r 16 = 0
    · rw [report, ite_eq_left absent]
    rw [report, ite_eq_right absent, (away absent).read_store]
  refine ⟨pc, saved, failed, stack.after (fun i hi => same (fun nz => (safe nz).1.field i 8 hi)),
    item.after (fun i hi => same (fun nz => (safe nz).2.field i 8 hi)), ?_, ?_⟩
  · intro nz
    rw [done, report, ite_eq_right nz, readLE_store32]
    rfl
  intro a k span low high obj gap
  rw [same gap, reads _ _ span low high obj]
  exact (clearError_read (m := pending r m) gap).symm

namespace Copy

/-- The checked interpreter returns false and status six for OP_0
followed by 202 NOPs. The caller owns one allocated element with a
null payload, ready for the verifier's destructor. -/
theorem returns_zeroOverLimit
    (prog : Program p m base sp guard canary r data stop (0 :: List.replicate 202 97))
    (env : Inputs p live m r base sp guard canary)
    (extra : Suffix p live m r base sp data ((0 : UInt8) :: List.replicate 202 97).length)
    (off : r 12 &&& 64 = 0)
    (runtime : StackCopy.Runtime p live response (base + -0x4b752) (sp + -112) ⟨base, r, m⟩) :
    ∃ before after fresh, ViaCopy p live response base sp fresh ⟨base, r, m⟩ before ∧
      (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧ CheckedStep p before after ∧
      StackMove.Allocation live p fresh ∧ OverItem live r m sp fresh 0 0 after := by
  have first := prog
  rw [show 202 = 201 + 1 from rfl, List.replicate_succ] at first
  obtain ⟨s, fresh, via, alloc, item, header, prior, waiting, _, _, exit⟩ :=
    beginSuffix first env off (by simp) runtime
  have code := Numeric.ViaNew.mapped via prog.reader.code prog.reader.exec extra.reader
  obtain ⟨before, after, run, ret, step, pc, saved, failed, out, frame, done⟩ :=
    overSuffix prog extra prior (extra.restart env prior) (extra.nopInputs env prior header)
      rfl code waiting exit
  obtain ⟨stack, empty, reads⟩ := extra.preserved env alloc item header prior frame
  refine ⟨before, after, fresh, Numeric.ViaNew.append via run, ret, step, alloc,
    overItem pc saved failed stack empty.1 reads done ?_⟩
  intro nz
  obtain ⟨span, gap⟩ := env.reserved.status nz
  exact ⟨gap, alloc.1.apart span⟩

end Copy

end BtcLean.Impl.ISA.RV64.Eval
