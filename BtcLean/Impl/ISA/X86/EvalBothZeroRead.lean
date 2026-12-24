import BtcLean.Impl.ISA.X86.EvalZeroKeyPool
import BtcLean.Impl.ISA.X86.EvalZeroInsert

/-!
  # Reading an empty key after an empty x86-64 signature

  Both token encodings are consumed in full. The second read runs
  without a heap response, keeping the reader and first slot null.

  Checked claims:
  * The successful second read leaves the first occupied slot in place.
  * The dispatch state contains the actual opcode and advanced cursor.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackItems (Items withItems withRegion)
open Sequence
open Verify.SequencePool (permissions live respond Supply lower access move give)
open Core.SequencePool (Earlier reader headers payload)
open VerifyWitness (sp low resume)
open VerifyPairExample (resumed)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {m : Memory} {f : Flags} {r : Nat → Word} {err canary ret data stop stack array : Word}
  {op firstOp : UInt8} {program bytes : List UInt8} {signature : Script.Token} {cap : Nat}
  {items : Items} {s t : State}

/-- An empty second token advances the real cursor and returns the
opcode with the occupied null signature and caller frame unchanged. -/
theorem AfterZero.readNull {base cursor : Word} {tail : List UInt8}
    (state : AfterZero permissions live r m low sp 0x6000 err ret stop array (base + 490) cursor s)
    (prog : Program permissions m base sp 0x6000 err canary ret r data stop program)
    (env : Inputs permissions live m r base sp low 0x6000 err canary data program.length)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (remaining : Suffix data program cursor (op :: tail))
    (parse : Script.Token.read op tail = some (⟨op, []⟩, [])) :
    ∃ t, CheckedTrace permissions s t ∧
      NullRead permissions live r m base low sp 0x6000 err ret stop array 0 0 stop op
        [(0, [])] t := by
  obtain ⟨pc, rs, flags, out, seg⟩ := s
  obtain ⟨addr, tls, ⟨top, bp, script⟩, frame, alloc, head, empty, vec, iter, active⟩ := state
  dsimp only at addr tls top bp script frame head empty vec iter active
  subst pc seg
  obtain ⟨endAt, view, next, ready, gap⟩ := remaining.ready frame prog env object
  have image := frame.mapped prog.ready.text prog.ready.exec env.reserved.image
  have mapped := region_mapped image 0 2048
  have ex := region_span prog.ready.exec
    (show 0 + 2048 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [BitVec.add_zero, ← body_eq] at mapped ex
  have slots : StackCopy.DataAllocation live permissions array 24 := alloc
  have extended := next.extend (more := withRegion live array 24) fun _ h => .inl h
  obtain ⟨_, t, run, place, thread, regs, keep, success, code, cur, nulls⟩ :=
    readZero (f := flags) mapped prog.access prog.write top bp frame.refs
      (by rw [script]; exact endAt) (by rw [script]; exact prog.size)
      (by rw [script]; exact prog.ptr) ex ready view iter gap prog.caller.2.1 parse vec extended
  rw [script] at regs
  have kept : Kept live low sp out t.mem :=
    fun _ _ span => keep _ _ (span.mono fun _ h => .inl h)
  have same := kept.slot env.reserved env.copy.depth
  have main := env.copy.output
  have key := env.copy.key
  have child : Span live low 136 := by
    exact Verify.SequencePool.held (by decide)
  have parent : Span live sp 1848 := by simpa using env.reserved.frame.field 0 1848 (by decide)
  have owned := StackItems.regionSpan live (le_of_lt slots.2.2.2.1)
  have consumed := (remaining.drop parse).done prog.view
  have item : Output.Header t.mem array 0 0 0 := empty.after fun i hi =>
    keep.external (owned.field i 8 hi) ((slots.apart child).flip.field i 8 hi)
      ((slots.apart parent).flip.field i 8 hi)
  refine ⟨t, run, place, thread, regs, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨nulls, by simp⟩,
    cur.trans consumed, ?_, success, code⟩
  · apply frame.after (fun _ _ fits _ => same _ _ fits)
      (kept.external key.1 key.2.2.2.1 prog.caller.2.1)
      (fun _ _ span => kept.external span.1 span.2.1)
    exact fun img exec _ => preserve run img exec
  · have outside := Output.narrow env.reserved.away.flip (show 1848 ≤ 1856 by decide)
    exact head.after fun i hi =>
      kept.external (main.1.field i 8 hi) (main.2.2.2.field i 8 hi) (outside.field i 8 hi)
  · intro i ok
    obtain rfl : i = 0 := by simpa using ok
    simpa [word] using (show Output.Holds t.mem array 0 0 [] from ⟨item, by simp⟩)
  · exact .zero
  · rw [withNullBuffer, withZero]
    exact slots
  rw [same _ _ (by decide) (by decide) (by decide), active]

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
