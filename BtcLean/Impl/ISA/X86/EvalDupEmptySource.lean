import BtcLean.Impl.ISA.X86.EvalDupSource
import BtcLean.Impl.ISA.X86.EvalDupEmptyCall
import BtcLean.Impl.ISA.X86.EvalDupDone

/-!
  # A full x86-64 stack ending in an empty vector

  OP_DUP reads the last header before touching its payload. A null
  header needs the array and the interpreter frame but no data storage.

  Checked claims:
  * The protected interpreter fields survive every permitted write.
  * The return resources of the interpreter survive with them.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation beforeMove GrowthInputs)
open Payload (above textAway linkAt)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m out : Memory} {f : Flags} {r : Nat → Word}
  {bias sp low fs canary stack old array script a : Word}
  {err ret cursor stop : Word} {count n : Nat} {s t u : State}
  {response : State → Option State}

/-- The caller supplies the executable images, the interpreter frame
and a full stack whose last header is null. -/
structure EmptySource (p : Permissions) (live : Word → Prop) (m : Memory)
    (bias sp low fs canary stack old : Word) (count : Nat) : Prop where
  /-- The interpreter shares the same bias as its helper. -/
  image : Mapped (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript m
  /-- All handler blocks are executable. -/
  exec : UserSpan p.executable (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size
  /-- External replies protect the interpreter. -/
  text : Span live (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size
  /-- The growth helper's code, caller guard and scratch area are reserved. -/
  caller : Eval.Copy.Resources p live m (bias + coreAMD64EvalScriptBase + 1094)
    sp low stack fs canary
  /-- The release entry is mapped, executable and protected. -/
  release : Span live (bias + coreAMD64SizedDeleteBase) coreAMD64SizedDelete.size ∧
    Mapped (bias + coreAMD64SizedDeleteBase) coreAMD64SizedDelete m ∧
    UserSpan p.executable (bias + coreAMD64SizedDeleteBase) coreAMD64SizedDelete.size
  /-- The main header and the guard are outside the interpreter frame. -/
  frame : UserSpan p.readable sp 1848 ∧ UserSpan p.writable sp 1848 ∧
    Span live sp 1856 ∧ DisjointRead stack 24 sp 1856 ∧ DisjointRead sp 1848 (fs + 40) 8
  /-- The frame supports aligned temporary header stores. -/
  aligned : sp.toNat % 16 = 0
  /-- The argument still designates the supplied stack. -/
  arg : readLE m (sp + 160#64) 8 = stack
  /-- The final slot ends at the capacity bound. -/
  head : Output.Header m stack old (lastSlot old count + 24) (lastSlot old count + 24)
  /-- The whole array is independent of the caller and every payload. -/
  storage : DataAllocation live p old (24 * count)
  /-- The original full stack has legal positive depth. -/
  depth : 0 < count ∧ count ≤ 1000
  /-- The top vector is empty and owns nothing. -/
  item : Output.Header m (lastSlot old count) 0 0 0

/-- The last header is readable within the original allocation. -/
theorem EmptySource.read (env : EmptySource p live m bias sp low fs canary stack old count) :
    UserSpan p.readable (lastSlot old count) 24 := by
  rw [lastSlot_eq]
  exact env.storage.1.2.1.field _ _ (by have := env.depth; omega)

/-- The occupied end is distinct from the start at every legal depth. -/
theorem EmptySource.occupied (env : EmptySource p live m bias sp low fs canary stack old count) :
    lastSlot old count + 24 ≠ old := by
  rw [slotEnd old env.depth.1]
  intro eq
  have off := congrArg (· - old) eq
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_self] at off
  have := env.depth
  have h := Tokenizer.word_signed (by omega : 24 * count < 2 ^ 63)
  rw [off] at h
  simp at h
  omega

/-- The shared return slot is accessible in the helper space. -/
theorem EmptySource.link (env : EmptySource p live m bias sp low fs canary stack old count) :
    UserSpan p.readable (sp - 8) 8 ∧ UserSpan p.writable (sp - 8) 8 := by
  rw [linkAt env.caller.depth]
  exact ⟨env.caller.read.field 112 8 (by decide), env.caller.write.field 112 8 (by decide)⟩

/-- Every unchanged interpreter field, including the incoming
return word, keeps its original value. -/
theorem EmptySource.slot (env : EmptySource p live m bias sp low fs canary stack old count)
    (kept : Effects live low sp stack m out)
    (off : Word) (j : Nat) (bound : off.toNat + j ≤ 1856)
    (free : off.toNat + j ≤ 736 ∨ 760 ≤ off.toNat) :
    readLE out (sp + off) j = readLE m (sp + off) j := by
  apply kept
  · simpa using env.frame.2.2.1.field off.toNat j bound
  · simpa using ((above env.caller.depth).storeField 16 120 (by decide)).field off.toNat j bound
  · apply DisjointRead.atOffsets
    intro i
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · simpa using env.frame.2.2.2.1.field off.toNat j bound

/-- All live executable images remain mapped through the helper. -/
theorem EmptySource.imageAfter
    (env : EmptySource p live m bias sp low fs canary stack old count)
    (kept : Effects live low sp stack m out) {code : Array (BitVec 8)}
    (mapped : Mapped a code m) (ex : UserSpan p.executable a code.size)
    (span : Span live a code.size) : Mapped a code out :=
  fun i hi => (kept.byte span (textAway env.caller.write ex)
    ((textAway env.frame.2.1 ex).storeField 736 24 (by decide))
    (textAway env.caller.output.2.2.1 ex) hi).trans (mapped i hi)

/-- All interpreter return resources survive the growth and release. -/
theorem EmptySource.exit (env : EmptySource p live m bias sp low fs canary stack old count)
    (kept : Effects live low sp stack m out)
    (frame : ExitFrame p m (bias + coreAMD64EvalScriptBase) sp fs ret err r) :
    ExitFrame p out (bias + coreAMD64EvalScriptBase) sp fs ret err r := by
  have same := env.slot kept
  have key := kept _ _ env.caller.key.1
    (env.caller.key.2.2.2.1.storeField 16 120 (by decide))
    (frame.safe.storeField 736 24 (by decide)) env.caller.key.2.2.2.2
  refine ⟨env.imageAfter kept frame.image frame.exec env.text, frame.exec, frame.access,
    frame.write, frame.stack, frame.kept.after ?_ key (same _ _ (by decide) (by decide)),
    frame.safe, frame.out, frame.apart, (same _ _ (by decide) (by decide)).trans frame.slot,
    (same _ _ (by decide) (by decide)).trans frame.one,
    (same _ _ (by decide) (by decide)).trans frame.empty,
    (same _ _ (by decide) (by decide)).trans frame.alt,
    (same _ _ (by decide) (by decide)).trans frame.last⟩
  intro off lo hi
  exact same _ _ (by omega) (by omega)

/-- The insertion leaves the control words and caller frame used by
the next iteration intact. -/
theorem EmptySource.done (env : EmptySource p live s.mem bias sp low fs canary stack old count)
    (entry : AtCursor p m r (bias + coreAMD64EvalScriptBase) sp fs err ret cursor stop s)
    (fields : LoopData r s.mem sp) (kept : Effects live low sp stack s.mem t.mem)
    (pc : t.pc = bias + coreAMD64EvalScriptBase + 723) (tls : t.fsBase = fs)
    (regs : Live sp (s.regs 12) t.regs) :
    Done p (bias + coreAMD64EvalScriptBase) sp fs err ret cursor stop r t ∧
    readLE t.mem (sp + 108#64) 4 = readLE s.mem (sp + 108#64) 4 := by
  obtain ⟨_, _, before, frame, _, cursorAt, last, main, active, charge, empty⟩ := entry
  have same := env.slot kept
  refine ⟨⟨pc, tls, before.2.2 ▸ regs, env.exit kept frame, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    same _ _ (by decide) (by decide)⟩
  · simp (disch := decide) only [LoopData, References, same]
    exact fields
  · exact (same _ _ (by decide) (by decide)).trans cursorAt
  · exact (same _ _ (by decide) (by decide)).trans last
  · exact (same _ _ (by decide) (by decide)).trans main
  · rw [same _ _ (by decide) (by decide)]
    exact active
  · rw [same _ _ (by decide) (by decide)]
    exact charge
  simp (disch := decide) only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd, same]
  simpa only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd] using empty

end BtcLean.Impl.ISA.X86.Eval.Dup
