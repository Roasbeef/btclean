import BtcLean.Impl.ISA.HeapTrailApart
import BtcLean.Impl.ISA.X86.FrameState
import BtcLean.Impl.ISA.X86.InterpreterReader
import BtcLean.Impl.ISA.X86.ProgramMatchCode
import BtcLean.Impl.ISA.X86.ScriptHashInput

/-!
  # The record `ProgramMatched`

  The state after a match.

  Checked claims:
  * The parts of a witness program.
  * The version is at most 16.
  * The stack is large enough for storage calls.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs sp guard back script data new vec dst : Word} {r g : Nat → Word}
  {f : Flags} {code program : List UInt8} {mine : List (Word × Nat)} {n k version : Nat}
  {u : State} {post : State → Prop}

/-- The stack that a call uses. -/
def matchShape : FrameShape := ⟨4104, 80⟩

/-- What the function writes for its caller: the vector and the version. -/
def matchRest (vec dst : Word) : List (Word × Nat) := [(vec, 24), (dst, 4)]

/-- The state after a match. -/
structure ProgramMatched (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (fs sp vec dst back : Word) (g : Nat → Word)
    (mine : List (Word × Nat)) (k version : Nat) (program : List UInt8) (new : Word) (v : State) :
    Prop where
  /-- The return. -/
  site : CallSite (sp + 80#64) fs g back v
  /-- The return value. -/
  value : v.regs 0 = 1
  /-- The version. -/
  version : readLE v.mem dst 4 = word version
  /-- The block is not null. -/
  nonzero : new ≠ 0
  /-- The start of the vector. -/
  first : readLE v.mem vec 8 = new
  /-- Its end. -/
  last : readLE v.mem (vec + 8#64) 8 = new + word program.length
  /-- The end of its storage. -/
  stop : readLE v.mem (vec + 16#64) 8 = new + word program.length
  /-- The program. -/
  bytes : ShaReply.argument v.mem new (word program.length) = program
  /-- The storage. -/
  work : HeapWork H S base v.mem ((new, program.length) :: mine) k
  /-- What has changed. -/
  trail : ∃ news, HeapTrail H (matchShape.range sp :: matchRest vec dst) start v.mem news ∧
    (new, program.length) ∈ news

/-- The parts of a witness program. -/
theorem program_parts (some : Script.witnessProgram? code = some (version, program)) :
    ∃ op size, code = op :: size :: program ∧ 4 ≤ code.length ∧ code.length ≤ 42 ∧
      IsVersion op.toBitVec ∧ opcodeVersion op.toBitVec = word version ∧
      size.toBitVec.toNat + 2 = code.length := by
  unfold Script.witnessProgram? at some
  split at some
  · rename_i op size rest
    split at some
    · rename_i good
      obtain ⟨large, small, kind, count⟩ := good
      simp only [Option.some.injEq, Prod.mk.injEq] at some
      obtain ⟨rfl, rfl⟩ := some
      refine ⟨op, size, rfl, large, small, ?_, ?_, count⟩
      · rcases kind with rfl | range
        · exact .inl rfl
        · refine .inr ?_
          have value : op.toBitVec.toNat = op.toNat := rfl
          rw [BitVec.toNat_sub, value]
          change (2 ^ 8 - 81 + op.toNat) % 2 ^ 8 ≤ 15
          omega
      · by_cases zero : op = 0
        · subst zero
          rfl
        · have range := kind.resolve_left zero
          have other : op.toBitVec ≠ 0 := fun eq => zero (UInt8.toBitVec_inj.mp eq)
          rw [opcodeVersion, ite_eq_right other, ite_eq_right zero]
          apply BitVec.eq_of_toNat_eq
          have value : op.toBitVec.toNat = op.toNat := rfl
          have small := op.toNat_lt
          rw [BitVec.toNat_sub, Counts.value (by omega)]
          simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega
    · simp at some
  · simp at some

/-- The version is at most 16. -/
theorem version_small (some : Script.witnessProgram? code = some (version, program)) :
    version ≤ 16 := by
  unfold Script.witnessProgram? at some
  split at some
  · split at some
    · rename_i good
      simp only [Option.some.injEq, Prod.mk.injEq] at some
      obtain ⟨rfl, -⟩ := some
      split
      · omega
      · have := good.2.2.1.resolve_left ‹_›
        omega
    · simp at some
  · simp at some

/-- The bounds of the script are known and the version is stored. -/
private def Headed (fs : Word) (r : Nat → Word) (m : Memory) (data dst : Word) (n version : Nat)
    (t : State) : Prop :=
  t.pc = programEntry + 229 ∧ t.fsBase = fs ∧ t.regs 3 = data ∧ t.regs 12 = data + word n ∧
    (∀ j ∈ [4, 5, 15], t.regs j = r j) ∧ t.mem = storeLE 4 m dst (word version)

/-- An inline script passes all tests. -/
private theorem headInline (linked : Linked p m) (len : r 2 = word code.length)
    (obj : r 7 = data) (same : r 0 = data) (into : r 6 = dst) (own : UserSpan p.writable dst 4)
    (at_ : ScriptAt p m data data code) (inline : code.length ≤ 28)
    (field : readLE m (data + 28#64) 4 = word code.length)
    (apart : Apart (dst, 4) (data, 32))
    (some : Script.witnessProgram? code = some (version, program)) :
    CheckedArrives p ⟨programEntry + 46, r, f, m, fs⟩
      (Headed fs r m data dst code.length version) := by
  obtain ⟨op, size, shape, large, small, kind, value, count⟩ := program_parts some
  have first := at_.byte 0 (by omega)
  have second := at_.byte 1 (by omega)
  simp only [shape, List.getElem_cons_zero, List.getElem_cons_succ] at first second
  obtain ⟨user, t, path, pcT, tlsT, r7, regs, memT⟩ := matchInline (f := f) (fs := fs) linked len
    obj same large inline at_.read (by simpa [word] using first) second kind count
  have linked := linked.trace path
  obtain ⟨pc, r', f', m', fs'⟩ := t
  dsimp only at *
  subst pcT tlsT memT
  obtain ⟨-, v, path2, pcV, tlsV, regsV, memV⟩ := matchVersion (f := f') (fs := fs') linked
    ((regs 6 (by simp)).trans into) own
  have linked := linked.trace path2
  obtain ⟨pc, r2, f2, m2, fs2⟩ := v
  dsimp only at *
  subst pcV tlsV regsV
  obtain ⟨-, w, path3, pcW, tlsW, start, stop, regsW, memW⟩ := matchBounds (f := f2) (fs := fs2)
    (n := code.length) linked ((regs 0 (by simp)).trans same) inline
    (at_.objectRead.field 28 4 (by decide)) (by
      rw [memV, ← field]
      exact storeLE_changes.read (.single (apart.reads.field 28 4 (by norm_num))))
  refine ⟨user, w, (path.trans path2).trans path3, pcW, tlsW, start, stop, fun j mem => ?_,
    memW.trans (memV.trans (by rw [r7, value]))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> exact (regsW _ (by simp)).trans (regs _ (by simp))

/-- So does a script behind a pointer. -/
private theorem headFar (linked : Linked p m) (len : r 2 = word (code.length + 29))
    (obj : r 7 = script) (same : r 0 = script) (into : r 6 = dst)
    (own : UserSpan p.writable dst 4) (at_ : ScriptAt p m script data code)
    (field : readLE m (script + 28#64) 4 = word (code.length + 29))
    (ptr : readLE m script 8 = data) (apart : Apart (dst, 4) (script, 32))
    (some : Script.witnessProgram? code = some (version, program)) :
    CheckedArrives p ⟨programEntry + 96, r, f, m, fs⟩
      (Headed fs r m data dst code.length version) := by
  obtain ⟨op, size, shape, large, small, kind, value, count⟩ := program_parts some
  have first := at_.byte 0 (by omega)
  have second := at_.byte 1 (by omega)
  simp only [shape, List.getElem_cons_zero, List.getElem_cons_succ] at first second
  obtain ⟨user, t, path, pcT, tlsT, r7, regs, memT⟩ := matchFar (f := f) (fs := fs) linked len
    obj ptr (at_.objectRead.head 8 (by decide)) large small at_.read
    (by simpa [word] using first) second kind count
  have linked := linked.trace path
  obtain ⟨pc, r', f', m', fs'⟩ := t
  dsimp only at *
  subst pcT tlsT memT
  obtain ⟨-, v, path2, pcV, tlsV, regsV, memV⟩ := matchVersion (f := f') (fs := fs') linked
    ((regs 6 (by simp)).trans into) own
  have linked := linked.trace path2
  obtain ⟨pc, r2, f2, m2, fs2⟩ := v
  dsimp only at *
  subst pcV tlsV regsV
  obtain ⟨-, w, path3, pcW, tlsW, start, stop, regsW, memW⟩ := matchBoundsFar (f := f2)
    (fs := fs2) (n := code.length) (data := data) linked ((regs 0 (by simp)).trans same) small
    at_.objectRead (by
      rw [memV, ← ptr]
      exact storeLE_changes.read (.single (apart.mono_right (.head (by decide))).reads)) (by
      rw [memV, ← field]
      exact storeLE_changes.read (.single (apart.reads.field 28 4 (by norm_num))))
  refine ⟨user, w, (path.trans path2).trans path3, pcW, tlsW, start, stop, fun j mem => ?_,
    memW.trans (memV.trans (by rw [r7, value]))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> exact (regsW _ (by simp)).trans (regs _ (by simp))

/-- The stack is large enough for storage calls. -/
theorem matchShape_usable : matchShape.Usable := ⟨by decide, by decide⟩

/-- The saved registers lie above the stack of the storage calls. -/
private theorem savedAbove : Clearance matchShape (programSaved guard back g) := by
  simp only [Clearance, programSaved, cellSlots, List.map_cons, List.map_nil]
  decide

end BtcLean.Impl.ISA.X86.ScriptHash
