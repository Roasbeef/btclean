import BtcLean.Impl.ISA.X86.ScriptHashObject
import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Script.Spend.WitnessProgram

/-!
  # The test for a script hash on x86-64

  IsPayToScriptHash looks at the length and three bytes of a script.

  Checked claims:
  * The low byte of the result is the value of the reference function, for
    both forms of script storage.
  * The function writes only its own frame.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp guard back script data : Word} {r : Nat → Word}
  {f : Flags} {code : List UInt8} {n : Nat}

/-- The entry of the function. -/
abbrev hashEntry : Word := coreAMD64IsPayToScriptHashBase

private theorem low23 : BitVec.zeroExtend 64 (BitVec.truncate 32 23#64) = 23#64 := by decide

private theorem low52 : BitVec.zeroExtend 64 (BitVec.truncate 32 52#64) = 52#64 := by decide

/-- One byte is compared in the high end of a register. -/
private theorem byteTest (a b : BitVec 8) : (BitVec.zeroExtend 64 a <<< 56 ==
    BitVec.zeroExtend 64 b <<< 56) = (a == b) := by
  bv_decide

/-- The prologue and the length of the script. -/
theorem hashEnter (linked : Linked p m) (room : StackRoom p 0 32 0 sp)
    (top : r 4 = sp + 24#64) (obj : r 7 = script) (tls : UserSpan p.readable (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 24#64) 8 = back)
    (own : ScriptAt p m script data code)
    (apart : Apart (sp, 32) (script, 32)) :
    CheckedArrives p ⟨hashEntry, r, f, m, fs⟩ (fun t =>
      t.pc = hashEntry + (if code.length = 23 then 72 else 35) ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
      (code.length = 23 → t.regs 7 = data) ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧
      Changes (spots sp [(0#64, 24)]) m t.mem ∧
      Cells t.mem sp [(8#64, 8, guard), (24#64, 8, back)]) := by
  have ex := (linked .scriptHash).2
  replace linked := (linked .scriptHash).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  have r28 := own.objectRead.field 28 4 (by decide)
  have r0 : UserSpan p.readable script 8 := by simpa using own.objectRead.field 0 8 (by decide)
  have a28 : DisjointRead (sp - BitVec.ofNat 64 0) (0 + 32) (script + 28#64) 4 := by
    rw [BitVec.sub_zero]
    exact (apart.mono_right (.at_ (s := (script, 32)) 28#64 4 (by simp))).reads
  have a0 : DisjointRead (sp - BitVec.ofNat 64 0) (0 + 32) script 8 := by
    rw [BitVec.sub_zero]
    exact (apart.mono_right (.head (by decide))).reads
  have short := own.small
  have exact := Counts.same (n := code.length) (k := 23) (by omega) (by decide)
  have farther := Counts.same (n := code.length + 29) (k := 52) (by omega) (by decide)
  rcases own.object with ⟨size, inline, rfl⟩ | ⟨size, ptr⟩
  · replace size : readLE m (script + 28#64) 4 = word code.length := size
    x86_steps 2 linked ex room [top, obj, StackReads.foreign away, canary,
      StackReads.foreign a28, size, Counts.low (n := code.length) (by omega), Counts.low28,
      Counts.value (show code.length < 2 ^ 64 by omega),
      Counts.inline (show code.length < 2 ^ 64 by omega), inline, decide_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    have low := Counts.low (n := code.length) (by omega)
    by_cases fits : code.length = 23
    · x86_steps 1 linked ex room [fits, beq_self_eq_true, ↓reduceIte]
      refine ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, rfl, fun _ => obj,
        by simp [calleeSaved, put_apply], by dsimp only; spot_changes, ?_⟩
      simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      stack_reads
      exact ⟨trivial, link⟩
    · have test : (word code.length == 23#64) = false := exact.trans (decide_eq_false fits)
      x86_steps 1 linked ex room [fits, low, low23, test, Bool.false_eq_true, ↓reduceIte] 35
      refine ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, rfl,
        fun no => absurd no (by simp), by simp [calleeSaved, put_apply], by dsimp only; spot_changes, ?_⟩
      simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      stack_reads
      exact ⟨trivial, link⟩
  · replace size : readLE m (script + 28#64) 4 = word (code.length + 29) := size
    x86_steps 2 linked ex room [top, obj, StackReads.foreign away, canary,
      StackReads.foreign a28, size, Counts.low (n := code.length + 29) (by omega), Counts.low28,
      Counts.value (show code.length + 29 < 2 ^ 64 by omega),
      Counts.inline (show code.length + 29 < 2 ^ 64 by omega), Counts.biased, Bool.not_false,
      ↓reduceIte]
    have low := Counts.low (n := code.length + 29) (by omega)
    by_cases fits : code.length = 23
    · have test : (word (23 + 29) == 52#64) = true := by decide
      have low' : BitVec.zeroExtend 64 (BitVec.truncate 32 (word (23 + 29))) = word (23 + 29) := by
        decide
      x86_steps 1 linked ex room [fits, low', low52, test, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      x86_steps 1 linked ex room [obj, StackReads.foreign a0, ptr] 72
      refine ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, rfl, fun _ => rfl,
        by simp [calleeSaved, put_apply], by dsimp only; spot_changes, ?_⟩
      simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      stack_reads
      exact ⟨trivial, link⟩
    · have test : (word (code.length + 29) == 52#64) = false :=
        farther.trans (decide_eq_false (by omega))
      x86_steps 1 linked ex room [fits, low, low52, test, Bool.not_false, ↓reduceIte] 35
      refine ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, rfl,
        fun no => absurd no (by simp), by simp [calleeSaved, put_apply], by dsimp only; spot_changes, ?_⟩
      simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      stack_reads
      exact ⟨trivial, link⟩

/-- The last comparison fills the low byte of the result. -/
private theorem lastByte (x : Word) (c : BitVec 8) :
    (x &&& ~~~255#64 ||| if (c == 135#8) = true then 1#64 else 0#64).truncate 8 =
      if c = 135#8 then (1 : BitVec 8) else 0 := by
  by_cases eq : c = 135#8
  · simp only [eq, beq_self_eq_true, ↓reduceIte]
    bv_decide
  · simp only [eq, beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true, ↓reduceIte]
    bv_decide

/-- The tests on the three fixed bytes. -/
theorem hashBytes (linked : Linked p m) (obj : r 7 = data) (read : UserSpan p.readable data 23)
    {a b c : BitVec 8} (first : readLE m data 1 = a.zeroExtend 64)
    (second : readLE m (data + 1#64) 1 = b.zeroExtend 64)
    (last : readLE m (data + 22#64) 1 = c.zeroExtend 64) :
    CheckedArrives p ⟨hashEntry + 72, r, f, m, fs⟩ (fun t =>
      t.pc = hashEntry + 37 ∧ t.fsBase = fs ∧ (∀ j, j ≠ 0 → j ≠ 7 → t.regs j = r j) ∧
      t.mem = m ∧ (t.regs 0).truncate 8 =
        if a = 0xa9 ∧ b = 0x14 ∧ c = 0x87 then (1 : BitVec 8) else 0) := by
  have ex := (linked .scriptHash).2
  replace linked := (linked .scriptHash).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  have r0 : UserSpan p.readable data 1 := by simpa using read.field 0 1 (by decide)
  have r1 := read.field 1 1 (by decide)
  have r22 := read.field 22 1 (by decide)
  by_cases one : a = 0xa9
  · subst one
    x86_steps 1 linked ex linked [obj, first, byteTest, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] 37
    by_cases two : b = 0x14
    · subst two
      x86_steps 1 linked ex linked [obj, second, byteTest, beq_self_eq_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] 37
      x86_steps 1 linked ex linked [obj, last, byteTest] 37
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, by simp +contextual [put_apply],
        rfl, lastByte _ _⟩
    · have miss : (b == 20#8) = false := beq_eq_false_iff_ne.mpr two
      x86_steps 1 linked ex linked [obj, second, byteTest, miss, Bool.not_false, ↓reduceIte] 37
      x86_steps 1 linked ex linked [obj] 37
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, by simp +contextual [put_apply],
        rfl, by simp [show ¬b = 20#8 from two, put_apply]⟩
  · have miss : (a == 169#8) = false := beq_eq_false_iff_ne.mpr one
    x86_steps 1 linked ex linked [obj, first, byteTest, miss, Bool.not_false, ↓reduceIte] 37
    x86_steps 1 linked ex linked [obj] 37
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, by simp +contextual [put_apply],
      rfl, by simp [show ¬a = 169#8 from one, put_apply]⟩

/-- The epilogue. -/
theorem hashLeave (linked : Linked p m) (room : StackRoom p 0 32 0 sp)
    (top : r 4 = sp) (tls : UserSpan p.readable (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard)
    (cells : Cells m sp [(8#64, 8, guard), (24#64, 8, back)]) (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨hashEntry + 37, r, f, m, fs⟩ (fun t => t.pc = back ∧ t.fsBase = fs ∧
      t.regs 4 = sp + 32#64 ∧ (∀ j, j ≠ 2 → j ≠ 4 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linked .scriptHash).2
  replace linked := (linked .scriptHash).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at cells
  obtain ⟨saved, link⟩ := cells
  x86_steps 1 linked ex room [top, saved, canary, BitVec.sub_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [top, link]
  refine ⟨trivial, trivial, fun j n2 n4 => by simp [n2, n4]⟩

/-- The reference looks at the same three bytes. -/
private theorem hashBytes_eq (own : ScriptAt p m script data code) (len : code.length = 23) :
    (if m data = 0xa9 ∧ m (data + 1#64) = 0x14 ∧ m (data + 22#64) = 0x87 then (1 : BitVec 8)
      else 0) = if Script.isPayToScriptHash code then 1 else 0 := by
  have one := slice_byte own.bytes (i := 0) (by omega)
  have two := slice_byte own.bytes (i := 1) (by omega)
  have three := slice_byte own.bytes (i := 22) (by omega)
  rw [show data + word 0 = data by simp [word]] at one
  rw [one, show data + 1#64 = data + word 1 from rfl, two,
    show data + 22#64 = data + word 22 from rfl, three]
  congr 1
  have test (x y : UInt8) : (x.toBitVec = y.toBitVec) = (x = y) := by rw [UInt8.toBitVec_inj]
  simp only [Script.isPayToScriptHash, len, List.getElem?_eq_getElem (show 0 < code.length by omega),
    List.getElem?_eq_getElem (show 1 < code.length by omega),
    List.getElem?_eq_getElem (show 22 < code.length by omega), Bool.and_eq_true, beq_iff_eq,
    Option.some.injEq, true_and, and_assoc, eq_iff_iff]
  rw [← test, ← test, ← test]
  rfl

/-- The low byte of the result is the value of the reference function. -/
theorem hashTest (linked : Linked p m) (room : StackRoom p 0 32 0 sp)
    (top : r 4 = sp + 24#64) (obj : r 7 = script) (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : Apart (sp, 32) (fs + 40#64, 8))
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 24#64) 8 = back)
    (user : back.toNat < 2 ^ 47) (own : ScriptAt p m script data code)
    (apart : Apart (sp, 32) (script, 32)) (clear : Apart (sp, 32) (data, code.length)) :
    CheckedArrives p ⟨hashEntry, r, f, m, fs⟩ (fun t => t.pc = back ∧ t.fsBase = fs ∧
      t.regs 4 = sp + 32#64 ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧
      (t.regs 0).truncate 8 = (if Script.isPayToScriptHash code then (1 : BitVec 8) else 0) ∧
      Changes [(sp, 32)] m t.mem) := by
  have guardGap : DisjointRead (sp - BitVec.ofNat 64 0) (0 + 32) (fs + 40#64) 8 := by
    rw [BitVec.sub_zero]
    exact away.reads
  obtain ⟨start, u, path, pc, tls', top', ptr, saved, keep, cells⟩ :=
    hashEnter (f := f) linked room top obj tls canary link own apart
  obtain ⟨pc', regs, flags, mem, fs'⟩ := u
  dsimp only at pc tls' top' ptr saved keep cells
  subst pc tls'
  replace keep := frameSlots (n := 32) keep (by decide)
  have at_ := own.frame keep apart clear
  have linked' := linked.trace path
  have canary' := (frameKeeps keep away).trans canary
  obtain ⟨w, path', pc2, tls2, regs2, mem2, value⟩ : ∃ w, CheckedTrace p
      ⟨hashEntry + (if code.length = 23 then 72 else 35), regs, flags, mem, fs'⟩ w ∧
      w.pc = hashEntry + 37 ∧ w.fsBase = fs' ∧ (∀ j, j ≠ 0 → j ≠ 7 → w.regs j = regs j) ∧
      w.mem = mem ∧ (w.regs 0).truncate 8 =
        (if Script.isPayToScriptHash code then (1 : BitVec 8) else 0) := by
    by_cases fits : code.length = 23
    · rw [ite_eq_left fits]
      obtain ⟨-, w, path', rest⟩ := hashBytes (f := flags) linked' (ptr fits) (fits ▸ at_.read)
        (Btcd.RiscV.readByte ..) (Btcd.RiscV.readByte ..) (Btcd.RiscV.readByte ..)
      rw [hashBytes_eq at_ fits] at rest
      exact ⟨w, path', rest⟩
    · rw [ite_eq_right fits]
      have ex := (linked' .scriptHash).2
      have code' := (linked' .scriptHash).1
      simp only [Interpreter.Code.base, Interpreter.Code.image] at code' ex
      have no : Script.isPayToScriptHash code = false := by simp [Script.isPayToScriptHash, fits]
      suffices h : CheckedArrives p ⟨hashEntry + 35, regs, flags, mem, fs'⟩ _ from h.2
      x86_steps 1 code' ex code' [no] 37
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, by simp +contextual [put_apply],
        rfl, by simp [put_apply]⟩
  obtain ⟨pc3, regs3, flags3, mem3, fs3⟩ := w
  dsimp only at pc2 tls2 regs2 mem2 value
  subst pc2 tls2 mem2
  obtain ⟨-, x, path'', pc4, tls4, top4, regs4, mem4⟩ := hashLeave (f := flags3) linked' room
    ((regs2 4 (by decide) (by decide)).trans top') tls canary' cells user
  refine ⟨start, x, (path.trans path').trans path'', pc4, tls4, top4, fun j mem => ?_, ?_,
    mem4 ▸ keep⟩
  · have ne : j ≠ 2 ∧ j ≠ 4 ∧ j ≠ 0 ∧ j ≠ 7 := by
      revert j; decide
    rw [regs4 j ne.1 ne.2.1, regs2 j ne.2.2.1 ne.2.2.2, saved j mem]
  · rw [regs4 0 (by decide) (by decide)]
    exact value

end BtcLean.Impl.ISA.X86.ScriptHash
