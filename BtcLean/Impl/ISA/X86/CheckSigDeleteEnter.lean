import BtcLean.Impl.ISA.X86.CheckSigDeleteStart

/-!
  # The entry and exit of FindAndDelete on x86-64

  The prologue saves the caller's registers and tests the pattern. A
  legacy signature push is never empty.

  Checked claims:
  * A nonempty pattern leads on to the scan.
  * The epilogue restores the caller's registers.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs script pattern back guard pptr : Word} {pcap : Nat} {pat : List UInt8}

/-- The prologue finds a nonempty pattern. -/
theorem deleteEnter (linked : Linked p m) (room : StackRoom p 4112 192 0 sp)
    (top : r 4 = sp + 184#64) (kept : ∀ j ∈ calleeSaved, r j = g j)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 4112) 4304 (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 184#64) 8 = back)
    (one : r 7 = script) (two : r 6 = pattern) (access : UserSpan p.readable pattern 32)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4112) 4304 pattern 32)
    (target : HeapScript m pattern pptr pcap pat) (some : 0 < pat.length) :
    CheckedArrives p ⟨delete + 0, r, f, m, fs⟩ (fun t => t.pc = delete + 60 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 7 = script ∧ t.regs 6 = pattern ∧
      Changes (spots sp [(16, 8), (120, 64)]) m t.mem ∧
      readLE t.mem (sp + 16#64) 8 = script ∧ Slots t.mem sp (deleteSaved g guard back)) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  rw [calleeSaved_all] at kept
  have field := target.field
  have a28 : UserSpan p.readable (pattern + 28#64) 4 := access.field 28 4 (by decide)
  have g28 := gap.field 28 4 (by decide)
  have shortp := target.short
  have some2 : (word pat.length == 0#64) = false := by
    rw [show 0#64 = word 0 from rfl, Counts.same (by omega) (by decide)]
    simpa using some.ne'
  have low := Counts.low (n := pat.length) (by omega)
  rcases target.form with ⟨short, -, rfl, -⟩ | ⟨-, block⟩
  · rw [sizeField, ite_eq_left rfl] at field
    have value := Counts.value (n := pat.length) (by omega)
    have direct := Counts.inline (n := pat.length) (by omega)
    x86_steps 9 linked ex room [top, one, two, field, StackReads.foreign away,
      StackReads.foreignTop away, StackReads.foreign g28, StackReads.foreignTop g28, canary, low,
      value, direct, short, some2, Counts.low28, decide_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, by simp [put_apply, one],
      by simp [put_apply, two], ?_, ?_, ?_⟩
    · spot_changes
    · x86_norm [one]
    · simp only [Slots, deleteSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [canary, kept, link]
  · have field := block.size
    have low29 := Counts.low (n := pat.length + 29) (by omega)
    have value := Counts.value (n := pat.length + 29) (by omega)
    have direct := Counts.inline (n := pat.length + 29) (by omega)
    x86_steps 9 linked ex room [top, one, two, field, StackReads.foreign away,
      StackReads.foreignTop away, StackReads.foreign g28, StackReads.foreignTop g28, canary, low,
      low29, value, direct, Counts.biased, Counts.unbias, some2, Counts.low28, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, by simp [put_apply, one],
      by simp [put_apply, two], ?_, ?_, ?_⟩
    · spot_changes
    · x86_norm [one]
    · simp only [Slots, deleteSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [canary, kept, link]

/-- The epilogue leaves the memory alone. -/
theorem deleteLeave (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE m (fs + 40#64) 8 = guard)
    (saved : Slots m sp (deleteSaved g guard back)) (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨delete + 1095, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp + 192#64 ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧
      t.mem = m) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  simp only [Slots, deleteSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at saved
  obtain ⟨s8, s24, s32, s40, s48, s56, s64, s72, -⟩ := saved
  x86_steps 1 linked ex room [top, s8, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, s24, s32, s40, s48, s56, s64, s72,
    calleeSaved_all]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, by stack_access room, by stack_access room, user, trivial, trivial, ?_⟩
  simp

end BtcLean.Impl.ISA.X86.CheckSig
