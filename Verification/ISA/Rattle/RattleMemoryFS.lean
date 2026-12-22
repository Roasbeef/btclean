import RattleMemoryAddress
import RattleEffects
import BtcLean.Impl.ISA.X86.ExecuteDispatchTls

/-!
  # FS-relative reads in long mode

  The stack guard in IsFinalTx lives at FS plus a nonnegative displacement.
  Rattle can check the offset and the thread base separately before
  translating the final address. Both checks pass when the offset range
  and base are low canonical addresses and the final word is permitted.

  Checked claims:
  * Changes confined to integer state preserve the FS base.
  * One successful small-machine instruction preserves agreement on FS.
  * A naturally aligned FS-relative word issues one translation and load.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {s t : State} {r q : Regs} {permit : Word → Prop} {d : Word}

/-- The Rattle frame for an integer instruction keeps the thread-local base. -/
theorem Controls.fs (h : Controls r q) : q.fs.base = r.fs.base := by
  rw [show q = _ from h]

/-- When an integer dispatch and a small-machine instruction both
finish, the two thread bases still agree. -/
theorem Controls.sameFS {op : Instruction} {n : Nat} (h : Controls r q)
    (same : r.fs.base = s.fsBase) (exec : execute op n s = some t) : q.fs.base = t.fsBase :=
  h.fs.trans (same.trans (execute_fsBase exec).symm)

/-- An FS override and a displacement with no base or index registers. -/
def fsAddress (disp : Word) : Address := ⟨.fs, .regs none none, disp, .b64⟩

/-- The corresponding segmented operand on the small machine. -/
def fsOperand (disp : Word) : Operand := .mem true none none 0 disp

private theorem effective_fs (e : Sem.Env) (r : Regs) (d : Word) :
    effectiveAddress (fsAddress d) e r = .ret (d, r) := by
  change Prog.ret ((0 : Word) + d, r) = _
  rw [show (0 : Word) + d = d from BitVec.zero_add d]

private theorem offset_span (low : d.toNat + 8 ≤ 2 ^ 47) :
    UserSpan (fun _ => True) d 8 := by
  refine ⟨by omega, ?_⟩
  intro i hi
  refine ⟨?_, trivial⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  omega

private theorem thread_address (e : Sem.Env) (flat : Flat r) (same : r.fs.base = s.fsBase)
    (user : s.fsBase.toNat < 2 ^ 47) (low : d.toNat + 8 ≤ 2 ^ 47)
    (span : UserSpan permit (s.fsBase + d) 8) :
    Sem.linearAddress .fs d 8 .read e r = .ret (s.fsBase + d, r) := by
  have start : Segmentation.start r .fs d = s.fsBase + d := by
    rw [Segmentation.start, Regs.addressWidth, Regs.in64BitMode, flat.1]
    change r.fs.base + d = _
    rw [same]
  have linear : Sem.lift (Segmentation.linear r .fs d 8 .read) e r =
      .ret (s.fsBase + d, r) := by
    rw [Sem.lift, segment_at flat start (.inr rfl) span]
    rfl
  have offset := canonical_range r (.inr rfl) (offset_span low)
  have base : Segmentation.canonicalBase r r.fs.base = true := by
    rw [Segmentation.canonicalBase, same]
    split
    · exact canonical_user r _ user
    exact canonical_user { r with cr4.la57 := false } _ user
  have clear : Bits.msb d = false := by
    change d.toNat.testBit 63 = false
    exact Nat.testBit_lt_two_pow (by omega)
  have lass : Sem.checkLass .fs (s.fsBase + d) 8 .read e r = .ret ((), r) := by
    change Sem.raiseIf (Segmentation.lassViolation r _ (s.fsBase + d) 8) _ e r = _
    rw [Segmentation.lassViolation, flat.2.2.2]
    rfl
  unfold Sem.linearAddress
  rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl), bind_ret _ linear]
  simp only [Segmentation.longModeBase, Segmentation.wrapsUp, offset, base, clear,
    Bool.not_true, Bool.and_false, Bool.false_and]
  exact bind_ret (fun _ => pure (s.fsBase + d)) lass

/-- In flat user mode, a permitted and aligned 64-bit FS-relative read
requests the translated word and leaves all registers unchanged. -/
theorem read_fs (e : Sem.Env) (flat : Flat r) (same : r.fs.base = s.fsBase)
    (user : s.fsBase.toNat < 2 ^ 47) (low : d.toNat + 8 ≤ 2 ^ 47)
    (span : UserSpan permit (s.fsBase + d) 8) (aligned : (s.fsBase + d).toNat % 8 = 0) :
    ReadsAt (readMem .b64 (fsAddress d) e r) s.mem (s.fsBase + d) 8
      (.ret (readLE s.mem (s.fsBase + d) 8, r)) := by
  have tr : Translates (locateMem (fsAddress d) 8 .read e r)
      .read (s.fsBase + d) 8 (fun p => .ret (List.range' p 8, r)) := by
    unfold locateMem
    rw [bind_ret _ (effective_fs e r d)]
    exact locate_linear flat (thread_address e flat same user low span) (.inr rfl) aligned
  exact tr.load e s.mem 64 (.inr rfl) rfl

#assert_axioms Controls.fs
#assert_axioms Controls.sameFS
#assert_axioms read_fs

end BtcLean.Impl.ISA.X86.Rattle
