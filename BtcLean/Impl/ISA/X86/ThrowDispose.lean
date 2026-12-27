import BtcLean.Impl.ISA.X86.CheckSigVectorStorage
import BtcLean.Impl.ISA.X86.ThrowArea
import BtcLean.Impl.ISA.X86.ThrowTextCode

/-!
  # The release of the error's text on x86-64

  The exception object has its own copy of the text. So the constructor of
  `CScriptNum` releases the string before it throws.

  Checked claims:
  * `disposeText`: a string with its own block hands the block to the sized
    delete, which returns to the caller.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs q back buf guard : Word} {mine news : List (Word × Nat)} {k : Nat}
  {r g : Nat → Word} {f : Flags} {u : State} {post : State → Prop}

/-- The function ends with a jump to the sized delete. -/
private theorem disposeCode (code : ThrowLinked p m) (_room : ThrowRoom p q)
    (top : r 4 = q + 18446744073709551608#64)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (awayGuard : DisjointRead (q - BitVec.ofNat 64 16392) 16472 (fs + 40#64) 8)
    (at_ : r 7 = q) (first : readLE m q 8 = buf) (size : readLE m (q + 16#64) 8 = 22)
    (own : buf ≠ q + 16#64) :
    CheckedArrives p ⟨coreAMD64StringDisposeBase, r, f, m, fs⟩ (fun t =>
      t.pc = HeapService.delete.base ∧ t.fsBase = fs ∧ t.regs 4 = q + 18446744073709551608#64 ∧
      t.regs 7 = buf ∧ t.regs 6 = word 23 ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧
      Changes (spots q [(18446744073709551592#64, 8)]) m t.mem) := by
  have linked := (code .dispose).1
  have ex := (code .dispose).2
  simp only [ThrowCode.base, ThrowCode.image] at linked ex
  rw [show coreAMD64StringDisposeBase = coreAMD64StringDisposeBase + 0 by decide]
  have far : (buf == q + 16#64) = false := beq_eq_false_iff_ne.mpr own
  x86_steps 4 linked ex _room [top, at_, guardAt, StackReads.foreign awayGuard, far, first, size,
    BitVec.sub_self, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only [HeapService.base]; decide, rfl, rfl, rfl,
    rfl, by simp [calleeSaved, put_apply], by spot_changes⟩

/-- The stack below the caller. -/
def belowSlots : List (Word × Nat) := [(18446744073709535224#64, 16392)]

/-- The block of the text is released. -/
theorem disposeText (code : ThrowLinked p base) (ses : Session p H lib S base fs)
    (frame : StackFrame S 16392 80 q) (call : Calling q fs g m coreAMD64StringDisposeBase back u)
    (df : u.directionFlag = false) (user : back.toNat < 2 ^ 47) (at_ : u.regs 7 = q)
    (first : readLE u.mem q 8 = buf) (size : readLE u.mem (q + 16#64) 8 = 22)
    (work : HeapWork H S base u.mem ((buf, 23) :: mine) k)
    (trail : HeapTrail H (spots q [(18446744073709535224#64, 16472)]) start u.mem news)
    (known : (buf, 23) ∈ news)
    (next : ∀ v, CallSite q fs g back v → H.Keeps ((buf, 23) :: spots q belowSlots) u.mem v.mem →
      HeapWork H S base v.mem mine k →
      HeapTrail H (spots q [(18446744073709535224#64, 16472)]) start v.mem news →
      Served p lib post v) : Served p lib post u := by
  have room : ThrowRoom p q := frame.room ses (by decide)
  have linkAt := call.link
  rw [call.top, linkSlot_eq] at linkAt
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, rfl, -, top, kept⟩ := call
  dsimp only at *
  rw [linkSlot_eq] at top
  have away := work.away _ List.mem_cons_self
  have own : buf ≠ q + 16#64 := by
    rintro rfl
    exact away _ (hits_offset (a := q + 16#64) (i := 0) (by decide : 0 < 23))
      ((frame.slot 16#64 23 (by decide)) _ (hits_offset (by decide : 0 < 23)))
  obtain ⟨-, t, path, pc, tls, top1, rdi, rsi, same, keep⟩ := disposeCode (f := f)
    (code.work ses work) room top (ses.canary work) ses.tls (frame.guard ses) at_ first size own
  obtain ⟨work1, trail1⟩ := frame.stored work trail keep (by decide) (by decide)
  have link1 := (keep.read (spots_clear (by decide))).trans linkAt
  rw [← linkSlot_eq] at link1 top1
  have call1 : Calling q fs0 g t.mem HeapService.delete.base back t :=
    ⟨pc, tls, (same_store link1).symm, top1, fun j mem => (same j mem).trans (kept j mem)⟩
  refine .code path (destroyBlock ses frame (by decide) (by decide) call1
    (path.direction.trans df) user work1 (by decide) trail1
    ⟨_, List.mem_singleton_self _, .offsets (by decide)⟩
    ⟨_, List.mem_append_right _ known, .refl⟩ rdi rsi fun v site keep2 work2 trail2 =>
      next v site ?_ work2 trail2)
  refine Heap.Keeps.trans ((Heap.Keeps.changes keep (frame.owned work (by decide))).parts ?_)
    (keep2.parts ?_)
  · exact List.forall_mem_singleton.mpr ⟨(q + 18446744073709535224#64, 16392),
      by simp [spots, belowSlots], .offsets (by decide)⟩
  · exact List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, .refl⟩, List.forall_mem_singleton.mpr
      ⟨(q + 18446744073709535224#64, 16392), by simp [spots, belowSlots], .offsets (by decide)⟩⟩

end BtcLean.Impl.ISA.X86.Interpreter
