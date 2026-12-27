import BtcLean.Impl.ISA.LoopLink
import BtcLean.Impl.ISA.RV64.LoopBlock
import BtcLean.Impl.ISA.RV64.LoopLeaf

/-!
  # The opcodes that btcd's RV64 dispatcher handles in its own code

  The compiler has inlined the functions of some opcodes into the dispatcher.
  A proof of such an opcode starts at its block and ends where the dispatcher
  restores its link. This module does the part before and after.

  Checked claims:
  * If the block of an opcode does what the Script rule says, then the
    dispatcher does so.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

/-- The state at the block of an opcode. The variables of `v` are those of the
dispatcher. -/
structure AtBlock (j : Job) (v : Visit) (off : Nat) (s : State) : Prop where
  /-- Execution is at the block. -/
  pc : s.pc = btcdRV64DispatchOpcodeBase + word off
  /-- The frame of the dispatcher. -/
  stack : s.regs 2 = v.a.sp - word 104
  /-- The goroutine. -/
  thread : s.regs 27 = v.g
  /-- The arguments of the dispatcher and the constants of the switch. -/
  regs : Landed v.op j.pl.vm v.data s.regs
  /-- The memory. -/
  given : Given (j.under 104) v s.mem

/-- The state where the dispatcher restores its link after the opcode. -/
def AtLeave (j : Job) (v : Visit) (s t : State) : Prop :=
  ∃ back, Resumes back ∧ t.pc = btcdRV64DispatchOpcodeBase + word back ∧
    t.regs 2 = v.a.sp - word 104 ∧ t.regs 27 = v.g ∧
    readLE t.mem (v.a.sp - word 104) 8 = readLE s.mem (v.a.sp - word 104) 8 ∧
    After (j.under 104) v s.mem (opcodeRule j.ctx v.op v.data.bytes v.next v.st) (t.regs 10) t.mem

variable {j : Job} {lib : Library} {op : UInt8} {off : Nat}

/-- The dispatcher does what the Script rule says for an opcode if the block of
the opcode does. -/
theorem dispatch_inline (known : ∀ I m, j.extra I m → Dispatches j.p I m) (at_ : leaf op = off)
    (run : ∀ (v : Visit) (s : State), v.op = op → AtBlock j v off s →
      Served j.p lib (AtLeave j v s) s) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs op := by
  rintro v ⟨_, r, m⟩ rfl ⟨rfl, ret, stack, thread, ⟨vm, rec, ptr, len, cap⟩, given⟩
  dsimp only at ret stack thread vm rec ptr len cap given ⊢
  have deep : j.need + 104 ≤ v.a.depth := given.area.1
  have top := given.area.2
  have f := given.frame
  have code := known _ _ given.extra
  refine .block (dispatch_start f (by omega) (by omega) code stack thread rec)
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, regs1, mem1⟩ => ?_
  dsimp only at pc1 sp1 regs1 mem1
  subst pc1
  have writes : Changes [(v.a.sp - word 104, 104), slots v.a.sp] m m1 := by
    rw [mem1]
    exact saved_writes _ _ _
  have touched := given.touch (area_writes f.held (by omega) (by omega) writes)
  have keep : readLE m1 (v.a.sp - word 104) 8 = r 1 := by
    rw [mem1]
    have := Segwit.puts_new (m := m) (sp := v.a.sp - word 104) (off := 0) (v := r 1)
      (l := [(0, 8, r 1), (0, 8, r 1), (128, 8, r 12)]) rfl
    rwa [show v.a.sp - word 104 + word 0 = v.a.sp - word 104 from BitVec.add_zero _] at this
  have g1 : r1 27 = v.g :=
    (regs1 27 (by decide)).trans ((settled_far (.inr (by decide))).trans thread)
  rw [at_]
  refine (run v ⟨_, r1, m1⟩ rfl ⟨rfl, sp1, g1, ⟨r, ⟨vm, rec, ptr, len, cap⟩, regs1⟩,
    touched⟩).bind fun ⟨_, r2, m2⟩ ⟨back, resumes, pc2, sp2, g2, link2, done⟩ => ?_
  dsimp only at pc2 sp2 g2 link2 done
  subst pc2
  have extra2 := j.steady _ _ _ m2 touched.extra fun x mem =>
    ⟨mem, (touched.holds.inputs (J := v.I) touched.frame touched.area.2.ge done.spent x mem).2⟩
  have code2 := (known _ _ extra2).code
  have low := f.callee (k := 104) (d := 0) (top := 48) (by omega) (by omega) rfl
  have slot : DataAccess j.p.readable (r2 2) 8 := by
    rw [sp2]
    have := low.load (off := 0) (by simp [StackArea.callee]) rfl
    rwa [show (v.a.callee 104 0 48).sp + word 0 = v.a.sp - word 104 from BitVec.add_zero _] at this
  refine Served.block (leave_run resumes.2 code2.2.2 code2.1 slot)
    fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3, res, mem3⟩ => .done ?_
  dsimp only at pc3 sp3 g3 res mem3
  subst mem3
  refine ⟨⟨?_, ?_, ?_⟩, by dsimp only; rw [res]; exact done.before given (by omega) writes⟩
  · dsimp only
    rw [pc3, sp2]
    exact (congrArg (· &&& ~~~1) (link2.trans keep)).trans ret
  · dsimp only
    rw [sp3, sp2, stack]
    exact BitVec.sub_add_cancel _ _
  · dsimp only
    rw [g3, g2, thread]

end BtcLean.Impl.ISA.RV64.Loop
