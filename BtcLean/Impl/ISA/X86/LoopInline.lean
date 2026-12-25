import BtcLean.Impl.ISA.LoopLink
import BtcLean.Impl.ISA.X86.LoopBlock
import BtcLean.Impl.ISA.X86.LoopSpilled

/-!
  # From the entry of btcd's x86-64 dispatcher to a block and back

  A proof of one opcode starts at its block and ends where the dispatcher
  removes its frame. This module does the part before and after.

  Checked claims:
  * If the block of an opcode does what the Script rule says, then the
    dispatcher does so.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

/-- The state at the block of an opcode. The variables of `v` are those of the
dispatcher. -/
structure AtBlock (j : Job) (v : Visit) (off : Nat) (s : State) : Prop where
  /-- Execution is at the block, in the frame of the dispatcher. -/
  run : Runs (btcdAMD64DispatchOpcodeBase + word off) (v.a.sp - word 104) v.g s
  /-- The permitted addresses are user addresses. -/
  user : Canonical j.p
  /-- The arguments of the dispatcher. -/
  args : dispatchArgs j.pl.vm (record btcdAMD64OpcodesBase v.op) v.data s.regs
  /-- The opcode. -/
  byte : s.regs 2 = wide v.op
  /-- The arguments on the stack. -/
  spilled : Spilled j.pl.vm v.data (v.a.sp - word 104) s.mem
  /-- The memory. -/
  given : Given (j.under 104) v s.mem

/-- The state where the dispatcher removes its frame after the opcode. -/
def AtLeave (j : Job) (v : Visit) (s t : State) : Prop :=
  ∃ back n, Resumes back n ∧
    Runs (btcdAMD64DispatchOpcodeBase + word back) (v.a.sp - word 104) v.g t ∧
    After (j.under 104) v s.mem (opcodeRule j.ctx v.op v.data.bytes v.next v.st) (t.regs 0) t.mem

variable {j : Job} {lib : Library} {op : UInt8} {off : Nat}

/-- The dispatcher does what the Script rule says for an opcode if the block of
the opcode does. -/
theorem dispatch_inline (known : ∀ I m, j.extra I m → Dispatches j.p I m) (at_ : leaf op = off)
    (run : ∀ (v : Visit) (s : State), v.op = op → AtBlock j v off s →
      Served j.p lib (AtLeave j v s) s) :
    Handles (j.under 104) lib btcdAMD64DispatchOpcodeBase dispatchArgs op := by
  rintro v ⟨_, r, f, m, fs⟩ rfl ⟨⟨rfl, stack, thread, low, high⟩, ret, user, args, given⟩
  dsimp only at stack thread low high ret args given ⊢
  have deep : j.need + 104 ≤ v.a.depth := given.area.1
  have top := given.area.2
  have fr := given.frame
  have code := known _ _ given.extra
  have writes : Changes [(v.a.sp - word 104, 104), slots v.a.sp] m
    (saved m (v.a.sp - word 104) r) := saved_writes _
  have touched := given.touch (area_writes fr.held (by omega) (by omega) writes)
  refine .block (dispatch_start user fr (by omega) (by omega) code stack thread args.2.1)
    fun ⟨_, r1, f1, m1, fs1⟩ ⟨pc1, sp1, _, byte1, regs1, mem1⟩ => ?_
  dsimp only at pc1 sp1 byte1 regs1 mem1
  subst pc1 mem1
  rw [at_]
  have still {k : Nat} (far : k ≠ 2 ∧ k ≠ 4 ∧ k ≠ 5 ∧ k ≠ 8) : r1 k = r k :=
    regs1 k far.1 far.2.1 far.2.2.1 far.2.2.2
  have spilled := saved_spilled (sp := v.a.sp - word 104) (m := m) args
  obtain ⟨vm, rec, ptr, len, cap⟩ := args
  refine (run v ⟨_, r1, f1, _, fs1⟩ rfl {
    run := ⟨rfl, sp1, (still (by decide)).trans thread, (still (by decide)).trans low,
      (still (by decide)).trans high⟩
    user := user
    args := ⟨(still (by decide)).trans vm, (still (by decide)).trans rec,
      (still (by decide)).trans ptr, (still (by decide)).trans len,
      (still (by decide)).trans cap⟩
    byte := byte1
    spilled := spilled
    given := touched }).bind fun t ⟨back, n, resumes, run2, done⟩ => ?_
  have extra2 := j.steady _ _ _ t.mem touched.extra fun x mem =>
    ⟨mem, (touched.holds.inputs (J := v.I) touched.frame touched.area.2.ge done.1 x mem).2⟩
  have code2 := (known _ _ extra2).code
  have all := done.before given (by omega) writes
  have home : v.a.sp - word 104 + word 104 = v.a.sp := BitVec.sub_add_cancel _ _
  have over : v.a.sp - word 104 + word 112 = v.a.sp + 8 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have link := After.link given all
  refine Served.block (leave_run resumes code2.2.2 code2.1 run2
    (user.read (fr.held.low (k := 104) (n := 112) fr.held.read (by omega) (by omega)))
    (by rw [home, link]; exact ret)) fun u ⟨back2, rax, _, mem2⟩ => .done ?_
  rw [home, over, link] at back2
  refine ⟨?_, by rw [rax, mem2]; exact all⟩
  change Runs (readLE m (r 4) 8) (r 4 + 8) (r 14) u
  rwa [stack, thread]

end BtcLean.Impl.ISA.X86.Loop
