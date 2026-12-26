import BtcLean.Impl.ISA.X86.LoopLeaf
import BtcLean.Impl.ISA.X86.LoopPressed

/-!
  # The dispatcher of btcd with more than 1,000 items on x86-64

  Checked claims:
  * If the block of an opcode leaves an error or too many items, then the
    dispatcher returns with this result.
  * The same holds for a block that calls a function.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

/-- The state at the block of an opcode if the stack has more items than the limit. -/
structure AtPressed (j : Job) (v : Visit) (J : Word → Prop) (off : Nat) (s : State) : Prop where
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
  /-- The contract of the loop without the room. -/
  poised : Poised (j.under 104) v s.mem
  /-- The premises for the many items. -/
  crammed : Crammed j v J s.mem

variable {j : Job} {lib : Library} {v : Visit} {J : Word → Prop} {off back n : Nat} {fn : Word}
  {args : Args} {s t : State}

/-- The state where the dispatcher removes its frame after a push that found too many items. -/
def PressedLeave (j : Job) (v : Visit) (s t : State) : Prop :=
  ∃ back n, Resumes back n ∧
    Runs (btcdAMD64DispatchOpcodeBase + word back) (v.a.sp - word 104) v.g t ∧
    Overrun j v s.mem (t.regs 0) t.mem

/-- The dispatcher returns the result of the block. -/
theorem pressed_inline (known : ∀ I m, j.extra I m → Dispatches j.p I m) (at_ : leaf v.op = off)
    (run : ∀ s : State, AtPressed j v J off s → Served j.p lib (PressedLeave j v s) s)
    (e : Pressed (j.under 104) v J btcdAMD64DispatchOpcodeBase dispatchArgs s) :
    Served j.p lib (fun t => Back s t ∧ Overrun j v s.mem (t.regs 0) t.mem) s := by
  obtain ⟨_, r, f, m, fs⟩ := s
  obtain ⟨⟨rfl, stack, thread, low, high⟩, ret, user, args, given, crammed⟩ := e
  dsimp only at stack thread low high ret args given crammed ⊢
  have crammed : Crammed j v J m := { crammed with }
  have deep : j.need + 104 ≤ v.a.depth := given.area.1
  have top := given.area.2
  have fr := given.frame
  have code := known _ _ given.extra
  have writes : Changes [(v.a.sp - word 104, 104), slots v.a.sp] m
    (saved m (v.a.sp - word 104) r) := saved_writes _
  have same := area_writes fr.held (by omega) (by omega) writes
  have touched := given.touch same
  have crammed1 := crammed.touch fr given.holds same
  refine .block (dispatch_start user fr (by omega) (by omega) code stack thread args.2.1)
    fun ⟨_, r1, f1, m1, fs1⟩ ⟨pc1, sp1, _, byte1, regs1, mem1⟩ => ?_
  dsimp only at pc1 sp1 byte1 regs1 mem1
  subst pc1 mem1
  rw [at_]
  have still {k : Nat} (far : k ≠ 2 ∧ k ≠ 4 ∧ k ≠ 5 ∧ k ≠ 8) : r1 k = r k :=
    regs1 k far.1 far.2.1 far.2.2.1 far.2.2.2
  have spilled := saved_spilled (sp := v.a.sp - word 104) (m := m) args
  obtain ⟨vm, rec, ptr, len, cap⟩ := args
  refine (run ⟨_, r1, f1, _, fs1⟩ {
    run := ⟨rfl, sp1, (still (by decide)).trans thread, (still (by decide)).trans low,
      (still (by decide)).trans high⟩
    user := user
    args := ⟨(still (by decide)).trans vm, (still (by decide)).trans rec,
      (still (by decide)).trans ptr, (still (by decide)).trans len,
      (still (by decide)).trans cap⟩
    byte := byte1
    spilled := spilled
    poised := touched
    crammed := crammed1 }).bind fun t ⟨back, n, resumes, run2, done⟩ => ?_
  have kept := Overrun.inputs (j := j) { touched with area := ⟨by omega, top⟩ } crammed1 done
  have code2 := (known _ _ (j.steady _ _ _ t.mem crammed1.extra fun x mem =>
    ⟨mem, kept x mem⟩)).code
  have poised : Poised j v m := { given with area := ⟨by omega, top⟩ }
  have all := done.before poised (by omega) writes
  have home : v.a.sp - word 104 + word 104 = v.a.sp := BitVec.sub_add_cancel _ _
  have over : v.a.sp - word 104 + word 112 = v.a.sp + 8 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have link := all.link poised crammed
  refine Served.block (leave_run resumes code2.2.2 code2.1 run2
    (user.read (fr.held.low (k := 104) (n := 112) fr.held.read (by omega) (by omega)))
    (by rw [home, link]; exact ret)) fun u ⟨back2, rax, _, mem2⟩ => .done ?_
  rw [home, over, link] at back2
  refine ⟨?_, by rw [rax, mem2]; exact all⟩
  change Runs (readLE m (r 4) 8) (r 4 + 8) (r 14) u
  rwa [stack, thread]

/-- The dispatcher calls a function from its frame, and the function leaves an error or too many
items. -/
theorem pressed_here (poised : Poised (j.under 112) v s.mem) (crammed : Crammed j v J s.mem)
    (user : Canonical j.p)
    (enters : Enters fn (btcdAMD64DispatchOpcodeBase + word back) (v.a.sp - word 104) v.g s.mem t)
    (low : (btcdAMD64DispatchOpcodeBase + word back).toNat < 2 ^ 47)
    (pass : args j.pl.vm (record btcdAMD64OpcodesBase v.op) v.data t.regs) {err : Word → Word}
    (run : Pressed j (v.lower 112) J fn args t → Served j.p lib (fun u => Back t u ∧
      Overrun j (v.lower 112) t.mem (err (u.regs 0)) u.mem) t) :
    Served j.p lib (fun u =>
      Runs (btcdAMD64DispatchOpcodeBase + word back) (v.a.sp - word 104) v.g u ∧
        Overrun j v s.mem (err (u.regs 0)) u.mem ∧ ∀ x, J x → u.mem x = s.mem x) t := by
  have deep : j.need + 112 ≤ v.a.depth := poised.area.1
  have top := poised.area.2
  have down : v.a.sp - word 104 - 8 = v.a.sp - word 112 := BitVec.sub_sub _ _ _
  have writes : Changes [(v.a.sp - word 112, 112), slots v.a.sp] s.mem t.mem := by
    rw [enters.2, down]
    exact .store (off := 0) (List.mem_cons_self) (by decide) (BitVec.add_zero _).symm _ _
  have same := area_writes poised.frame.held (by omega) (by omega) writes
  have link : readLE t.mem (v.a.sp - word 112) 8 = btcdAMD64DispatchOpcodeBase + word back := by
    rw [enters.2, down]
    exact Scan.read_eight _ _ _
  refine (run {
    run := by
      have := enters.1
      rwa [down] at this
    canonical := by
      change (readLE t.mem (v.a.sp - word 112) 8).toNat < _
      rwa [link]
    user := user
    args := pass
    poised := poised.lower same rfl
    crammed := crammed.lower poised same }).mono fun u ⟨back, done⟩ => ?_
  have all : Overrun j v s.mem (err (u.regs 0)) u.mem :=
    Overrun.raise (j := j) poised (by decide) writes done
  exact ⟨enters.back back, all,
    Overrun.inputs (j := j) { poised with area := ⟨by omega, top⟩ } crammed all⟩

end BtcLean.Impl.ISA.X86.Loop
