import BtcLean.Impl.ISA.X86.LoopLeaf
import BtcLean.Impl.ISA.X86.LoopPressedCall
import BtcLean.Impl.ISA.X86.LoopPresses

/-!
  # The dispatcher of btcd with more than 1,000 items on x86-64

  Checked claims:
  * If the block of an opcode leaves an error or too many items, then the
    dispatcher returns with this result.
  * The same holds for a block that calls a function and for one that pushes a
    number.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

variable {j : Job} {lib : Library} {v : Visit} {J : Word → Prop} {off back n : Nat} {fn : Word}
  {args : Args} {s t : State}

/-- The state where the dispatcher removes its frame after a push that found too many items. -/
def PressedLeave (j : Job) (v : Visit) (s t : State) : Prop :=
  ∃ back n, Resumes back n ∧
    Runs (btcdAMD64DispatchOpcodeBase + word back) (v.a.sp - word 104) v.g t ∧
    Overrun j v s.mem (t.regs 0) t.mem

/-- The dispatcher returns the result of the block. -/
theorem pressed_inline (known : ∀ I m, j.extra I m → Dispatches j.p I m) (at_ : leaf v.op = off)
    (run : ∀ s : State, AtSpot j v off s → Crammed j v J s.mem →
      Served j.p lib (PressedLeave j v s) s)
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
    poised := touched } crammed1).bind fun t ⟨back, n, resumes, run2, done⟩ => ?_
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

/-- The code of the dispatcher after such a call. -/
theorem Packed.code (known : ∀ I m, j.extra I m → Dispatches j.p I m) {heap : Memory}
    (c : Crammed j v J s.mem) (same : ∀ x, J x → heap x = s.mem x) : Dispatches j.p J heap :=
  known _ _ (j.steady _ _ _ heap c.extra fun x mem => ⟨mem, same x mem⟩)

/-- A block that calls one function returns the result of this function. -/
theorem pressed_call {op : UInt8} (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (b : CallBlock j op off back fn args (· 0)) (run : Presses j lib fn args op) :
    Presses (j.under 112) lib btcdAMD64DispatchOpcodeBase dispatchArgs op := by
  intro v J s same e
  refine pressed_inline (j := j.under 8) known (same ▸ b.leaf) (fun s spot crammed => ?_) e
  subst same
  have crammed' : Crammed j v J s.mem := { crammed with }
  refine .block (b.go v s rfl spot (known _ _ crammed.extra).free) fun t ⟨enters, pass⟩ => ?_
  refine (pressed_here (j := j) (n := 104) (by decide) spot.poised crammed'
    spot.user enters b.link pass (err := id) fun entered =>
      run (v.lower 112) J t rfl entered).bind fun u ⟨runs, done, same⟩ => ?_
  refine Served.block (b.leave _ _ u runs (Packed.code known crammed' same).free)
    fun w ⟨last, n, resumes, runs, rax, mem⟩ => .done ?_
  exact ⟨last, n, resumes, runs, by rw [rax, mem]; exact done⟩

/-- A block that calls PushInt returns nil. -/
theorem pressed_number {f : Fees} {d : Nat} {i : Int} (h : PressNeeds j lib f d)
    (small : i.natAbs < 2 ^ 63) (at_ : leaf v.op = off) (last : back ∈ [453, 485, 1212])
    (go : ∀ s, AtSpot (j.under 8) v off s → Crammed j v J s.mem →
      CheckedArrives j.p s (CallsNumber j v back i s))
    (e : Pressed (j.under 112) v J btcdAMD64DispatchOpcodeBase dispatchArgs s) :
    Served j.p lib (fun t => Back s t ∧ Overrun j v s.mem (t.regs 0) t.mem) s := by
  have known := fun I m x => (h.image I m x).dispatches
  refine pressed_inline (j := j.under 8) known at_ (fun s spot crammed => ?_) e
  have crammed' : Crammed j v J s.mem := { crammed with }
  refine .block (go s spot crammed') fun t ⟨enters, pass⟩ => ?_
  refine (pressed_here (j := j) (n := 104) (args := numberArgs i) (by decide)
    spot.poised crammed' spot.user enters (number_sites _ last).1 pass (err := fun _ => 0)
    (number_presses h small)).bind fun u ⟨runs, done, same⟩ => ?_
  exact Served.block (clears last runs (Packed.code known crammed' same).code) fun w at_ =>
    .done ⟨back + 4, 0, (number_sites _ last).2, at_.1, by rw [at_.2.1, at_.2.2]; exact done⟩

end BtcLean.Impl.ISA.X86.Loop
