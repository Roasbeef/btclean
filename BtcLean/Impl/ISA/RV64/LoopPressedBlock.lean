import BtcLean.Impl.ISA.RV64.LoopInline
import BtcLean.Impl.ISA.RV64.LoopNumber
import BtcLean.Impl.ISA.RV64.LoopPresses

/-!
  # The dispatcher of btcd with more than 1,000 items on RV64

  Checked claims:
  * If the block of an opcode leaves an error or too many items, then the
    dispatcher returns with this result.
  * The same holds for a block that calls a function and for one that pushes a
    number.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

/-- The state at the block of an opcode that found too many items. The variables of `v` are those
of the dispatcher. -/
structure PressedSpot (j : Job) (v : Visit) (J : Word → Prop) (off : Nat) (s : State) : Prop where
  /-- Execution is at the block, in the frame of the dispatcher. -/
  run : Method.Runs (btcdRV64DispatchOpcodeBase + word off) (v.a.sp - word 104) v.g s
  /-- The arguments of the dispatcher and the constants of the switch. -/
  regs : Landed v.op j.pl.vm v.data s.regs
  /-- The contract of the loop without the room. -/
  poised : Poised (j.under 104) v s.mem
  /-- The premises for the many items. -/
  crammed : Crammed j v J s.mem

/-- The state where the dispatcher restores its link after a push that found too many items. -/
def PressedLeave (j : Job) (v : Visit) (s t : State) : Prop :=
  ∃ back, Resumes back ∧
    Method.Runs (btcdRV64DispatchOpcodeBase + word back) (v.a.sp - word 104) v.g t ∧
    readLE t.mem (v.a.sp - word 104) 8 = readLE s.mem (v.a.sp - word 104) 8 ∧
    Overrun j v s.mem (t.regs 10) t.mem

variable {j : Job} {lib : Library} {v : Visit} {J : Word → Prop} {off back : Nat} {fn : Word}
  {args : Args} {s t : State} {op : UInt8}

/-- The code of the dispatcher after an opcode that kept the inputs. -/
theorem Packed.code (known : ∀ I m, j.extra I m → Dispatches j.p I m) {heap : Memory}
    (c : Crammed j v J s.mem) (same : ∀ x, J x → heap x = s.mem x) : Dispatches j.p J heap :=
  known _ _ (j.steady _ _ _ heap c.extra fun x mem => ⟨mem, same x mem⟩)

/-- The dispatcher returns the result of the block. -/
theorem pressed_inline (known : ∀ I m, j.extra I m → Dispatches j.p I m) (at_ : leaf v.op = off)
    (run : ∀ s : State, PressedSpot j v J off s → Served j.p lib (PressedLeave j v s) s)
    (e : Pressed (j.under 104) v J btcdRV64DispatchOpcodeBase dispatchArgs s) :
    Served j.p lib (fun t => Back s t ∧ Overrun j v s.mem (t.regs 10) t.mem) s := by
  obtain ⟨_, r, m⟩ := s
  obtain ⟨⟨rfl, stack, thread⟩, even, ⟨vm, rec, ptr, len, cap⟩, given, crammed⟩ := e
  dsimp only at stack thread even vm rec ptr len cap given crammed ⊢
  have crammed : Crammed j v J m := { crammed with }
  have deep : j.need + 104 ≤ v.a.depth := given.area.1
  have top := given.area.2
  have fr := given.frame
  refine .block (dispatch_start fr (by omega) (by omega) (known _ _ given.extra) stack thread rec)
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, regs1, mem1⟩ => ?_
  dsimp only at pc1 sp1 regs1 mem1
  subst pc1
  have writes : Changes [(v.a.sp - word 104, 104), slots v.a.sp] m m1 := by
    rw [mem1]
    exact saved_writes _ _ _
  have same := area_writes fr.held (by omega) (by omega) writes
  have keep : readLE m1 (v.a.sp - word 104) 8 = r 1 := by
    rw [mem1]
    have := Segwit.puts_new (m := m) (sp := v.a.sp - word 104) (off := 0) (v := r 1)
      (l := [(0, 8, r 1), (0, 8, r 1), (128, 8, r 12)]) rfl
    rwa [show v.a.sp - word 104 + word 0 = v.a.sp - word 104 from BitVec.add_zero _] at this
  have g1 : r1 27 = v.g :=
    (regs1 27 (by decide)).trans ((settled_far (.inr (by decide))).trans thread)
  have touched := given.touch same
  have crammed1 := crammed.touch fr given.holds same
  rw [at_]
  refine (run ⟨_, r1, m1⟩ ⟨⟨rfl, sp1, g1⟩, ⟨r, ⟨vm, rec, ptr, len, cap⟩, regs1⟩, touched,
    crammed1⟩).bind fun ⟨_, r2, m2⟩ ⟨back, resumes, ⟨pc2, sp2, g2⟩, link2, done⟩ => ?_
  dsimp only at pc2 sp2 g2 link2 done
  subst pc2
  have wide : Poised j v m1 := { touched with area := ⟨by omega, top⟩ }
  have code2 := (Packed.code (s := ⟨0, r1, m1⟩) known crammed1 (done.inputs wide crammed1)).code
  have low := fr.callee (k := 104) (d := 0) (top := 48) (by omega) (by omega) rfl
  have slot : DataAccess j.p.readable (r2 2) 8 := by
    rw [sp2]
    have := low.load (off := 0) (by simp [StackArea.callee]) rfl
    rwa [show (v.a.callee 104 0 48).sp + word 0 = v.a.sp - word 104 from BitVec.add_zero _] at this
  refine Served.block (leave_run resumes.2 code2.2.2 code2.1 slot)
    fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3, res, mem3⟩ => .done ?_
  dsimp only at pc3 sp3 g3 res mem3
  subst mem3
  have poised : Poised j v m := { given with area := ⟨by omega, top⟩ }
  refine ⟨⟨?_, ?_, ?_⟩, by dsimp only; rw [res]; exact done.before poised (by omega) writes⟩
  · dsimp only
    rw [pc3, sp2]
    exact (congrArg (· &&& ~~~1) (link2.trans keep)).trans even
  · dsimp only
    rw [sp3, sp2, stack]
    exact BitVec.sub_add_cancel _ _
  · dsimp only
    rw [g3, g2, thread]

/-- A block that calls one function returns the result of this function. -/
theorem pressed_call (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (block : CallBlock j op off back fn args) (resumes : Resumes back)
    (run : Presses j lib fn args op) :
    Presses (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs op := by
  intro v J s same e
  refine pressed_inline (j := j) known (same ▸ block.leaf) (fun ⟨pc, r, m⟩ spot => ?_) e
  subst same
  obtain ⟨⟨pc1, sp, g⟩, regs, poised, crammed⟩ := spot
  dsimp only at pc1 sp g regs poised crammed
  subst pc1
  have code := (known _ _ crammed.extra).code
  refine .block (block.go v.data r m code.2.2 code.1 poised.holds.engine.read regs)
    fun t ⟨pc2, link, sp2, g2, pass, mem⟩ => ?_
  refine (pressed_here (j := j) (n := 104) (by decide) poised crammed
    ⟨⟨pc2, sp2.trans sp, g2.trans g⟩, link, mem⟩ block.link pass (err := id) fun entered =>
      run (v.lower 104) J t rfl entered).mono fun u ⟨runs, done, kept, _⟩ => ?_
  exact ⟨back, resumes, runs, kept, done⟩

/-- A block that calls PushInt returns nil. -/
theorem pressed_number {depth cost d : Nat} {i : Int} (h : PressNeeds j lib depth cost d)
    (small : i.natAbs < 2 ^ 63) (at_ : leaf v.op = off)
    (even : btcdRV64DispatchOpcodeBase + word back &&& ~~~1 =
      btcdRV64DispatchOpcodeBase + word back) (nil : ReturnsNil back)
    (go : ∀ (r : Nat → Word) (m : Memory),
      PressedSpot j v J off ⟨btcdRV64DispatchOpcodeBase + word off, r, m⟩ →
      CheckedArrives j.p ⟨btcdRV64DispatchOpcodeBase + word off, r, m⟩
        (CallsNumber j.pl.vm back i r m))
    (e : Pressed (j.under 104) v J btcdRV64DispatchOpcodeBase dispatchArgs s) :
    Served j.p lib (fun t => Back s t ∧ Overrun j v s.mem (t.regs 10) t.mem) s := by
  have known := fun I m x => LoopImage.dispatches (G := h.ground I m) (h.image I m x)
  refine pressed_inline (j := j) known at_ (fun ⟨pc, r, m⟩ spot => ?_) e
  obtain rfl : pc = _ := spot.run.pc
  obtain ⟨⟨_, sp, g⟩, regs, poised, crammed⟩ := id spot
  refine .block (go r m spot) fun t ⟨pc2, link, sp2, g2, self, arg, mem⟩ => ?_
  refine (pressed_here (j := j) (n := 104) (args := numberArgs i) (by decide) poised crammed
    ⟨⟨pc2, sp2.trans sp, g2.trans g⟩, link, mem⟩ even ⟨self, arg⟩ (err := fun _ => 0)
    (number_presses h small)).bind fun ⟨_, r3, m3⟩ ⟨⟨pc3, sp3, g3⟩, done, kept, same⟩ => ?_
  dsimp only at pc3 sp3 g3 done kept same
  subst pc3
  have code := (Packed.code known crammed same).code
  refine Served.block (nil_run nil code.2.2 code.1) fun u ⟨pc4, sp4, g4, zero, mem4⟩ => .done ?_
  refine ⟨back + 4, nil.2.2.2, ⟨pc4, sp4.trans sp3, g4.trans g3⟩, ?_, ?_⟩
  · rw [mem4]
    exact kept
  · rw [zero, mem4]
    exact done

end BtcLean.Impl.ISA.RV64.Loop
