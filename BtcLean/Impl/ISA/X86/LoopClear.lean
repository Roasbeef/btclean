import BtcLean.Impl.ISA.LoopAltstack
import BtcLean.Impl.ISA.X86.DropRun
import BtcLean.Impl.ISA.X86.LoopErrors
import BtcLean.Impl.ISA.X86.LoopNextCode
import BtcLean.Impl.ISA.X86.LoopStep
import BtcLean.Impl.ISA.X86.PayToHashDrop

/-!
  # Step clears the altstack at the end of a script on x86-64

  Step passes the depth of the altstack to DropN and ignores the result.

  Checked claims:
  * DropN with the count zero returns an error and changes nothing of its caller.
  * If no conditional is open, then the altstack is empty after the call, and
    the frames of Step and of its callers are as before.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

/-- What Step needs to clear the altstack. -/
structure ClearCode (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (m : Memory) : Prop where
  /-- Step. -/
  step : Linked p I m (btcdAMD64EngineStepBase, btcdAMD64EngineStep)
  /-- DropN. -/
  drop : Linked p I m (btcdAMD64DropNBase, btcdAMD64DropN)
  /-- The removal of one item, and the errors. -/
  needs : StackNeeds p lib H d I m

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {g vm back : Word}
  {I : Word → Prop} {start m heap : Memory} {rs : List (Word × Nat)} {cost d depth : Nat}
  {o : Nat → Word} {s : State} {j : Job} {w : Turn}

/-- The words above the frame of Step. -/
def outer (m : Memory) (sp : Word) (i : Nat) : Word := readLE m (sp + word (264 + 8 * i)) 8

/-- DropN with the count zero returns an error that Step ignores. -/
theorem drop_none (enter : GoEnter p H depth 24 Drop.here btcdAMD64DropN I start s)
    (code : Linked p I start (Drop.here, btcdAMD64DropN)) (needs : StackNeeds p lib H d I start)
    (deep : 64 + d ≤ depth) (r3 : s.regs 3 = 0) (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 16)] (H.charge 24) s.mem t.mem) s := by
  have user := needs.slices.user
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := PayToHash.Drop.layout) (d := 8 + d)
    (rs := []) enter (show 56 + (8 + d) ≤ depth by omega) (by decide)
  refine .block (PayToHash.Drop.refuse b.kept code user (by omega) run r3)
    fun t ⟨m, k, at_, t0, t3⟩ => ?_
  have error : Spend.ErrorAt m (sp + word 24) 28 (PayToHash.Drop.here + 3389967#64) 46 :=
    ⟨known% k 24 8 (28),
      by rw [BitVec.add_assoc]; exact known% k 32 8 (PayToHash.Drop.here + 3389967#64),
      by rw [BitVec.add_assoc]; exact known% k 40 8 (46)⟩
  refine k.box needs.boxes at_ needs.box le_rfl (by decide) needs.type t0 t3 (by decide)
    (by decide) error (by omega) (of_decide_eq_true rfl) (by decide) fun u run k _ => ?_
  refine .block (PayToHash.Drop.fail k (by field_mem) code user enter.canonical run)
    fun v ⟨run, same⟩ => ?_
  have b := b.turn k
  rw [← same] at b
  have ⟨back, effect⟩ := close (b.weaken (more := H.charge 24) (by omega)) run
  exact .done ⟨back, effect⟩

/-- The changes of Step do not touch the words above its frame. -/
theorem narrow (f : GoFrame p H a g I start m) (deep : 248 ≤ a.depth)
    (e : GoEffect p writerAssert H (a.sp - word 248)
      (rs ++ turnLayout.area (a.sp - word 248)) cost m heap)
    (old : Segwit.Holds m (a.sp - word 248) (stepSaved vm back o))
    (new : Segwit.Holds heap (a.sp - word 248) (stepSaved vm back o)) :
    GoSpent H a.sp rs cost m heap := by
  have up (k : Nat) : a.sp + word 8 + word (8 * k) = a.sp - word 248 + word (256 + 8 * k) := by
    simp only [word, BitVec.ofNat_add]
    bv_omega
  have wide : GoSpent H a.sp ((a.sp + word 8, 8 * 7) :: rs) cost m heap := by
    refine (f.lift (k := 248) deep e fun r mem => ?_).spent
    rcases List.mem_append.mp mem with mem | mem
    · exact .inr ⟨r, .tail _ mem, .refl _⟩
    simp only [Layout.area, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl (.refl _)
    · refine .inr ⟨_, .head _, ?_⟩
      have := up 0
      simp only [Nat.mul_zero, Nat.add_zero] at this
      rw [show a.sp + word 8 + word 0 = a.sp + word 8 from BitVec.add_zero _] at this
      rw [this]
      exact .refl _
  refine wide.unchanged fun i lt => ?_
  rw [up]
  interval_cases i
  · exact (new (256, 8, vm) (by simp)).trans (old (256, 8, vm) (by simp)).symm
  · exact (new (264, 8, o 0) (by simp)).trans (old (264, 8, o 0) (by simp)).symm
  · exact (new (272, 8, o 1) (by simp)).trans (old (272, 8, o 1) (by simp)).symm
  · exact (new (280, 8, o 2) (by simp)).trans (old (280, 8, o 2) (by simp)).symm
  · exact (new (288, 8, o 3) (by simp)).trans (old (288, 8, o 3) (by simp)).symm
  · exact (new (296, 8, o 4) (by simp)).trans (old (296, 8, o 4) (by simp)).symm
  · exact (new (304, 8, o 5) (by simp)).trans (old (304, 8, o 5) (by simp)).symm

/-- The frames of Step and of its callers at the end of a script. -/
theorem turning (h : Ready (j.under 256) w m) (top : 64 ≤ w.a.top)
    (keeps : Keeps back j.pl.vm w.a.sp m) :
    Kept j.p j.H turnLayout (w.a.sp - word 248) w.g (w.a.depth - 248) w.I m m
      (stepSaved j.pl.vm back (outer m (w.a.sp - word 248))) 0 m := by
  have deep : j.need + 256 ≤ w.a.depth := h.area.1
  have k := Kept.under (L := turnLayout) (d := w.a.depth - 248) h.frame
    (by change 248 + _ ≤ _; omega) (by change 8 + 56 ≤ _; omega) rfl
  refine { k with holds := fun q mem => ?_, inside := fun q mem => ?_ }
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact keeps.2.1
    · exact keeps.1
    · exact keeps.2.2
    all_goals rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Layout.top]

/-- Step clears the altstack at the end of a script. -/
theorem clears_alt (code : ClearCode j.p lib j.H d w.I s.mem) (h : Ready (j.under 256) w s.mem)
    (deep : 208 + d ≤ j.need ∧ 272 ≤ j.need) (top : 64 ≤ w.a.top) (closed : w.st.conditions = [])
    (room : j.H.charge 24 ≤ j.H.room s.mem)
    (run : Runs (btcdAMD64EngineStepBase + word 412) (w.a.sp - word 248) w.g s)
    (self : s.regs 0 = j.pl.vm) (keeps : Keeps back j.pl.vm w.a.sp s.mem) :
    Served j.p lib (fun t =>
      Runs (btcdAMD64EngineStepBase + word 453) (w.a.sp - word 248) w.g t ∧
      Kept j.p j.H turnLayout (w.a.sp - word 248) w.g (w.a.depth - 248) w.I s.mem t.mem
        (stepSaved j.pl.vm back (outer s.mem (w.a.sp - word 248))) 0 t.mem ∧
      GoSpent j.H w.a.sp (altWords j.pl) (j.H.charge 24) s.mem t.mem ∧
      readLE t.mem (j.pl.vm + 328) 8 = 0) s := by
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have user := code.needs.slices.user
  have e : Engine j.p w.I j.ctx j.pl s.mem := h.holds.engine
  have k0 := turning h top keeps
  obtain ⟨items, eq, own, held⟩ := h.altObject (k := 248) (d := w.a.depth - 248)
    (top := turnLayout.top) (by omega) (by change 312 ≤ _; omega) rfl
  have at_ : j.pl.vm + 320 + 8 = j.pl.vm + 328 := by rw [BitVec.add_assoc]; rfl
  have few : items.length ≤ 1000 := held.room
  have b0 : StackStage j.p j.H turnLayout (ranges (j.pl.vm + 320) j.pl.alt 1000)
      (w.a.sp - word 248) w.g (w.a.depth - 248) w.I s.mem s.mem (j.pl.vm + 320) j.pl.alt 1000
      (stepSaved j.pl.vm back (outer s.mem (w.a.sp - word 248))) 0 items s.mem :=
    ⟨⟨k0, .refl⟩, own, held, fun _ mem => mem⟩
  have open_ : readLE s.mem (j.pl.vm + 360) 8 = 0 := by
    have : readLE s.mem (j.pl.vm + 360) 8 = word w.st.conditions.length := h.holds.record.2.1
    rwa [closed] at this
  have finish {t : State}
      (run : Runs (btcdAMD64EngineStepBase + word 453) (w.a.sp - word 248) w.g t) {cost : Nat}
      (le : cost ≤ j.H.charge 24)
      (b : StackStage j.p j.H turnLayout (ranges (j.pl.vm + 320) j.pl.alt 1000)
        (w.a.sp - word 248) w.g (w.a.depth - 248) w.I s.mem s.mem (j.pl.vm + 320) j.pl.alt 1000
        (stepSaved j.pl.vm back (outer s.mem (w.a.sp - word 248))) cost [] t.mem) :
      Runs (btcdAMD64EngineStepBase + word 453) (w.a.sp - word 248) w.g t ∧
        Kept j.p j.H turnLayout (w.a.sp - word 248) w.g (w.a.depth - 248) w.I s.mem t.mem
          (stepSaved j.pl.vm back (outer s.mem (w.a.sp - word 248))) 0 t.mem ∧
        GoSpent j.H w.a.sp (altWords j.pl) (j.H.charge 24) s.mem t.mem ∧
        readLE t.mem (j.pl.vm + 328) 8 = 0 := by
    refine ⟨run, b.stage.kept, ?_, ?_⟩
    · have := narrow h.frame (by omega) b.stage.effect k0.holds b.stage.kept.holds
      rw [ranges, at_] at this
      exact this.weaken le
    · rw [← at_]
      exact b.holds.count
  refine .block (Stepping.closes (x := word items.length) k0 code.step user (by omega) run self
    e.read open_
    (by rw [← at_]; exact held.count)) fun u ⟨at1, r0, r3⟩ => ?_
  have enter := at1.enter k0.frame code.drop (d := w.a.depth - 256) (slots := 24) (by omega)
    (by decide) (by decide)
  have hidden := at1.hidden k0.frame (by omega)
  have room1 : j.H.charge 24 ≤ j.H.room u.mem := by
    have := hidden.grown.room
    omega
  cases items with
  | nil =>
    refine (drop_none enter code.drop code.needs (by omega) r3 room1).mono
      fun t ⟨back1, spent⟩ => ?_
    exact finish (at1.back back1) (by omega)
      (b0.calm at1 (by omega) spent (of_decide_eq_true rfl) (by decide))
  | cons x xs =>
    have ⟨own1, held1⟩ := b0.object at1 (d := w.a.depth - 256) (top := 24) (by omega) (by decide)
    refine b0.method (n := 16) at1 (by omega) (of_decide_eq_true rfl) (by decide)
      (Drop.drop_run (k := (x :: xs).length) enter code.drop code.needs (by omega) r0 (by
        rw [r3, word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide)])
        (by simp) (by omega) own1 held1 room1) (fun t ys eq run1 _ _ b => ?_) fun t eq => ?_
    · rw [drops_all] at eq
      obtain rfl : [] = ys := Option.some.inj eq
      exact .done (finish run1 (Nat.zero_le _) b)
    · rw [drops_all] at eq
      cases eq

end BtcLean.Impl.ISA.X86.Loop
