import BtcLean.Impl.ISA.LoopIfDup
import BtcLean.Impl.ISA.X86.IfDupBlocks
import BtcLean.Impl.ISA.X86.LoopOpcode
import BtcLean.Impl.ISA.X86.StackEntry
import BtcLean.Impl.ISA.X86.StackFault

/-!
  # OP_IFDUP in btcd on x86-64

  Checked claim: btcd's function for OP_IFDUP does what the rule of the opcode
  says. It pushes a copy of the top item if a byte of the item is not zero, and
  a sign bit in the last byte does not count. It returns an error for an empty
  stack.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool)

variable {j : Job} {lib : Library} {p : Permissions} {H : GoHeap} {rs : List (Word × Nat)}
  {sp g vm link : Word} {depth cost i d : Nat} {I : Word → Prop} {start first : Memory}
  {x : Item} {bytes : List UInt8} {s : State}

/-- The scan of the bytes of the item from the index `i`. -/
theorem IfDup.scan
    (k : Stage p H layout rs sp g depth I start first [(120, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpIfDup)) (user : Canonical p)
    (run : X86.Runs (here + 181) sp g s) (r : Loaded vm x s.regs) (index : s.regs 0 = word i)
    (small : x.bytes.length < 2 ^ 63) (more : i + bytes.length = x.bytes.length)
    (read : Span p.readable x.ptr x.bytes.length)
    (view : ∀ k (h : k < bytes.length), s.mem (x.ptr + word (i + k)) = bytes[k].toBitVec) :
    Served p lib (fun u => X86.Runs (here + if castToBool bytes then 219 else 401) sp g u ∧
      u.mem = s.mem ∧ (castToBool bytes → Loaded vm x u.regs)) s := by
  induction bytes generalizing i s with
  | nil =>
    obtain rfl : i = x.bytes.length := by simpa using more
    exact .block (stops k code run r index) fun u h => .done ⟨h.1, h.2, nofun⟩
  | cons b' bytes ih =>
    refine .block (looks k code user run r index small more read (view 0 (by simp)))
      fun u ⟨same, r, way⟩ => ?_
    rcases way with ⟨rfl, run, r0⟩ | ⟨-, run⟩
    · rw [Script.castToBool_zero_cons, ← same]
      refine ih (by rw [same]; exact k) run r r0 (by simp at more; omega) fun k h => ?_
      rw [same, show i + 1 + k = i + (k + 1) by omega]
      exact view (k + 1) (by simpa using h)
    exact .done ⟨run, same, fun _ => r⟩

/-- btcd's OP_IFDUP. -/
theorem Loop.if_dup_runs (deep : 128 + d ≤ j.need) (fee : j.H.charge 24 ≤ j.fee)
    (code : ∀ (v : Visit) m, j.extra v.I m →
      Linked j.p v.I m (btcdAMD64OpIfDupBase, btcdAMD64OpIfDup))
    (needs : ∀ (v : Visit) m, j.extra v.I m → StackNeeds j.p lib j.H d v.I m) :
    Loop.Handles j lib btcdAMD64OpIfDupBase opcodeArgs 115 := by
  refine StackRuns.runs (rule := ifDupRule) ?_ (if_dup_rule _)
  intro v s op e
  have g := e.given
  have text := code v _ g.extra
  have needs := needs v _ g.extra
  have user := needs.slices.user
  obtain ⟨items, o⟩ := e.opened (n := 40) text (by decide)
  have room := o.room
  have few := o.few
  rw [op, show adds 115 = 1 by decide] at few
  have wide : j.pl.rows < 2 ^ 31 := g.holds.engine.short
  suffices Served j.p lib (fun t => Back s t ∧ Shuffled j.H (s.regs 4) j.pl.vm j.pl.main j.pl.rows
      40 (j.H.charge 24) s.mem (t.regs 0) t.mem (ifDuped items)) s by
    refine this.mono fun t ⟨back, out⟩ => ⟨back, ?_⟩
    rw [e.run.stack] at out
    refine g.moved o.stack ?_ (fun ys => if_duped_mem) le_rfl fee out
    rw [o.bytes]
    exact if_duped_rule _ _
  obtain ⟨sp, rfl, run, b, close⟩ := StackStage.place (L := IfDup.layout) (d := j.need - 120)
    o.enter (show 120 + (j.need - 120) ≤ j.need by omega) (by decide) o.owned o.holds
  cases items with
  | nil =>
    refine .block (IfDup.complains b text user (by omega) run e.args.2.2.2.2)
      fun u ⟨m, ptr, k, at_, r0, r3⟩ => ?_
    refine (b.stage.turn k).fault at_ needs (by omega) (by decide) r0 r3 (by decide) (by decide)
      (by omega) fun t run fault last => ?_
    refine .block (IfDup.refuses last text user o.enter.canonical run)
      fun v ⟨run, same, r0⟩ => .done ?_
    rw [← same] at last
    have ⟨back, spent⟩ := close last run
    refine ⟨back, by simpa using spent.spent, ?_⟩
    rw [r0]
    exact (by decide : TokenizerImages.btcdAMD64ErrorITabBase ≠ 0)
  | cons x rest =>
    refine .block (IfDup.reads b text user run e.args.2.2.2.2) fun u ⟨k, run, r, r0⟩ => ?_
    have next := (b.turn k).forget fun q mem => List.mem_cons_of_mem _ mem
    have ⟨read, view, _⟩ := item_kept (heap := u.mem) (J := v.I) (o.stack.2.2.2 x (.head _))
      fun x mine => ⟨mine, k.frame.same x mine⟩
    have short := (o.stack.2.2.2 x (.head _)).2.2.1
    refine (IfDup.scan next.stage text user run r r0 (by omega) (Nat.zero_add _)
      (read.mono fun _ h => h.1) fun k h => by simpa using view k h).bind
      fun u ⟨run, same, r⟩ => ?_
    rw [← same] at next
    by_cases value : castToBool x.bytes
    · rw [ite_eq_left value] at run
      refine Served.block (IfDup.pushes next text user needs.slices.quiet o.enter.canonical run
        (r value) (by omega)) fun v ⟨run, r0, last⟩ => .done ?_
      have ⟨back, spent⟩ := close last.stage run
      refine ⟨back, spent.spent.wider (fun _ mem => mem) (Nat.zero_le _), ?_⟩
      rw [ifDuped, ite_eq_left value]
      exact ⟨r0, last.holds⟩
    rw [ite_eq_right value] at run
    refine Served.block (IfDup.ends next.stage text user o.enter.canonical run)
      fun v ⟨run, same, r0⟩ => .done ?_
    rw [← same] at next
    have ⟨back, spent⟩ := close next.stage run
    refine ⟨back, spent.spent.wider (fun _ mem => mem) (Nat.zero_le _), ?_⟩
    rw [ifDuped, ite_eq_right value]
    exact ⟨r0, next.holds⟩

end BtcLean.Impl.ISA.X86
