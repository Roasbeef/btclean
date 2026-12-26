import BtcLean.Impl.ISA.RV64.LoopClear
import BtcLean.Impl.ISA.RV64.LoopCounts
import BtcLean.Impl.ISA.RV64.LoopRefused
import BtcLean.Impl.ISA.RV64.LoopWitnessCode

/-!
  # The check before a witness program in btcd's loop on RV64

  At the end of the script that leaves the witness program, Step empties the altstack and
  counts the script. Then CheckErrorCondition looks at the top item of the main stack.

  Checked claims:
  * If the top item is false or missing, then the loop returns an error.
  * If it is true, then Step goes on behind that call, and the main stack has one item less.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Execute (resetCounters ignoreDrop)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- Step counts the script and calls CheckErrorCondition. -/
theorem Stepping.program_counts {p : Permissions} {m : Memory} {r : Nat → Word} {f vm : Word}
    {n : Nat} (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable f 296) (aligned : f.toNat % 8 = 0) (read : Span p.readable vm 440)
    (write : Span p.writable vm 440) (lined : vm.toNat % 8 = 0) (top : r 2 = f)
    (saved : readLE m (f + 264) 8 = vm) (index : readLE m (vm + 152) 8 = word n)
    (kind : Programmed n (readLE m (vm + 82) 1) (readLE m (vm + 392) 8)) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 292, r, m⟩ fun t =>
      t.pc = btcdRV64CheckErrorConditionBase ∧ t.regs 1 = btcdRV64EngineStepBase + word 722 ∧
        t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.regs 11 = 0 ∧
        t.mem = counting m vm (n + 1) := by
  refine arrives (ignoreDrop image run safe frame aligned write lined top saved)
    fun ⟨pc, r1, m1⟩ ⟨pc1, sp1, g1, self1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 self1 mem1
  subst pc1 mem1
  have image1 : Mapped btcdRV64EngineStepBase btcdRV64EngineStep (resetCounters m vm) :=
    (image.afterStore 8 0 (safe.storeField 376 8 (by decide))).afterStore 8 0
      (safe.storeField 160 8 (by decide))
  have index1 : readLE (resetCounters m vm) (vm + 152) 8 = word n := by
    simp (disch := decide) only [resetCounters, DisjointRead.read_field]
    exact index
  have kind1 : Programmed n (readLE (resetCounters m vm) (vm + 82) 1)
      (readLE (resetCounters m vm) (vm + 392) 8) := by
    simp (disch := decide) only [resetCounters, DisjointRead.read_field]
    exact kind
  refine arrives (program_case image1 run self1 read lined index1 kind1)
    fun ⟨_, r2, m2⟩ ⟨pc2, sp2, g2, idx2, self2, mem2⟩ => ?_
  dsimp only at pc2 sp2 g2 idx2 self2 mem2
  subst pc2 mem2
  refine arrives (program_checks image1 run self2 idx2 write lined)
    fun t ⟨pc3, link3, sp3, g3, self3, last3, mem3⟩ => ⟨t, .refl, pc3, link3,
      sp3.trans (sp2.trans sp1), g3.trans (g2.trans g1), self3, last3, mem3⟩

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {r : Nat → Word} {link : Word}
  {S : Scripts}

/-- From the end of the script to the return of CheckErrorCondition. -/
theorem tests (N : EndNeeds j lib S) (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (h : Ready (j.under 256) w m) (top : 40 ≤ w.a.top) (closed : w.st.conditions = [])
    (last : j.pl.count = j.pl.index + 1) (tap : j.pl.tap = 0)
    (kind : Stepping.Programmed j.pl.index (readLE m (j.pl.vm + 82) 1)
      (readLE m (j.pl.vm + 392) 8))
    (rich : j.H.charge 24 + (j.H.charge 24 + j.H.charge 24) ≤ w.spare)
    (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) (self : r 5 = j.pl.vm)
    (keeps : Keeps (btcdRV64ExecuteLoopBase + word 40) j.pl.vm w.a.sp m)
    (hold : Holding link j.pl.vm w.a.sp m) :
    Served j.p lib (fun t =>
      (¬TopTrue false w.st.stack ∧ Over j w link (turnWords j.pl) False m t) ∨
      (TopTrue false w.st.stack ∧ t.pc = btcdRV64EngineStepBase + word 722 ∧
        t.regs 2 = w.a.sp - word 256 ∧ t.regs 27 = w.g ∧ t.regs 10 = 0 ∧
        Passing j w (btcdRV64ExecuteLoopBase + word 40) link j.pl.count (turnWords j.pl)
          (j.H.charge 24 + (j.H.charge 24 + j.H.charge 24)) m t.mem ∧
        (∀ x, Hits (j.pl.vm + 128, 24) x → t.mem x = m x) ∧
        ∃ its : List Item, its.map Item.bytes = w.st.stack.tail ∧ its.length ≤ 1000 ∧
          Stacked j.p w.I t.mem (j.pl.vm + 296) j.pl.main j.pl.rows its))
      ⟨btcdRV64EngineStepBase + word 272, r, m⟩ := by
  have enough : j.H.charge 24 + (j.H.charge 24 + j.H.charge 24) ≤ j.H.room m := by
    have : _ + w.spare ≤ j.H.room m := h.enough
    omega
  have code := N.code _ _ h.extra
  have deep : j.need + 256 ≤ w.a.depth := h.area.1
  have need := N.deep
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  refine (clears (N.clear _ _ h.extra) h N.deep top closed (by omega) stack thread self keeps
    hold).bind fun ⟨pc1, r1, m1⟩ ⟨pc1, sp1, g1, keeps1, hold1, spent1, none1⟩ => ?_
  dsimp only at pc1 sp1 g1 keeps1 hold1 spent1 none1
  subst pc1
  have h0 := (h.frames top code).after spent1 fun x mem q one => (h.advance_own q
    (alt_advance q one)).apart x mem
  obtain ⟨read, write, align⟩ := h0.spans
  obtain ⟨same, list, program⟩ : (∀ x, w.I x → m1 x = m x) ∧
      (∀ x, Hits (j.pl.vm + 128, 40) x → m1 x = m x) ∧
      ∀ x, Hits (j.pl.vm + 384, 48) x → m1 x = m x := h.alt_kept spent1
  have mark : readLE m1 (j.pl.vm + 82) 1 = readLE m (j.pl.vm + 82) 1 :=
    Taproot.read_kept same ((e.fixed (j.pl.vm, 128) (.head _)).field 82 1
      (show 82 + 1 ≤ 128 by decide))
  have index : readLE m1 (j.pl.vm + 152) 8 = word j.pl.index := by
    have := read_part list (e.read.field 128 40 (by decide)).1 (off := 24) (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans e.index.1
  have prog : readLE m1 (j.pl.vm + 392) 8 = readLE m (j.pl.vm + 392) 8 := by
    have := read_part program (e.read.field 384 48 (by decide)).1 (off := 8) (k := 8) (by decide)
    rwa [BitVec.add_assoc] at this
  refine Served.block (Stepping.program_counts h0.step.2.2 h0.step.1
    (codeAway h0.engine.2.1 h0.step.1.2) read align h0.engine.1 h0.engine.2.1 h0.engine.2.2 sp1
    keeps1.2.2 index (by rw [mark, prog]; exact kind))
    fun ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, self2, last2, mem2⟩ => ?_
  dsimp only at pc2 link2 sp2 g2 self2 last2 mem2
  subst pc2
  rw [← last] at mem2
  obtain ⟨M, _, listed, its, eq, st⟩ := h.counts top code spent1 none1 keeps1 hold1 mem2
  have few : its.length ≤ 1000 := by
    have : w.st.stack.length + w.st.altStack.length ≤ 1000 := h.small
    rw [eq, List.length_map] at this
    omega
  have scripts : readLE m2 (j.pl.vm + 136) 8 = word j.pl.count := by
    have := read_part listed (e.read.field 128 24 (by decide)).1 (off := 8) (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans e.scripts.2
  refine (M.asks C (by omega) tap scripts ⟨le_rfl, by have := N.few; omega⟩ st few
    (by
      have := M.spent.grown.room
      omega) link2 (by decide) sp2 (g2.trans g1) self2 last2).bind
    fun ⟨pc3, r3, m3⟩ ⟨pc3, sp3, g3, spent3, judged⟩ => ?_
  dsimp only at pc3 sp3 g3 spent3 judged
  subst pc3
  have M3 := M.called .none spent3 fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact .tail _ (.head _)
  replace M3 : Passing j w (btcdRV64ExecuteLoopBase + word 40) link j.pl.count (turnWords j.pl)
      _ m m3 := { M3 with spent := late_spread M3.spent }
  rw [eq]
  have down : (w.a.sp - word 256).toNat % 8 = 0 := M3.frames.spans.2.2
  rcases judged with ⟨yes, zero, held⟩ | ⟨no, some⟩
  · refine .done (.inr ⟨yes, rfl, sp3, g3, zero, M3, fun x hit =>
      (M.head_kept .none spent3 (fun _ => id) x hit).trans (listed _ hit), its.tail, List.map_tail,
      ?_, held⟩)
    rw [List.length_tail]
    omega
  · exact (M3.breaks N (r := r3) (Stepping.program_refused M3.frames.step.2.2 M3.frames.step.1 some
      sp3 M3.keeps.1 (slot_first 8 M3.frames.spans.1 down (by decide) (by decide)))
      g3 some).mono fun t broke => .inl ⟨no, broke⟩

end BtcLean.Impl.ISA.RV64.Loop
