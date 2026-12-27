import BtcLean.Impl.ISA.LoopSaved
import BtcLean.Impl.ISA.X86.LoopClosed
import BtcLean.Impl.ISA.X86.LoopForward
import BtcLean.Impl.ISA.X86.PayToHashRedeem

/-!
  # Step after the output script of a P2SH input on x86-64

  After the output script of a P2SH input Step calls four functions before it
  goes on with the redeem script.

  Checked claims:
  * A call that changes only the engine and the main stack keeps all that Step
    needs later.
  * The saved stack has the redeem script on its top, as Step expects it.
  * If a call returns an error, then the loop returns it.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (View engineWrites)

/-- Step works on a P2SH input after the output script. The memory `m` is the one
at the end of that script, and `heap` is the present one. The engine has the
fields `v`. It holds a copy of the stack that the input script left, with the
rows at `q`. -/
structure Middle (j : Job) (w : Turn) (back : Word) (o : Nat → Word) (q : Word)
    (items : List Item) (v : View) (cost : Nat) (m heap : Memory) : Prop where
  /-- The state at the end of the output script. -/
  ready : Ready (j.under 256) w m
  /-- The frame of Step. -/
  kept : Kept j.p j.H turnLayout (w.a.sp - word 248) w.g (w.a.depth - 248) w.I m heap
    (stepSaved j.pl.vm back o) 0 heap
  /-- The engine. -/
  engine : PayToHash.Engine j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I heap
    j.pl.vm j.pl.main (v.fields j.pl.main)
  /-- The changes. -/
  spent : GoSpent j.H w.a.sp (turnWords j.pl) cost m heap
  /-- The saved stack. -/
  saved : Saved j.p w.I heap j.pl.vm q items
  /-- The main stack still has its first array. -/
  rows : j.pl.rows = 1003

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {m heap out : Memory} {link back q : Word}
  {o : Nat → Word} {items rest : List Item} {x : Item} {v v' : View} {cost more d off : Nat}
  {s u : State} {p : Permissions} {H : GoHeap} {sp g vm : Word} {depth : Nat}
  {I : Word → Prop} {start first : Memory}

/-- Memories with the same words hold the same bytes. -/
theorem words_bytes {a : Word} {n : Nat}
    (same : ∀ i < n, readLE heap (a + word (8 * i)) 8 = readLE m (a + word (8 * i)) 8) :
    ∀ x, Hits (a, 8 * n) x → heap x = m x := by
  intro x hit
  have lt : (x - a).toNat < 8 * n := hit
  have eq : a + word (8 * ((x - a).toNat / 8)) + word ((x - a).toNat % 8) = x := by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add, Nat.div_add_mod, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := word_bytes (same ((x - a).toNat / 8) (by omega)) ((x - a).toNat % 8) (by omega)
  rwa [eq] at this

namespace Middle

/-- The inputs and the frame of the caller. -/
theorem steady (h : Middle j w back o q items v cost m heap) :
    (∀ x, w.I x → heap x = m x) ∧ GoFrame j.p j.H w.a w.g w.I heap heap :=
  h.ready.stretch (turn_spent (w := w) h.spent)

/-- The constants of the loop are still there. -/
theorem extra (h : Middle j w back o q items v cost m heap) : j.extra w.I heap :=
  j.steady _ _ _ heap h.ready.extra fun x mem => ⟨mem, h.steady.1 x mem⟩

/-- The facts survive steps that keep the header of the saved stack. -/
theorem went (h : Middle j w back o q items v cost m heap)
    (b : Stage j.p j.H turnLayout (engineWrites j.pl.vm j.pl.main) (w.a.sp - word 248) w.g
      (w.a.depth - 248) w.I m heap (stepSaved j.pl.vm back o) more out)
    (e : PayToHash.Engine j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I out
      j.pl.vm j.pl.main (v'.fields j.pl.main)) (same : v'.saved = v.saved) :
    Middle j w back o q items v' (cost + more) m out := by
  have deep : j.need + 256 ≤ w.a.depth := h.ready.area.1
  have second := narrow h.steady.2 (by omega) b.effect h.kept.holds b.kept.holds
  have spent : GoSpent j.H w.a.sp (turnWords j.pl) (cost + more) m out :=
    h.spent.trans (second.wider (fun r mem => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [turnWords, h.rows]) le_rfl)
  have fits : Engine j.p w.I j.ctx j.pl m := h.ready.holds.engine
  refine ⟨h.ready, b.kept, e, spent, h.saved.kept (fun x mem => ⟨mem, ?_⟩)
    (words_bytes (n := 3) fun i lt => ?_) fits.read.1, h.rows⟩
  · exact ((h.ready.stretch (turn_spent (w := w) spent)).1 x mem).trans (h.steady.1 x mem).symm
  have at_ (k : Nat) : j.pl.vm + 264 + word k = j.pl.vm + word (264 + k) := by
    rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  rw [at_]
  interval_cases i
  · exact (e.holds (264, 8, v'.saved.1) (by simp)).trans
      ((congrArg (·.1) same).trans (h.engine.holds (264, 8, v.saved.1) (by simp)).symm)
  · exact (e.holds (272, 8, v'.saved.2.1) (by simp)).trans
      ((congrArg (·.2.1) same).trans (h.engine.holds (272, 8, v.saved.2.1) (by simp)).symm)
  · exact (e.holds (280, 8, v'.saved.2.2) (by simp)).trans
      ((congrArg (·.2.2) same).trans (h.engine.holds (280, 8, v.saved.2.2) (by simp)).symm)

/-- Inputs lie apart from what Step may change. -/
theorem apart (h : Middle j w back o q items v cost m heap) {b : Word} {n : Nat}
    (span : Span (Seen j.p w.I) b n) :
    Source j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ heap b n ∧
      Clear (PayToHash.movedWords j.pl.vm) b n ∧
      BtcLean.Impl.Btcd.RiscV.DisjointRead j.pl.main (24 * 1003) b n :=
  ⟨⟨span.mono fun _ s => s.1, span.mono fun x s => h.kept.frame.safe x s.2,
      span.mono fun x s => h.kept.frame.off x s.2⟩,
    fun r mem i lt => (h.engine.own r mem).apart _ (span.2 i lt).2,
    fun i lt => h.engine.table.apart _ (span.2 i lt).2⟩

/-- The redeem script is on the top of the saved stack. -/
theorem redeem (h : Middle j w back o q (x :: rest) v cost m heap) :
    PayToHash.Tail.Redeem j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ heap
      j.pl.vm j.pl.main q x.ptr (word x.cap) rest.length x.bytes := by
  obtain ⟨_, _, rows, items⟩ := h.saved.stack
  obtain ⟨span, bytes, small, fits, lim⟩ := items x (.head _)
  obtain ⟨copy, engine, table⟩ := h.apart h.saved.rows
  obtain ⟨script, apart, _⟩ := h.apart span
  exact {
    copy := copy
    engine := engine
    table := table
    header := rows.1
    script := script
    apart := apart
    stored := bytes
    small := by omega
    room := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ⟨fits, lim⟩ }

end Middle

/-- Step returns the error of a function that it called after the output script. -/
theorem Stepping.declines
    (h : Kept p H turnLayout sp g depth I start first (stepSaved vm back o) cost s.mem)
    (code : Linked p I start (btcdAMD64EngineStepBase, btcdAMD64EngineStep)) (user : Canonical p)
    (canonical : back.toNat < 2 ^ 47) (place : off = 655 ∨ off = 745)
    (run : Runs (btcdAMD64EngineStepBase + word off) sp g s) (bad : s.regs 0 ≠ 0) :
    CheckedArrives p s fun t => Runs back (sp + word 256) g t ∧ t.regs 3 = s.regs 0 ∧
      t.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have ret : readLE s.mem (sp + 248#64) 8 = back := known% h 248 8 back
  rcases place with rfl | rfl
  · refine from_pc run.pc ?_
    go_step text run []
    rw [ite_eq_left (by simpa using bad)]
    go_step text run [ret]
    exact ⟨h.get user 240 8 (by decide), h.get user 248 8 (by decide), canonical, rfl, rfl,
      run.thread, run.low, run.high⟩
  · refine from_pc run.pc ?_
    go_step text run []
    rw [ite_eq_left (by simpa using bad)]
    go_step text run [ret]
    exact ⟨h.get user 240 8 (by decide), h.get user 248 8 (by decide), canonical, rfl, rfl,
      run.thread, run.low, run.high⟩

/-- The loop returns the error that Step returned after the output script. -/
theorem Middle.breaks
    (h : Middle j w (btcdAMD64ExecuteLoopBase + word 31) o q items v cost m u.mem)
    (N : TurnCode j lib d) (top : 64 ≤ w.a.top) (canonical : link.toNat < 2 ^ 47)
    (hold : Holding link j.pl.vm w.a.sp m) (start : s.mem = m) (place : off = 655 ∨ off = 745)
    (run : Runs (btcdAMD64EngineStepBase + word off) (w.a.sp - word 248) w.g u)
    (bad : u.regs 0 ≠ 0) : Served j.p lib (Broke j w link s) u := by
  have wide : GoSpent j.H w.a.sp (stretchWords j w) cost m u.mem := turn_spent h.spent
  obtain ⟨same, frame⟩ := h.steady
  have code := N.code _ _ h.ready.extra
  have loop := N.loop _ _ h.extra
  have user := (N.clear _ _ h.extra).needs.slices.user
  have area : UserSpan j.p.readable (w.a.sp + 8) 40 :=
    user.read (frame.held.high (off := 8) (n := 40) frame.held.read (by omega))
  have up (k : Nat) : w.a.sp + 8 + word k = w.a.sp + word (8 + k) := by
    rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  have link1 : readLE u.mem (w.a.sp + 8 + word 24) 8 = link := by
    rw [up]
    exact (hold.stretch h.ready.toPrimed (by omega) wide).1
  refine Served.block (Stepping.declines h.kept code.step user (by decide) place run bad)
    fun t ⟨run1, r3, mem1⟩ => ?_
  rw [show w.a.sp - word 248 + word 256 = w.a.sp + 8 by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at run1
  rw [← mem1] at loop link1
  refine Served.block (Rounds.stops loop.2.2 loop.1 run1 (by rwa [r3]) area
    (by rwa [link1])) fun t ⟨run2, r0, mem2⟩ => .done ⟨?_, by rw [r0, r3]; exact bad, cost, ?_⟩
  · rwa [link1, up] at run2
  · rw [mem2, mem1, start]
    exact wide

end BtcLean.Impl.ISA.X86.Loop
