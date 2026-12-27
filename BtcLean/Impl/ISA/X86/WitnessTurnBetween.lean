import BtcLean.Impl.ISA.LoopSaved
import BtcLean.Impl.ISA.LoopSpread
import BtcLean.Impl.ISA.X86.LoopForward
import BtcLean.Impl.ISA.X86.LoopOver
import BtcLean.Impl.ISA.X86.LoopStage
import BtcLean.Impl.ISA.X86.WitnessTurnCode
import BtcLean.Impl.ISA.X86.WitnessTurnEngine

/-!
  # Step between a witness program and its script on x86-64

  After the script with the witness program Step calls two functions before it goes on
  with the script of the program.

  Checked claims:
  * `Between.went`: a call that changes only the engine and the main stack keeps all
    that Step needs later.
  * `returns_error`, `Between.breaks`: if a call returns an error, then the loop returns it.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTurn

open BtcLean.Impl.Btcd.RiscV (DisjointRead Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.PayToHash (engineWrites)

/-- Step works on the witness program after the script at the place `w`. The memory
`m` is the one at the end of that script, and `heap` is the present one. Step may also
write the ranges `ex`. -/
structure Between (j : Job) (w : Turn) (back : Word) (o : Nat → Word) (ex : List (Word × Nat))
    (cost : Nat) (m heap : Memory) : Prop where
  /-- The state at the end of the script. -/
  ready : Ready (j.under 256) w m
  /-- The other ranges. -/
  free : Extra j w ex m
  /-- The frame of Step. -/
  kept : Kept j.p j.H turnLayout (w.a.sp - word 248) w.g (w.a.depth - 248) w.I m heap
    (stepSaved j.pl.vm back o) 0 heap
  /-- The changes. -/
  spent : GoSpent j.H w.a.sp (ex ++ turnWords j.pl) cost m heap
  /-- The main stack still has its first array. -/
  rows : j.pl.rows = 1003

variable {j : Job} {lib : Library} {w : Turn} {m heap out : Memory} {link back : Word}
  {o : Nat → Word} {cost more d off : Nat} {s u : State} {ex : List (Word × Nat)}

/-- Step returned an error, and the loop returns it. The set `J` has inputs of the loop. -/
theorem returns_error {J : Word → Prop} (N : TurnCode j lib d) (first : j.extra J m)
    (now : j.extra J u.mem)
    (kept : Kept j.p j.H turnLayout (w.a.sp - word 248) w.g (w.a.depth - 248) J m u.mem
      (stepSaved j.pl.vm (btcdAMD64ExecuteLoopBase + word 31) o) 0 u.mem)
    (held : StackArea.Held j.p j.H w.a) (top : 64 ≤ w.a.top) (canonical : link.toNat < 2 ^ 47)
    (slot : readLE u.mem (w.a.sp + word 32) 8 = link) (place : off = 1095 ∨ off = 1157)
    (run : Runs (step + word off) (w.a.sp - word 248) w.g u) (bad : u.regs 0 ≠ 0) :
    Served j.p lib (fun t => Runs link (w.a.sp + word 40) w.g t ∧ t.regs 0 ≠ 0 ∧ t.mem = u.mem)
      u := by
  have code := N.code _ _ first
  have loop := N.loop _ _ now
  have user := (N.clear _ _ now).needs.slices.user
  have area : UserSpan j.p.readable (w.a.sp + 8) 40 :=
    user.read (held.high (off := 8) (n := 40) held.read (by omega))
  have up (k : Nat) : w.a.sp + 8 + word k = w.a.sp + word (8 + k) := by
    rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  have link1 : readLE u.mem (w.a.sp + 8 + word 24) 8 = link := by
    rw [up]
    exact slot
  refine Served.block (declines kept code.step user (by decide) place run bad)
    fun t ⟨run1, r3, mem1⟩ => ?_
  rw [show w.a.sp - word 248 + word 256 = w.a.sp + 8 by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at run1
  rw [← mem1] at loop link1
  refine Served.block (Rounds.stops loop.2.2 loop.1 run1 (by rwa [r3]) area
    (by rwa [link1])) fun t ⟨run2, r0, mem2⟩ => .done ⟨?_, ?_, mem2.trans mem1⟩
  · rwa [link1, up] at run2
  · rwa [r0, r3]

namespace Between

/-- The inputs and the frame of the caller. -/
theorem steady (h : Between j w back o ex cost m heap) :
    (∀ x, w.I x → heap x = m x) ∧ GoFrame j.p j.H w.a w.g w.I heap heap :=
  have all := h.ready.spread h.free h.spent
  ⟨all.1, all.2.1⟩

/-- The constants of the loop are still there. -/
theorem extra (h : Between j w back o ex cost m heap) : j.extra w.I heap :=
  j.steady _ _ _ heap h.ready.extra fun x mem => ⟨mem, h.steady.1 x mem⟩

/-- The changes are part of what the loop may change. -/
theorem wide (h : Between j w back o ex cost m heap) :
    GoSpent j.H w.a.sp (ex ++ stretchWords j w) cost m heap :=
  h.spent.wider (fun _ mem => (List.mem_append.mp mem).elim (List.mem_append_left _)
    fun mem => List.mem_append_right _ (turn_words mem)) le_rfl

/-- Words of the frames above Step. -/
theorem slot (h : Between j w back o ex cost m heap) (low : 16 ≤ off)
    (high : off + 8 ≤ w.a.top) :
    readLE heap (w.a.sp + word off) 8 = readLE m (w.a.sp + word off) 8 :=
  h.ready.spread_word h.free h.wide low high

/-- Step may write the other ranges. They are apart from the engine and from the main
stack. -/
theorem frees (h : Between j w back o ex cost m heap) (top : 64 ≤ w.a.top) {r : Word × Nat}
    (mem : r ∈ ex) :
    GoOwned j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I r.1 r.2 heap ∧
      DisjointRead j.pl.vm 440 r.1 r.2 ∧ DisjointRead j.pl.main (24 * 1003) r.1 r.2 := by
  obtain ⟨own, apart⟩ := h.free r mem
  have deep : j.need + 256 ≤ w.a.depth := h.ready.area.1
  have cell {q : Word × Nat} (one : q ∈ openWords j.pl.vm) :
      q ∈ cells j.pl w.conds w.room j.ctx.sigVersion :=
    List.mem_append_left _ (List.mem_append_left _ one)
  have away := h.ready.holds.whole (P := fun x => ¬Hits r x)
    (fun x input hit => Nat.not_lt.mpr (own.apart x input) hit)
    (fun q one => ⟨(h.ready.holds.owned q (cell one)).read.1, fun i lt hit =>
      apart q (.inr (cell one)) _ hit (hits_offset lt)⟩)
    fun q one => ⟨(h.ready.holds.still q one).read.1, fun i lt hit =>
      apart q (.inl one) _ hit (hits_offset lt)⟩
  refine ⟨(own.callee (k := 248) h.ready.frame (by omega) ?_).after h.spent.grown,
    fun i lt => ?_, h.rows ▸ (apart (j.pl.main, 24 * j.pl.rows)
      (.inr (List.mem_of_getElem? (i := 5) rfl))).symm.reads⟩
  · change 312 ≤ _
    omega
  by_contra! inside
  obtain ⟨k, less, eq⟩ := Hits.offset (r := (j.pl.vm, 440)) inside
  exact away.2 k less (eq ▸ hits_offset lt)

/-- The facts survive the steps of a callee. -/
theorem went (h : Between j w back o ex cost m heap)
    (b : Stage j.p j.H turnLayout (ex ++ engineWrites j.pl.vm j.pl.main) (w.a.sp - word 248) w.g
      (w.a.depth - 248) w.I m heap (stepSaved j.pl.vm back o) more out) :
    Between j w back o ex (cost + more) m out := by
  have deep : j.need + 256 ≤ w.a.depth := h.ready.area.1
  have second := narrow h.steady.2 (by omega) b.effect h.kept.holds b.kept.holds
  refine ⟨h.ready, h.free, b.kept, h.spent.trans (second.wider (fun r mem => ?_) le_rfl), h.rows⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  rcases mem with mem | (rfl | rfl | rfl | rfl | rfl) | rfl
  · exact .inl mem
  all_goals simp [turnWords, h.rows]

/-- The loop returns the error that Step returned. -/
theorem breaks (h : Between j w (btcdAMD64ExecuteLoopBase + word 31) o ex cost m u.mem)
    (N : TurnCode j lib d) (top : 64 ≤ w.a.top) (canonical : link.toNat < 2 ^ 47)
    (hold : Holding link j.pl.vm w.a.sp m) (place : off = 1095 ∨ off = 1157)
    (run : Runs (step + word off) (w.a.sp - word 248) w.g u)
    (bad : u.regs 0 ≠ 0) : Served j.p lib (Over j w link ex False m) u := by
  refine (returns_error N h.ready.extra h.extra h.kept h.steady.2.held top canonical
    ((h.slot (by decide) (by omega)).trans hold.1) place run bad).mono
    fun t ⟨run, r0, mem⟩ => ⟨run, iff_of_false r0 id, cost, ?_⟩
  rw [mem]
  exact h.wide.wider (fun _ mem => (List.mem_append.mp mem).elim (List.mem_append_left _)
    fun mem => List.mem_append_right _ (.tail _ mem)) le_rfl

end Between

end BtcLean.Impl.ISA.X86.WitnessTurn
