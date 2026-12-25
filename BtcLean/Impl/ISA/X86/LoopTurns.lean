import BtcLean.Impl.ISA.LoopSpared
import BtcLean.Impl.ISA.LoopSteady
import BtcLean.Impl.ISA.X86.LoopRounds
import BtcLean.Impl.ISA.X86.LoopTail

/-!
  # The default case at the end of a script on x86-64

  In the default case Step clears the altstack and goes to the next script of
  the list.

  Checked claims:
  * Step returns nil. Either the engine has the next script, on the stack that
    the last one left, or no script is left and the engine is done.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

/-- Step returned nil after a script. The word `link` is the return address of the
loop, and `back` is that of Step. -/
structure Switched (j : Job) (w : Turn) (back link : Word) (S : Scripts) (i : Nat) (m : Memory)
    (t : State) : Prop where
  /-- Step returned to the loop. -/
  run : Runs back (w.a.sp + 8) w.g t
  /-- Whether the engine is done, and no error. -/
  reply : t.regs 0 = (if i < j.pl.count then 0 else 1) ∧ t.regs 3 = 0
  /-- The return address is still in the memory. -/
  stays : readLE t.mem w.a.sp 8 = back
  /-- The frame of the loop. -/
  hold : Holding link j.pl.vm w.a.sp t.mem
  /-- The changes. -/
  spent : GoSpent j.H w.a.sp (advanceWords j.pl) (j.H.charge 24) m t.mem
  /-- The index of the script. -/
  index : readLE t.mem (j.pl.vm + 152) 8 = word i
  /-- The altstack is empty, no opcode is counted, and no OP_CODESEPARATOR was
  executed. -/
  zeros : readLE t.mem (j.pl.vm + 328) 8 = 0 ∧ readLE t.mem (j.pl.vm + 376) 8 = 0 ∧
    readLE t.mem (j.pl.vm + 168) 8 = 0
  /-- The tokenizer is before the first opcode. -/
  token : i < j.pl.count → TokenAt j.pl.vm (S i).2.1 (S i).1.length (S i).2.2 0 t.mem ∧
    readLE t.mem (j.pl.vm + 208) 4 = 0xffffffff

variable {j : Job} {lib : Library} {w : Turn} {d : Nat} {link back : Word} {S : Scripts}
  {s : State}

/-- The loop owns the ranges that Step writes. -/
theorem switch_own {m : Memory} (h : Ready j w m) :
    ∀ r ∈ switchWords j.pl.vm, GoOwned j.p j.H w.a w.I r.1 r.2 m := by
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact h.advance_own _ (.head _)
  · exact h.advance_own _ (.tail _ (.tail _ (.head _)))
  · have := owned_part (h.advance_own _ (.tail _ (.head _))) (off := 0) (k := 88)
      (show 0 + 88 ≤ 112 by decide)
    rwa [show (j.pl.vm + 176, 112).1 + word 0 = j.pl.vm + word 176 from BitVec.add_zero _] at this
  · exact h.advance_own _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

/-- Its changes are changes between two scripts. -/
theorem switch_advance {pl : Place} {H : GoHeap} {sp : Word} {cost : Nat} {m heap : Memory}
    (s : GoSpent H sp (switchWords pl.vm) cost m heap) :
    GoSpent H sp (advanceWords pl) cost m heap :=
  s.mono fun r mem => by
    have zero (x : Word) : x = x + word 0 := (BitVec.add_zero x).symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact ⟨(pl.vm + 152, 16), .head _, 0, zero _, show 0 + 16 ≤ 16 by decide⟩
    · exact ⟨(pl.vm + 168, 8), by simp [advanceWords], 0, zero _, show 0 + 8 ≤ 8 by decide⟩
    · exact ⟨(pl.vm + 176, 112), by simp [advanceWords], 0, zero _, show 0 + 88 ≤ 112 by decide⟩
    · exact ⟨(pl.vm + 376, 8), by simp [advanceWords], 0, zero _, show 0 + 8 ≤ 8 by decide⟩

/-- The engine after the altstack is empty. -/
theorem board_start {m heap : Memory} {cost : Nat} (h : Ready (j.under 256) w m)
    (top : 64 ≤ w.a.top) (version : readLE m (j.pl.vm + 80) 2 = 0)
    (spent : GoSpent j.H w.a.sp (altWords j.pl) cost m heap)
    (none : readLE heap (j.pl.vm + 328) 8 = 0) :
    Board j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I heap j.pl.vm
      [(152, 8, word j.pl.index), (136, 8, word j.pl.count), (128, 8, j.pl.table),
        (82, 1, readLE m (j.pl.vm + 82) 1), (392, 8, readLE m (j.pl.vm + 392) 8), (80, 2, 0),
        (328, 8, 0)] := by
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  obtain ⟨same, list, program⟩ : (∀ x, w.I x → heap x = m x) ∧
      (∀ x, Hits (j.pl.vm + 128, 40) x → heap x = m x) ∧
      ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x := h.alt_kept spent
  have part {off n : Nat} (add k : Nat) (kept : ∀ x, Hits (j.pl.vm + word off, n) x → heap x = m x)
      (fits : off + n ≤ 440) (inner : add + k ≤ n) :
      readLE heap (j.pl.vm + word (off + add)) k = readLE m (j.pl.vm + word (off + add)) k := by
    have := read_part kept (e.read.field off n fits).1 inner
    rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add] at this
  have fixed (off k : Nat) (fits : off + k ≤ 128) :
      readLE heap (j.pl.vm + word off) k = readLE m (j.pl.vm + word off) k :=
    Taproot.read_kept same ((e.fixed (j.pl.vm, 128) (.head _)).field off k fits)
  have source : Source j.p j.H w.a m j.pl.vm 440 :=
    ⟨e.read, h.holds.engine_safe h.frame, h.holds.engine_off h.frame⟩
  refine ⟨(source.callee (k := 248) h.frame.held (by omega) (by change 312 ≤ _; omega)).grown
    spent.grown, e.write, fun r mem => ?_, fun q mem => ?_, fun q mem => ?_⟩
  · exact ((switch_own h r mem).callee (k := 248) h.frame (by omega)
      (by change 312 ≤ _; omega)).after spent.grown
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (part (off := 128) 24 8 list (by decide) (by decide)).trans e.index.1
    · exact (part (off := 128) 8 8 list (by decide) (by decide)).trans e.scripts.2
    · exact (part (off := 128) 0 8 list (by decide) (by decide)).trans e.scripts.1
    · exact fixed 82 1 (by decide)
    · exact part (off := 384) 8 8 program (by decide) (by decide)
    · exact (fixed 80 2 (by decide)).trans version
    · exact none
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The default case, from the end of a script to the return of Step. -/
theorem advances (code : ClearCode j.p lib j.H d w.I s.mem) (tables : Opcodes j.p w.I s.mem)
    (h : Ready (j.under 256) w s.mem) (deep : 208 + d ≤ j.need ∧ 272 ≤ j.need)
    (top : 64 ≤ w.a.top) (closed : w.st.conditions = [])
    (room : j.H.charge 24 ≤ j.H.room s.mem) (few : j.pl.count < 2 ^ 61)
    (kind : Default j.pl.index (readLE s.mem (j.pl.vm + 82) 1) (readLE s.mem (j.pl.vm + 392) 8))
    (version : readLE s.mem (j.pl.vm + 80) 2 = 0)
    (entry : ∀ i, j.pl.index < i → i < j.pl.count →
      ScriptAt j.p w.I s.mem j.pl.table i (S i).2.1 (S i).2.2 (S i).1)
    (canonical : back.toNat < 2 ^ 47)
    (run : Runs (btcdAMD64EngineStepBase + word 412) (w.a.sp - word 248) w.g s)
    (self : s.regs 0 = j.pl.vm) (keeps : Keeps back j.pl.vm w.a.sp s.mem)
    (hold : Holding link j.pl.vm w.a.sp s.mem) :
    Served j.p lib
      (Switched j w back link S (nextIndex S (j.pl.index + 1) j.pl.count) s.mem) s := by
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have user := code.needs.slices.user
  have below : j.pl.index < j.pl.count := h.holds.engine.index.2
  have more : nextIndex S (j.pl.index + 1) j.pl.count < 2 ^ 62 := by
    unfold nextIndex
    split <;> omega
  refine (clears_alt code h deep top closed room run self keeps).bind
    fun t ⟨run1, k1, spent1, none1⟩ => ?_
  have e1 := board_start h top version spent1 none1
  have b1 : Turning j.p j.H (w.a.sp - word 248) w.g (w.a.depth - 248) w.I s.mem t.mem j.pl.vm back
      (outer s.mem (w.a.sp - word 248)) t.mem := ⟨k1, .refl⟩
  refine Served.block (Stepping.counts_script b1 e1 code.step user run1 (by omega) e1.source.1 kind)
    fun t2 ⟨run2, self2, b2, e2⟩ => ?_
  have wide : GoSpent j.H w.a.sp (advanceWords j.pl) (j.H.charge 24) s.mem t.mem :=
    spent1.wider (fun q mem => by
      simp only [altWords, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> simp [advanceWords]) le_rfl
  have frame := (h.stretch (turn_spent (advance_turn wide))).2
  have second := narrow frame (by omega) b2.effect k1.holds b2.kept.holds
  have frame2 := (h.stretch (turn_spent (advance_turn (wide.trans (switch_advance second))))).2
  refine Served.block (tail (S := S) (n := j.pl.index + 1) code.step tables user frame2 (by omega)
    b2.kept (e2.forget (by simp)) run2 self2 (by omega) canonical fun i le lt =>
    entry i (by omega) lt) fun t3 T => .done ?_
  exact ⟨T.run, T.reply, T.stays, T.holding hold,
    wide.trans (switch_advance (second.trans T.spent)), T.index, T.zeros, T.token⟩

end BtcLean.Impl.ISA.X86.Loop
