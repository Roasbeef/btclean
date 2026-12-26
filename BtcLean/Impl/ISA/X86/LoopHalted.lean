import BtcLean.Impl.ISA.LoopSpread
import BtcLean.Impl.ISA.X86.LoopForward

/-!
  # The engine after its last script on x86-64

  After the last script Step reports that the engine is done. For a P2SH input
  with an empty redeem script it does so right after it has replaced the main
  stack, so the present stack need not be the one of the last script.

  Checked claims:
  * The end of the last script of a list is such a state.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The engine is done. The memory `m` is the one at the end of a script, at the
place `w`. After it only the words of a change of the script changed, and the
main stack has the given items now. Step may also have changed the ranges `ex`. -/
structure Halted (j : Job) (w : Turn) (link : Word) (ex : List (Word × Nat)) (items : List Item)
    (m : Memory) (t : State) : Prop where
  /-- The loop is behind its call of Step. -/
  run : Runs (btcdAMD64ExecuteLoopBase + word 31) (w.a.sp + 8) w.g t
  /-- The engine is done, and there is no error. -/
  reply : t.regs 0 = 1 ∧ t.regs 3 = 0
  /-- The frame of the loop. -/
  hold : Holding link j.pl.vm w.a.sp t.mem
  /-- The state at the end of the script. -/
  ready : Ready (j.under 256) w m
  /-- The other ranges. -/
  free : Extra j w ex m
  /-- The changes after it. -/
  spent : ∃ cost, GoSpent j.H w.a.sp (ex ++ turnWords j.pl) cost m t.mem
  /-- The index is behind the last script. -/
  index : ∃ i k, readLE t.mem (j.pl.vm + 152) 8 = word i ∧
    readLE t.mem (j.pl.vm + 136) 8 = word k ∧ k ≤ i ∧ i < 2 ^ 62
  /-- The main stack. -/
  held : Stacked j.p w.I t.mem (j.pl.vm + 296) j.pl.main j.pl.rows items
  /-- It is within the limit. -/
  few : items.length ≤ 1000

variable {j : Job} {w : Turn} {m : Memory} {t : State} {link : Word}

/-- The frames above the loop keep their words, if the loop also changes the ranges
`ex`. -/
theorem _root_.BtcLean.Impl.ISA.Loop.Ready.spread_word {heap : Memory} {ex : List (Word × Nat)}
    {n off cost : Nat} (h : Ready (j.under n) w m) (free : Extra j w ex m)
    (spent : GoSpent j.H w.a.sp (ex ++ stretchWords j w) cost m heap) (low : 16 ≤ off)
    (high : off + 8 ≤ w.a.top) :
    readLE heap (w.a.sp + word off) 8 = readLE m (w.a.sp + word off) 8 := by
  have f := h.frame
  refine spent.read (f.slot high) fun r mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · exact ((free r mem).1.frame f high).flip
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact f.clear (by omega) high (by omega)
    · exact ((h.holds.still r mem).frame f high).flip
  · exact ((h.holds.owned r mem).frame f high).flip

/-- The end of the last script of a list. -/
theorem Ended.halted (h : Ended j w link m t) :
    ∃ items, w.st.stack = items.map Item.bytes ∧ Halted j w link [] items m t := by
  have e : Engine j.p w.I j.ctx j.pl m := h.ready.holds.engine
  obtain ⟨⟨items, eq, st⟩, scripts⟩ := h.ready.advance_kept h.spent
  obtain ⟨i, at_, le, lim⟩ := h.index
  refine ⟨items, eq, h.run, h.reply, h.hold, h.ready, .none, ⟨_, advance_turn h.spent⟩,
    ⟨i, j.pl.count, at_, ?_, le, lim⟩, st, ?_⟩
  · have := read_part scripts (e.read.field 128 24 (by decide)).1 (off := 8) (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans e.scripts.2
  · have : w.st.stack.length + w.st.altStack.length ≤ 1000 := h.ready.small
    rw [eq, List.length_map] at this
    omega

end BtcLean.Impl.ISA.X86.Loop
