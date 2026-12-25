import BtcLean.Impl.ISA.LoopRestored
import BtcLean.Impl.ISA.X86.LoopHalted
import BtcLean.Impl.ISA.X86.LoopRestore
import BtcLean.Impl.ISA.X86.LoopSwitched

/-!
  # The start of the redeem script on x86-64

  The end of the output script put the redeem script on a new list. Step goes on
  with this script if it is not empty.

  Checked claims:
  * The loop calls Step for the first opcode of the redeem script. The main stack
    has the other items of the saved stack.
  * If the redeem script is empty, then the engine is done with these items.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (View)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {m heap out : Memory} {link q new : Word}
  {rest : List Item} {x : Item} {v : View} {cost d e fee : Nat} {S : Scripts} {s : State}
  {p : Permissions} {H : GoHeap} {a : StackArea} {I J : Word → Prop} {rs : List (Word × Nat)}
  {o vm : Word} {n : Nat}

/-- From the place where all cases of the end of a script meet to the redeem
script, or to the end of the loop. -/
theorem selects (N : TurnNeeds j lib d S)
    (M : Middle j w (btcdAMD64ExecuteLoopBase + word 31) (outer m (w.a.sp - word 248)) q
      (x :: rest) v cost m s.mem)
    (known : v.list = new ∧ v.count = 3 ∧ v.index = 2 ∧ v.ordinal = 0 ∧ v.counted = 0 ∧
      v.items = rest.length)
    (fresh : ∀ i, i < 96 → j.H.live s.mem (new + word i) ∧ ¬j.H.live m (new + word i))
    (lined : new.toNat % 8 = 0) (read : Span j.p.readable new 96)
    (header : SliceAt s.mem (new + 48) x.ptr (word x.bytes.length) (word x.cap))
    (rows : Rows heap q (x :: rest))
    (copies : ∀ i, i < rest.length → PayToHash.Copied s.mem heap j.pl.main q i)
    (valid : Spend.Parses x.bytes) (closed : w.st.conditions = [])
    (plain : readLE m (j.pl.vm + 392) 8 = 0) (top : 64 ≤ w.a.top)
    (hold : Holding link j.pl.vm w.a.sp m) {spare : Nat}
    (rich : cost + (x.bytes.length * j.fee + spare) ≤ j.H.room m)
    (run : Runs (btcdAMD64EngineStepBase + word 1220) (w.a.sp - word 248) w.g s)
    (self : s.regs 2 = j.pl.vm) :
    Served j.p lib (fun t => GoSpent j.H w.a.sp (turnWords j.pl) cost m t.mem ∧
      ((x.bytes = [] ∧ Halted j w link rest m t) ∨
        (x.bytes ≠ [] ∧ Round (j.relist new 3 2 x.ptr x.cap x.bytes)
          (w.start (Hits (new, 96)) (rest.map Item.bytes) 0 spare) link t))) s := by
  have h := M.ready
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have e0 : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have user := (N.clear _ _ h.extra).needs.slices.user
  have wide := turn_spent (w := w) M.spent
  have small : rest.length < 1000 := M.saved.stack.2.1
  have owns : ∀ r ∈ switchWords j.pl.vm, GoOwned j.p j.H w.a w.I r.1 r.2 m :=
    fun r one => switch_own (j := j.under 256) h r one
  have both : ∀ y, Hits (new, 96) y → j.H.live s.mem y ∧ ¬j.H.live m y := by
    intro y hit
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact fresh i lt
  have same := M.steady.1
  have frame := h.stretch_joined wide both
  have extra := j.steady _ (fun y => w.I y ∨ Hits (new, 96) y) _ s.mem h.extra
    fun y mem => ⟨.inl mem, same y mem⟩
  -- The new entry is an input from here on.
  have entry : ScriptAt j.p (fun y => w.I y ∨ Hits (new, 96) y) s.mem new 2 x.ptr x.cap x.bytes :=
      by
    obtain ⟨span, bytes, short, fits, lim⟩ := M.saved.stack.2.2.2 x (.head _)
    refine ⟨lined, ⟨⟨(read.field 48 24 (by decide)).1, fun i lt => ⟨?_, .inr ?_⟩⟩, header⟩,
      ⟨fits, lim, by omega⟩, span.mono fun _ s => ⟨s.1, .inl s.2⟩, bytes⟩
    · exact (read.field 48 24 (by decide)).2 i lt
    · have := hits_offset (a := new) (n := 96) (i := 48 + i) (by omega)
      rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have board := (M.engine.board e0.write (n := 2) (k := 3) (table := new) known.2.2.1 known.2.1
    known.1 known.2.2.2.1 known.2.2.2.2.1).joined frame (by omega) top owns
    M.spent.grown fun y hit => (both y hit).2
  have kept : Kept j.p j.H turnLayout (w.a.sp - word 248) w.g (w.a.depth - 248)
      (fun y => w.I y ∨ Hits (new, 96) y) s.mem s.mem
      (stepSaved j.pl.vm (btcdAMD64ExecuteLoopBase + word 31) (outer m (w.a.sp - word 248))) 0
      s.mem :=
    ⟨frame.callee (k := 248) (by omega) (by change 312 ≤ _; omega) (by decide), .refl,
      M.kept.holds, M.kept.inside⟩
  refine Served.block (tail (S := fun _ => (x.bytes, x.ptr, x.cap)) (N.code _ _ extra).step
    (N.code _ _ extra).tables user frame (by have := N.deep; omega) kept board run self (by decide)
    (by decide) fun i le lt => by
      obtain rfl : i = 2 := by omega
      exact entry) fun t T => ?_
  have total := M.spent.trans (advance_turn (switch_advance T.spent))
  obtain ⟨later, items, list⟩ := h.switched M.spent both T.spent
  have stack : Stacked j.p w.I t.mem (j.pl.vm + 296) j.pl.main 1003 rest := by
    refine items rest ⟨(M.engine.holds (296, 8, word v.items) (by simp)).trans
        (by rw [known.2.2.2.2.2]),
      by omega, Rows.copied rows.2 fun k lt y mem => ?_,
      fun y mem => M.saved.stack.2.2.2 y (.tail _ mem)⟩
    obtain ⟨one, two, three⟩ := copies k lt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact one.trans (congrArg (readLE heap · 8) (BitVec.add_zero _).symm)
    · exact two
    · exact three
  have scripts : readLE t.mem (j.pl.vm + 128) 8 = new ∧ readLE t.mem (j.pl.vm + 136) 8 = word 3 :=
    ⟨list.1.trans ((M.engine.holds (128, 8, v.list) (by simp)).trans known.1),
      list.2.trans ((M.engine.holds (136, 8, v.count) (by simp)).trans known.2.1)⟩
  by_cases none : x.bytes = []
  · rw [show nextIndex (fun _ => (x.bytes, x.ptr, x.cap)) 2 3 = 3 from
      ite_eq_left ⟨by decide, none⟩] at T
    exact .done ⟨total, .inl ⟨none, T.run, T.reply, T.holding hold, h, ⟨_, total⟩,
      ⟨3, 3, T.index, scripts.2, le_rfl, by decide⟩, stack, by omega⟩⟩
  rw [show nextIndex (fun _ => (x.bytes, x.ptr, x.cap)) 2 3 = 2 from
    ite_eq_right fun yes => none yes.2] at T
  have ready : Ready ((j.relist new 3 2 x.ptr x.cap x.bytes).under 256)
      (w.start (Hits (new, 96)) (rest.map Item.bytes) 0 spare) t.mem := by
    refine Ready.restored (j := j.under 256) h total
      (fun y hit => ⟨T.spent.grown.live y (both y hit).1, (both y hit).2⟩) closed N.base.1
      ⟨stack.1, stack.2.1, stack.2.2.1, fun y mem => item_kept (stack.2.2.2 y mem)
        fun y mem => ⟨.inl mem, rfl⟩⟩ (by omega) scripts
      (entry.kept fun y mem => ⟨mem, later y mem⟩) ⟨T.index, by decide⟩ T.zeros
      (T.token (by decide)) valid ⟨N.base.2, .inl plain⟩ ?_
    have := total.grown.room
    change x.bytes.length * j.fee + spare ≤ j.H.room t.mem
    omega
  refine Served.block (enters (j := j.relist new 3 2 x.ptr x.cap x.bytes)
    (N.loop _ _ ready.extra) user ready (by change 48 ≤ w.a.top; omega) (T.holding hold) T.stays
    T.run T.reply.1 T.reply.2) fun u ⟨round, mem⟩ => .done ⟨by rw [mem]; exact total,
      .inr ⟨none, round⟩⟩

end BtcLean.Impl.ISA.X86.Loop
