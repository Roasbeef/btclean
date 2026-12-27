import BtcLean.Impl.ISA.LoopMoved
import BtcLean.Impl.ISA.RV64.LoopLateLeaves
import BtcLean.Impl.ISA.RV64.WitnessStartLongStarted

/-!
  # Step after verifyWitnessProgram for a long witness on RV64

  The list of scripts has the witness script at its end. The main stack holds more than 1,000
  items, maybe in another table than before.

  Checked claims:
  * `Passing.stowed`: the return of verifyWitnessProgram gives this state.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.WitnessStart (LongStarted)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86 (New)

/-- The engine is ready for the witness script. The main stack has the items `rest` in a table of
`rows` rows at `main`. The set `J` has the new inputs: the rows of the new list and the bytes of
the script. The memory was `m` at the end of the script before. -/
structure Stowed (j : Job) (w : Turn) (back link : Word) (capacity cost : Nat) (J : Word → Prop)
    (arr text : Word) (cap : Nat) (script : List UInt8) (rest : List Item) (main : Word)
    (rows : Nat) (m heap : Memory) : Prop where
  /-- The state at the end of the script before. -/
  ready : Primed (j.under 256) w m
  /-- The changes. -/
  spent : GoSpent j.H w.a.sp
    (spareRows j.pl capacity ++ (j.pl.vm + 288, 24) :: turnWords j.pl) cost m heap
  /-- The frame of Step. -/
  keeps : Keeps back j.pl.vm w.a.sp heap
  /-- The frame of the loop. -/
  hold : Holding link j.pl.vm w.a.sp heap
  /-- The index of the witness script. -/
  index : readLE heap (j.pl.vm + 152) 8 = word j.pl.count
  /-- The altstack is empty, and no opcode is counted. -/
  zeros : readLE heap (j.pl.vm + 328) 8 = 0 ∧ readLE heap (j.pl.vm + 376) 8 = 0
  /-- The new list. -/
  list : readLE heap (j.pl.vm + 128) 8 = arr ∧
    readLE heap (j.pl.vm + 136) 8 = word (j.pl.count + 1)
  /-- Its last entry. -/
  entry : ScriptAt j.p (fun x => w.I x ∨ J x) heap arr j.pl.count text cap script
  /-- The table of the main stack. -/
  header : readLE heap (j.pl.vm + 288) 8 = main ∧ readLE heap (j.pl.vm + 304) 8 = word rows
  /-- The main stack. Its bytes are inputs outside of the header. -/
  stack : Stacked j.p (headless j.pl.vm w.I) heap (j.pl.vm + 296) main rows rest
  /-- The new inputs lie outside of the stack of the loop. -/
  off : ∀ x, J x → w.a.Off x ∧ j.H.Safe w.a.sp heap x
  /-- They are in no word that the loop owns. -/
  clear : ∀ x, J x → ∀ r, r ∈ stillWords j.pl.vm ∨
    r ∈ cells j.pl w.conds w.room j.ctx.sigVersion → ¬Hits r x
  /-- The table is aligned. -/
  lined : main.toNat % 8 = 0
  /-- Its size. -/
  wide : 1003 ≤ rows ∧ rows < 2 ^ 30
  /-- It has room for the items, but not much more. -/
  room : rest.length ≤ rows ∧ rows ≤ 1003 + 2 * rest.length
  /-- It is the old one, or it is new. -/
  place : main = j.pl.main ∧ rows = j.pl.rows ∨ New j.p j.H main (24 * rows) m heap
  /-- No new input lies in it. -/
  apart : ∀ x, J x → ¬Hits (main, 24 * rows) x

variable {j : Job} {w : Turn} {m heap : Memory} {link back prog wit : Word}
  {program : List UInt8} {items front rest : List Item} {room cap cost price size total : Nat}
  {K : Word → Prop} {script : List UInt8} {arr text main : Word} {capacity rows : Nat} {t : State}

/-- After an answer without an error the engine is ready for the script. -/
theorem Passing.stowed (h : Passing j w back link j.pl.count (turnWords j.pl) cost m heap)
    (S : Spare j w cap m) (deep : 640 ≤ w.a.depth)
    (W : Witnessed j.p (headless j.pl.vm w.I) heap wit items) (parts : items = front ++ rest)
    (L : LongStarted { verifyAsk j w heap prog program wit items room cap with total := total } K
      price script arr capacity text size rest main rows t) :
    t.pc = btcdRV64EngineStepBase + word 768 ∧ t.regs 2 = w.a.sp - word 256 ∧
      t.regs 27 = w.g ∧ t.regs 10 = 0 ∧ ∃ J,
        Stowed j w back link cap (cost + price) J arr text size script rest main rows m t.mem := by
  have at_ : w.a.sp - word 640 + word 384 = w.a.sp - word 256 :=
    congrArg StackArea.sp (verify_area (w := w) deep)
  obtain ⟨⟨pc, sp, g⟩, nil, ⟨spent, same, fresh, live, header, place, lined, apart, wide⟩, list,
    entry, away, held, bound⟩ := L
  have E := S.extra
  have old : Primed (j.under 256) w m := h.ready.toPrimed
  obtain ⟨wide_, keeps, hold⟩ := h.late_frames E (late_leaves deep spent)
  obtain ⟨index, alt, count⟩ := old.header_words E h.spent wide_
  have free {x : Word} (no : ¬j.H.live heap x) : ¬j.H.live m x := fun was =>
    no (h.spent.grown.live x was)
  -- A new input was free, or it lies in the free row of the list.
  have new : ∀ x, K x ∧ ¬Hits (j.pl.vm + 128, 24) x →
      ¬j.H.live heap x ∨ ∃ q ∈ spareRows j.pl cap, Hits q x := fun x ⟨one, not⟩ =>
    (fresh x one).imp_right fun ⟨q, mem, hit⟩ =>
      (List.mem_append.mp mem).elim (fun mem => ⟨q, mem, hit⟩) fun mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact absurd hit not
  refine ⟨pc, sp.trans at_, g, nil, fun x => K x ∧ ¬Hits (j.pl.vm + 128, 24) x, {
    ready := old
    spent := header_spread h.spent wide_
    keeps := keeps
    hold := hold
    index := index.trans h.index
    zeros := ⟨alt.trans h.zeros.1, count.trans h.zeros.2⟩
    list := ⟨(congrArg (readLE t.mem · 8) (BitVec.add_zero (j.pl.vm + 128))).symm.trans list.1,
      (congrArg (readLE t.mem · 8) (BitVec.add_assoc j.pl.vm 128 8)).symm.trans list.2.1⟩
    entry := ?_
    header := header
    stack := ⟨held.1, held.2.1, held.2.2.1, fun x mem =>
      (loose_kept (W.bytes x (parts ▸ List.mem_append_right _ mem)) fun y one =>
        ⟨one, same y one⟩).short (held.2.2.2 x mem).2.2.1⟩
    off := fun x one => ?_
    clear := fun x one q mem inside => ?_
    lined := lined
    wide := wide
    room := bound
    place := place.imp_right fun N =>
      ⟨N.read, N.write, fun i lt => free (N.free i lt), N.live⟩
    apart := fun x one => apart x one.1 }⟩
  · obtain ⟨lined, ⟨rec, words⟩, fits, code, bytes⟩ := entry
    refine ⟨lined, ⟨⟨rec.1, fun i lt => ⟨(rec.2 i lt).1, (rec.2 i lt).2.imp_right fun new =>
      ⟨new, ?_⟩⟩⟩, words⟩, fits, ⟨code.1, fun i lt => ⟨(code.2 i lt).1,
      (code.2 i lt).2.imp_right fun new => ⟨new, ?_⟩⟩⟩, bytes⟩
    · have away := away.1 (24 * j.pl.count + i)
        (show _ < 24 * (j.pl.count + 1) by omega) _ (.head _)
      rw [word, BitVec.ofNat_add, ← BitVec.add_assoc] at away
      exact Nat.not_lt.mpr away
    · exact Nat.not_lt.mpr (away.2 i lt _ (.head _))
  · rcases new x one with no | ⟨q, mem, hit⟩
    · have used := h.frames.frame.used
      exact ⟨used.free_off h.frames.frame.held no, GoHeap.fresh_safe used.whole no
        (live x one.1)⟩
    · obtain ⟨i, lt, rfl⟩ := hit.offset
      have own := (E q mem).1.after (h.spent.grown.trans wide_.grown)
      exact ⟨own.off.2 i lt, own.safe.2 i lt⟩
  · rcases new x one with no | ⟨p, one, hit⟩
    · exact old.fresh_clear (j := j.under 256) (free no) mem inside
    · exact (E p one).2 q mem x hit inside

end BtcLean.Impl.ISA.RV64.Loop
