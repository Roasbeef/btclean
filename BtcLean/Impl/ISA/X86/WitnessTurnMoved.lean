import BtcLean.Impl.ISA.LoopMoved
import BtcLean.Impl.ISA.X86.LoopSwitched
import BtcLean.Impl.ISA.X86.WitnessTurnHeaped

/-!
  # The loop for a witness script with a stack of any size on x86-64

  verifyWitnessProgram has put the items of the witness on the main stack, maybe in a new table.
  The last part of Step changes only a few words of the engine after that.

  Checked claims:
  * The entry of the script is apart from the words of the loop.
  * The last part of Step keeps the main stack, its header and the list of scripts.
  * If the tokenizer is before the first opcode after this last part, then the loop is ready for
    the script on this table.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTurn

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop

set_option maxRecDepth 65536

variable {j : Job} {w : Turn} {v : View} {o : Nat → Word} {new text table : Word}
  {limit room cap cost spare : Nat} {script : List UInt8} {rest : List Item} {m heap : Memory}
  {s : State}

/-- The entry of the script in the list of scripts. Its bytes are new inputs of the loop. -/
abbrev entryRow (new : Word) (v : View) (x : Word) : Prop := Hits (new + word (24 * v.count), 24) x

/-- The loop for the script of the program. The main stack is in the table `table` with `cap`
rows. -/
abbrev movedJob (j : Job) (new text : Word) (room : Nat) (script : List UInt8) (table : Word)
    (cap : Nat) : Job := (j.witness new text room script).moved table cap

/-- The words of the last part of Step are words of the engine that the loop owns. -/
theorem switch_inside {r : Word × Nat} {conds : Word} {room : Nat}
    (one : r ∈ switchWords j.pl.vm) :
    ∃ q, (q ∈ stillWords j.pl.vm ∨ q ∈ restCells j.pl conds room) ∧ ∀ x, Hits r x → Hits q x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl | rfl
  · refine ⟨(j.pl.vm + 128, 40), .inl (.head _), ?_⟩
    have part := Part.at_ (s := (j.pl.vm + 128, 40)) 24 16 (show 24 + 16 ≤ 40 by decide)
    rwa [BitVec.add_assoc] at part
  · exact ⟨(j.pl.vm + 168, 8), .inr (by simp [restCells, openWords]), fun _ => id⟩
  · exact ⟨(j.pl.vm + 176, 112), .inl (.tail _ (.head _)),
      Part.head (a := j.pl.vm + 176) (show 88 ≤ 112 by decide)⟩
  · exact ⟨(j.pl.vm + 376, 8), .inr (by simp [restCells, openWords]), fun _ => id⟩

/-- What the changes up to here keep, and where the entry of the script is. -/
theorem Heaped.joined (Y : Heaped j w v o new limit text room script rest table cap cost m s)
    (h : Ready (j.under 256) w m) (E : Extra j w v.setup.rows m)
    (guard : Span (headless j.pl.vm w.I) (w.g + 16) 8) :
    (∀ x, headless j.pl.vm w.I x → s.mem x = m x) ∧
      GoFrame j.p j.H w.a w.g (fun x => w.I x ∨ entryRow new v x) s.mem s.mem ∧
      ∀ x, entryRow new v x → ∀ r, r ∈ stillWords j.pl.vm ∨
        r ∈ cells j.pl w.conds w.room j.ctx.sigVersion → ¬Hits r x := by
  have f := h.frame
  obtain ⟨same, frame, -⟩ := h.spread_header E guard Y.spent
  refine ⟨same, frame.protect (fun x new => ?_) fun x new => ?_, fun x new q one hit => ?_⟩
  · rcases (Y.stowed.fresh x new).2 with free | ⟨r, mem, inside⟩
    · exact f.used.free_off f.held free
    · obtain ⟨i, lt, rfl⟩ := inside.offset
      exact (E r mem).1.off.2 i lt
  · rcases (Y.stowed.fresh x new).2 with free | ⟨r, mem, inside⟩
    · exact GoHeap.fresh_safe f.used.whole free (Y.stowed.fresh x new).1
    · obtain ⟨i, lt, rfl⟩ := inside.offset
      exact ((E r mem).1.after Y.spent.grown).safe.2 i lt
  · rcases (Y.stowed.fresh x new).2 with free | ⟨r, mem, inside⟩
    · exact fresh_clear (J := fun y => y = x) h (fun _ eq => eq ▸ free) x rfl q one hit
    · exact (E r mem).2 q one x inside hit

/-- The table of the main stack belongs to the loop, and it is apart from its other words. -/
theorem Heaped.place (Y : Heaped j w v o new limit text room script rest table cap cost m s)
    (h : Ready (j.under 256) w m) (rows : j.pl.rows = 1003) :
    table.toNat % 8 = 0 ∧ GoOwned j.p j.H w.a (fun x => w.I x ∨ entryRow new v x) table (24 * cap)
        s.mem ∧
      ∀ q, q ∈ stillWords j.pl.vm ∨ q ∈ restCells j.pl w.conds w.room →
        Apart q (table, 24 * cap) := by
  have gap : ∀ x, entryRow new v x → ¬Hits (table, 24 * cap) x := fun x hit other => by
    obtain ⟨i, lt, rfl⟩ := other.offset
    exact Nat.not_lt.mpr (Y.stowed.apart i lt) hit
  rcases Y.stowed.place with ⟨rfl, rfl⟩ | ⟨made, lined⟩
  · have old : GoOwned j.p j.H w.a w.I j.pl.main (24 * j.pl.rows) m :=
      h.holds.owned (j.pl.main, 24 * j.pl.rows) (List.mem_of_getElem? (i := 5) rfl)
    rw [rows] at old
    refine ⟨h.holds.engine.lined.2.1, owned_apart old Y.spent.grown gap, ?_⟩
    rw [← rows]
    exact h.toPrimed.main_apart
  · refine ⟨lined, owned_apart (made.owned (I := w.I) h.frame) .refl gap,
      h.toPrimed.fresh_apart fun x hit => ?_⟩
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact made.free i lt

/-- What the last part of Step keeps. -/
theorem Heaped.steady (Y : Heaped j w v o new limit text room script rest table cap cost m s)
    (h : Ready (j.under 256) w m) (E : Extra j w v.setup.rows m)
    (guard : Span (headless j.pl.vm w.I) (w.g + 16) 8)
    (last : GoSpent j.H w.a.sp (switchWords j.pl.vm) 0 s.mem heap) :
    (∀ r ∈ switchWords j.pl.vm,
      GoOwned j.p j.H w.a (fun x => w.I x ∨ entryRow new v x) r.1 r.2 s.mem) ∧
    (∀ x, w.I x ∨ entryRow new v x → heap x = s.mem x) ∧
    GoFrame j.p j.H w.a w.g (fun x => w.I x ∨ entryRow new v x) heap heap := by
  obtain ⟨-, frame, clear⟩ := Y.joined h E guard
  have switch : ∀ r ∈ switchWords j.pl.vm,
      GoOwned j.p j.H w.a (fun x => w.I x ∨ entryRow new v x) r.1 r.2 s.mem := fun r one =>
    owned_apart (switch_own (j := j.under 256) h r one) Y.spent.grown fun x new =>
      switch_clear rfl clear x new r one
  have next := last.frame frame fun x mem r one => (switch r one).apart x mem
  exact ⟨switch, next.same, next.rebase⟩

/-- The main stack, its header and the list of scripts after the last part of Step. -/
theorem Heaped.stacked (Y : Heaped j w v o new limit text room script rest table cap cost m s)
    (h : Ready (j.under 256) w m) (E : Extra j w v.setup.rows m)
    (guard : Span (headless j.pl.vm w.I) (w.g + 16) 8) (rows : j.pl.rows = 1003)
    (last : GoSpent j.H w.a.sp (switchWords j.pl.vm) 0 s.mem heap) :
    Stacked j.p (headless j.pl.vm w.I) heap (j.pl.vm + 296) table cap rest ∧
      (readLE heap (j.pl.vm + 288) 8 = table ∧ readLE heap (j.pl.vm + 304) 8 = word cap) ∧
      readLE heap (j.pl.vm + 128) 8 = new ∧ readLE heap (j.pl.vm + 136) 8 = word (v.count + 1) := by
  have S := Y.stowed
  obtain ⟨-, own, away⟩ := Y.place h rows
  have grown := Y.spent.grown
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have fits := e.read.1
  have header := last.spares (h.toPrimed.header_owned.after grown)
    (switch_apart fits (off := 288) (k := 24) (by decide) (by decide))
  have wide : (j.pl.vm + word 288).toNat + 24 ≤ 2 ^ 64 := (e.read.field 288 24 (by decide)).1
  have piece : GoOwned j.p j.H w.a w.I (j.pl.vm + word 128) 24 m := by
    have := owned_part (h.holds.still (j.pl.vm + 128, 40) (.head _)) (off := 0) (k := 24)
      (show 0 + 24 ≤ 40 by decide)
    rwa [show (j.pl.vm + 128, 40).1 + word 0 = j.pl.vm + word 128 from BitVec.add_zero _] at this
  have list := last.spares (piece.after grown)
    (switch_apart fits (off := 128) (k := 24) (by decide) (by decide))
  have small : (j.pl.vm + word 128).toNat + 24 ≤ 2 ^ 64 := (e.read.field 128 24 (by decide)).1
  have part {off : Nat} (kept : ∀ x, Hits (j.pl.vm + word off, 24) x → heap x = s.mem x)
      (at_ : (j.pl.vm + word off).toNat + 24 ≤ 2 ^ 64) (k : Nat) (inner : k + 8 ≤ 24) :
      readLE heap (j.pl.vm + word (off + k)) 8 = readLE s.mem (j.pl.vm + word (off + k)) 8 := by
    have := read_part kept at_ (off := k) (k := 8) inner
    rwa [BitVec.add_assoc, word, word, ← BitVec.ofNat_add] at this
  obtain ⟨main_, depth, slots⟩ := S.header
  rw [BitVec.add_assoc] at main_ depth slots
  have table_ : ∀ x, Hits (table, 24 * cap) x → heap x = s.mem x :=
    last.spares own fun r one x hit other => by
      obtain ⟨q, mem, inner⟩ := switch_inside (conds := w.conds) (room := w.room) one
      exact away q mem x (inner x other) hit
  have later := (Y.steady h E guard last).2.1
  exact ⟨stacked_kept (I := headless j.pl.vm w.I) (m := s.mem)
      ⟨depth, S.size.1, S.rows, S.items⟩ (fun x mem => ⟨mem, later x (.inl mem.1)⟩)
      (part header wide 8 (by decide)) table_ own.read.1,
    ⟨(part header wide 0 (by decide)).trans main_, (part header wide 16 (by decide)).trans slots⟩,
    (part list small 0 (by decide)).trans (S.fields (128, 8, new) (by simp)),
    (part list small 8 (by decide)).trans
      (S.fields (136, 8, word (v.count + 1)) (.tail _ (.tail _ (.head _))))⟩

/-- After the last part of Step the loop is ready for the first opcode of the script. -/
theorem Heaped.primed (Y : Heaped j w v o new limit text room script rest table cap cost m s)
    (h : Ready (j.under 256) w m) (E : Extra j w v.setup.rows m)
    (guard : Span (headless j.pl.vm w.I) (w.g + 16) 8)
    (extra : j.extra (headless j.pl.vm w.I) m) (rows : j.pl.rows = 1003)
    (count : v.count = j.pl.count) (closed : w.st.conditions = [])
    (mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0)
    (parsed : Spend.Parses script) (few : cap + 1000 < 2 ^ 31)
    (last : GoSpent j.H w.a.sp (switchWords j.pl.vm) 0 s.mem heap)
    (index : readLE heap (j.pl.vm + 152) 8 = word j.pl.count)
    (zeros : readLE heap (j.pl.vm + 328) 8 = 0 ∧ readLE heap (j.pl.vm + 376) 8 = 0 ∧
      readLE heap (j.pl.vm + 168) 8 = 0)
    (token : TokenAt j.pl.vm text script.length room 0 heap ∧
      readLE heap (j.pl.vm + 208) 4 = 0xffffffff)
    (enough : script.length * j.fee + spare ≤ j.H.room heap) :
    Primed ((movedJob j new text room script table cap).under 256)
      (w.start (entryRow new v) (rest.map Item.bytes) 0 spare) heap := by
  obtain ⟨same, -, clear⟩ := Y.joined h E guard
  obtain ⟨lined, own, away⟩ := Y.place h rows
  obtain ⟨-, later, frame⟩ := Y.steady h E guard last
  obtain ⟨stack, header, list⟩ := Y.stacked h E guard rows last
  have total : GoSpent j.H w.a.sp (v.setup.rows ++ (j.pl.vm + 288, 24) :: turnWords j.pl) cost m
      heap :=
    Y.spent.trans ((advance_turn (switch_advance last)).wider
      (fun _ mem => List.mem_append_right _ (.tail _ mem)) le_rfl)
  have entry : ScriptAt j.p (fun x => w.I x ∨ entryRow new v x) heap new j.pl.count text room
      script := by
    have := Y.stowed.entry.kept (J := fun x => w.I x ∨ entryRow new v x) (heap := heap)
      fun x mem => ⟨mem.imp_left And.left, later x (mem.imp_left And.left)⟩
    rwa [show v.setup.count = j.pl.count from count] at this
  rw [count] at list
  exact Primed.moved (j := j.under 256) h.toPrimed E guard total frame
    (fun x new r mem => clear x new r (mem.imp_right rest_cells)) closed
    ⟨Y.stowed.size.2.1, few⟩ lined (own.after last.grown) away header
    ⟨stack.1, stack.2.1, stack.2.2.1, fun x mem => item_kept (stack.2.2.2 x mem) fun x mem =>
      ⟨.inl mem.1, rfl⟩⟩ list entry index zeros token parsed mode
    (j.steady _ _ _ _ extra fun x mem => ⟨.inl mem.1, (later x (.inl mem.1)).trans (same x mem)⟩)
    enough

end BtcLean.Impl.ISA.X86.WitnessTurn
