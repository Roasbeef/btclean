import BtcLean.Impl.ISA.RV64.LoopRelist

/-!
  # The loop goes on with the redeem script on RV64

  Checked claims:
  * If the redeem script is empty, then the engine is done, and the main stack
    holds the saved items below it.
  * Else the loop calls Step for the first opcode of the redeem script on these
    items.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m heap out : Memory} {link back q arr : Word}
  {x : Item} {rest items its : List Item} {cost more : Nat} {S : Scripts}

/-- The redeem script is the only script that is left. -/
abbrev redeems (x : Item) : Scripts := fun _ => (x.bytes, x.ptr, x.cap)

/-- The loop for the redeem script, which the new list at `arr` has at the index 2. -/
abbrev Job.redeem (j : Job) (arr : Word) (x : Item) : Job :=
  j.relist arr 3 2 x.ptr x.cap x.bytes

/-- A stack of items stays one with more inputs. -/
theorem stacked_wider {p : Permissions} {I J : Word → Prop} {depth array : Word} {limit : Nat}
    (h : Stacked p I m depth array limit items) :
    Stacked p (fun y => I y ∨ J y) m depth array limit items :=
  ⟨h.1, h.2.1, h.2.2.1, fun y mem => item_kept (h.2.2.2 y mem) fun _ one => ⟨.inl one, rfl⟩⟩

/-- The redeem script as an entry of the new list. -/
theorem Refilled.script {t : State} (h : Refilled j w back link q x rest cost m arr t) :
    ScriptAt j.p (fun y => w.I y ∨ Hits (arr, 96) y) t.mem arr 2 x.ptr x.cap x.bytes := by
  have item : x.At j.p w.I t.mem := h.middle.saved.stack.2.2.2 x (.head _)
  obtain ⟨span, contents, short, fits, small⟩ := item
  have array := h.array.read
  refine ⟨h.lined, ⟨?_, h.entry⟩, ⟨fits, small, by omega⟩, span.mono fun _ s => ⟨s.1, .inl s.2⟩,
    contents⟩
  have whole : Span (Seen j.p fun y => w.I y ∨ Hits (arr, 96) y) arr 96 :=
    ⟨array.1, fun i lt => ⟨array.2 i lt, .inr (hits_offset lt)⟩⟩
  exact whole.field 48 24 (by decide)

/-- The last part of Step keeps the header of the list of scripts. -/
theorem Turned.low {i k : Nat} {t : State} (T : Turned w.a w.g j.pl.vm back S i k m t)
    (h : Frames j.p j.H w.a w.g w.I j.pl.vm m) (off : Nat) (fits : off + 8 ≤ 152) :
    readLE t.mem (j.pl.vm + word off) 8 = readLE m (j.pl.vm + word off) 8 :=
  T.changes.read fun q mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · have := h.apart.flip.storeField 120 88 (by decide) |>.field off 8 (by omega)
      rwa [show w.a.sp - word 256 + BitVec.ofNat 64 120 = w.a.sp - word 136 by
        rw [word, word]; bv_omega] at this
    · exact fields_apart j.pl.vm (i := off) (n := 8) (j := 152) (k := 8) (by omega) (by omega)
    · exact fields_apart j.pl.vm (i := off) (n := 8) (j := 168) (k := 8) (by omega) (by omega)
    · exact fields_apart j.pl.vm (i := off) (n := 8) (j := 176) (k := 88) (by omega) (by omega)

/-- From the place where all cases of Step meet to its return. -/
theorem Refilled.turns {t0 : State}
    (h : Refilled j w (btcdRV64ExecuteLoopBase + word 40) link q x rest cost m arr t0)
    (N : TurnNeeds j lib S) :
    CheckedArrives j.p t0 fun t => Turned w.a w.g j.pl.vm (btcdRV64ExecuteLoopBase + word 40)
        (redeems x) (nextIndex (redeems x) 2 3) 3 t0.mem t ∧
      GoSpent j.H w.a.sp (lastWords j.pl.vm) 0 t0.mem t.mem ∧
      Holding link j.pl.vm w.a.sp t.mem ∧
      ∀ y, w.I y ∨ Hits (arr, 96) y → t.mem y = t0.mem y := by
  have script := h.script
  obtain ⟨pc, r, m1⟩ := t0
  obtain ⟨pc0, sp0, g0, self0, M, list, array, fresh, lined, entry, held⟩ := h
  dsimp only at pc0 sp0 g0 self0 M list array entry held script ⊢
  subst pc0
  have same := (M.ready.stretch (turn_spent (w := w) M.spent)).1
  have extra := j.steady _ _ _ m1 M.ready.extra fun x mem => ⟨mem, same x mem⟩
  have F := M.frames.protect array
  have own : ∀ q ∈ lastWords j.pl.vm, GoOwned j.p j.H w.a
      (fun y => w.I y ∨ Hits (arr, 96) y) q.1 q.2 m1 := fun q mem =>
    owned_protect ((M.ready.last_own q mem).after M.spent.grown) (M.ready.last_own q mem) fresh
  refine Stepping.arrives (tail (S := redeems x) (n := 2) (k := 3) (table := arr) F self0 sp0 g0
    M.index list.2 (by decide) list.1 (N.version _ _ extra) (fun i ge lt => by
      obtain rfl : i = 2 := by omega
      exact script) (own _ (.head _)) (own _ (.tail _ (.head _))) M.keeps) fun t T => ?_
  have spent := T.spent F own
  exact ⟨t, .refl, T, spent, T.hold F M.keeps M.hold, fun y mem =>
    spent.kept y (F.frame.safe y mem) fun r one => (own r one).apart y mem⟩

/-- The loop runs the redeem script next, or it is done. -/
theorem Refilled.goes {t0 : State}
    (h : Refilled j w (btcdRV64ExecuteLoopBase + word 40) link q x rest cost m arr t0)
    (N : TurnNeeds j lib S) (top : 40 ≤ w.a.top) (closed : w.st.conditions = [])
    (plain : readLE m (j.pl.vm + 392) 8 = 0) (parsed : Spend.Parses x.bytes) {spare : Nat}
    (rich : x.bytes.length * j.fee + spare + cost ≤ w.spare) :
    CheckedArrives j.p t0 fun t =>
      (x.bytes = [] ∧ spare ≤ j.H.room t.mem ∧ Halted j w link rest m t) ∨
      (x.bytes ≠ [] ∧
        Round (Job.redeem j arr x) (w.start (Hits (arr, 96)) (rest.map Item.bytes) 0 spare) link t ∧
        ∃ cost, GoSpent j.H w.a.sp (turnWords j.pl) cost m t.mem) := by
  have few : rest.length ≤ 1000 := by
    have := h.middle.saved.stack.2.1
    rw [List.length_cons] at this
    omega
  refine Stepping.arrives (h.turns N) fun ⟨pc, r, m2⟩ ⟨T, spent, hold, same⟩ => ?_
  have script := h.script.kept (J := fun y => w.I y ∨ Hits (arr, 96) y)
    fun y mem => ⟨mem, same y mem⟩
  obtain ⟨pc0, sp0, g0, self0, M, list, array, fresh, lined, entry, held⟩ := h
  have pc1 : pc = _ := T.pc
  rw [show btcdRV64ExecuteLoopBase + word 40 &&& ~~~1 = btcdRV64ExecuteLoopBase + word 40 by
    decide] at pc1
  subst pc1
  dsimp only at spent hold same script
  have total : GoSpent j.H w.a.sp (turnWords j.pl) cost m m2 :=
    (M.spent.trans (advance_turn (last_advance spent))).weaken (by omega)
  have kept := M.main_kept spent held
  have count : readLE m2 (j.pl.vm + 136) 8 = word 3 :=
    (T.low M.frames 136 (by decide)).trans list.2
  have extra := j.steady _ _ _ m2 M.ready.extra fun y mem =>
    ⟨mem, (M.ready.stretch (turn_spent (w := w) total)).1 y mem⟩
  have left : x.bytes.length * j.fee + spare ≤ j.H.room m2 := by
    have one : _ + w.spare ≤ j.H.room m := M.ready.enough
    have two : j.H.room m ≤ j.H.room m2 + cost := total.grown.room
    omega
  by_cases none : x.bytes = []
  · have eq : nextIndex (redeems x) 2 3 = 3 := ite_eq_left ⟨by decide, none⟩
    rw [eq] at T
    exact ⟨_, .refl, .inl ⟨none, by dsimp only; omega, rfl, T.stack, T.thread, T.reply, hold, M.ready,
      ⟨_, total⟩, ⟨3, 3, T.index, count, le_rfl, by decide⟩, kept, few⟩⟩
  have eq : nextIndex (redeems x) 2 3 = 2 := ite_eq_right fun yes => none yes.2
  rw [eq] at T
  have grown := spent.grown
  have ready : Ready ((Job.redeem j arr x).under 256)
      (w.start (Hits (arr, 96)) (rest.map Item.bytes) 0 spare) m2 := by
    refine Ready.restored (j := j.under 256) M.ready total (fun y hit => ?_) closed N.base.1
      (stacked_wider kept) few ⟨(T.low M.frames 128 (by decide)).trans list.1, count⟩ script
      ⟨T.index, by decide⟩ ⟨(T.high M.frames 328 (by decide) (by decide)).trans M.zeros.1,
        (T.high M.frames 376 (by decide) (by decide)).trans M.zeros.2, T.separator⟩
      (T.token (by decide)) parsed ⟨N.base.2, .inl plain⟩ left
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact ⟨grown.live _ (array.safe.2 i lt).live, fresh i lt⟩
  refine Stepping.arrives (enters (j := Job.redeem j arr x) (N.loop _ _ ready.extra) ready top hold
    T.stack T.thread (T.reply.1.trans (ite_eq_left (by decide))) T.reply.2)
    fun t ⟨round, mem⟩ => ⟨t, .refl, .inr ⟨none, round, cost, ?_⟩⟩
  rw [mem]
  exact total

end BtcLean.Impl.ISA.RV64.Loop
