import BtcLean.Impl.ISA.RV64.LoopCopied
import BtcLean.Impl.ISA.RV64.LoopTurned
import BtcLean.Impl.ISA.RV64.LoopTurnNeeds
import BtcLean.Impl.ISA.RV64.LoopTurns

/-!
  # The end of the first script of a P2SH input on RV64

  If the second script has the P2SH form, then Step copies the main stack at the
  end of the first script. Then it goes on with the second one.

  Checked claims:
  * The loop calls Step for the first opcode of the second script, on the stack
    that the first one left. The engine holds a copy of this stack.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Script (Token)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {r : Nat → Word} {link : Word}
  {S : Scripts}

/-- Step copies the stack and starts the second script. -/
theorem saves (N : TurnNeeds j lib S) (save : ∀ I m, j.extra I m → SaveCode j.p lib j.H I m)
    (h : Ready (j.under 256) w m) (top : 40 ≤ w.a.top) (closed : w.st.conditions = [])
    (first : j.pl.index = 0) (more : 1 < j.pl.count) (some : (S 1).1 ≠ [])
    (marked : readLE m (j.pl.vm + 82) 1 = 1)
    (quiet : readLE m (j.pl.vm + 392) 8 = 0 ∨ ∀ t ∈ Token.readAll (S 1).1, Bare t.opcode)
    {spare : Nat} (rich : (S 1).1.length * j.fee + spare + j.H.charge 24 +
      j.H.charge (24 * w.st.stack.length) ≤ w.spare)
    (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) (self : r 5 = j.pl.vm)
    (keeps : Keeps (btcdRV64ExecuteLoopBase + word 40) j.pl.vm w.a.sp m)
    (hold : Holding link j.pl.vm w.a.sp m) :
    Served j.p lib (fun t => ∃ q items, w.st.stack = items.map Item.bytes ∧
      Round (Job.at_ j S 1) (w.start (Hits (q, 24 * items.length)) w.st.stack 0 spare) link t ∧
      Saved j.p (fun x => w.I x ∨ Hits (q, 24 * items.length) x) t.mem j.pl.vm q items ∧
      GoSpent j.H w.a.sp (advanceWords j.pl)
        (j.H.charge 24 + j.H.charge (24 * w.st.stack.length)) m t.mem)
      ⟨btcdRV64EngineStepBase + word 272, r, m⟩ := by
  have enough : j.H.charge 24 + j.H.charge (24 * w.st.stack.length) +
      ((S 1).1.length * j.fee + spare) ≤ j.H.room m := by
    have : _ + w.spare ≤ j.H.room m := h.enough
    omega
  have code := N.code _ _ h.extra
  have list := N.entry _ _ h.extra
  have few := N.few
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  refine (clears (N.clear _ _ h.extra) h N.deep top closed (by omega) stack thread self keeps
    hold).bind fun ⟨pc1, r1, m1⟩ ⟨pc1, sp1, g1, keeps1, hold1, spent1, none1⟩ => ?_
  dsimp only at pc1 sp1 g1 keeps1 hold1 spent1 none1
  subst pc1
  refine (copies h (by have := N.deep; omega) top code (save _ _ h.extra) first marked
    (by have := spent1.grown.room; omega) spent1 none1 sp1 g1 keeps1 hold1).bind
    fun ⟨_, r2, m2⟩ ⟨q, items, eq, C⟩ => ?_
  have pc2 : _ = _ := C.pc
  dsimp only at pc2
  subst pc2
  have size : w.st.stack.length = items.length := by rw [eq, List.length_map]
  have total : GoSpent j.H w.a.sp (advanceWords j.pl)
      (j.H.charge 24 + j.H.charge (24 * w.st.stack.length)) m m2 := by
    rw [size]
    refine (spent1.wider (fun q mem => ?_) le_rfl).trans C.spent
    simp only [altWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [advanceWords]
  have h2 : Frames j.p j.H w.a w.g w.I j.pl.vm m2 :=
    (h.frames top code).after total fun x mem q one => (h.advance_own q one).apart x mem
  have same : ∀ x, w.I x → m2 x = m x := (h.stretch (turn_spent (advance_turn total))).1
  have scripts : ∀ x, Hits (j.pl.vm + 128, 24) x → m2 x = m x := (h.advance_kept total).2
  have small := (e.read.field 128 24 (by decide)).1
  have owned0 := h.last_own
  have owned := fun q mem => (owned0 q mem).after total.grown
  refine Served.block (tail (S := S) (n := 1) (k := j.pl.count) (table := j.pl.table) h2 C.self
    C.stack C.thread C.index ?_ (by omega) ((read_first scripts small (by decide)).trans
    e.scripts.1) ?_ (fun i ge lt => (list i lt (by omega)).kept fun x mem => ⟨mem, same x mem⟩)
    (owned _ (.head _)) (owned _ (.tail _ (.head _))) C.keeps) fun ⟨_, r3, m3⟩ T => ?_
  · have := read_part scripts small (off := 8) (k := 8) (by decide)
    rw [show j.pl.vm + 128 + word 8 = j.pl.vm + 136 by rw [BitVec.add_assoc]; rfl] at this
    exact this.trans e.scripts.2
  · have at_ := (e.fixed (j.pl.vm, 128) (.head _)).field 80 2 (show 80 + 2 ≤ 128 by decide)
    exact (Taproot.read_kept same at_).trans (N.version _ _ h.extra)
  rw [show nextIndex S 1 j.pl.count = 1 from ite_eq_right fun yes => some yes.2] at T
  have pc3 : _ = _ := T.pc
  rw [show btcdRV64ExecuteLoopBase + word 40 &&& ~~~1 = btcdRV64ExecuteLoopBase + word 40 by
    decide] at pc3
  dsimp only at pc3
  subst pc3
  have spent3 := T.spent h2 owned
  have total3 : GoSpent j.H w.a.sp (advanceWords j.pl)
      (j.H.charge 24 + j.H.charge (24 * w.st.stack.length)) m m3 :=
    total.trans (last_advance spent3)
  have fresh : ∀ x, Hits (q, 24 * items.length) x → j.H.live m3 x ∧ ¬j.H.live m x := fun x hit =>
    ⟨spent3.grown.live x (C.fresh x hit).1,
      fun live => (C.fresh x hit).2 (spent1.grown.live x live)⟩
  have ready : Ready ((Job.at_ j S 1).under 256)
      (w.start (Hits (q, 24 * items.length)) w.st.stack 0 spare) m3 := by
    refine Ready.advance_new (j := j.under 256) h total3 fresh closed N.base.1
      (list 1 more (by omega))
      ⟨T.index, more⟩ ⟨(T.high h2 328 (by decide) (by decide)).trans C.zeros.1,
        (T.high h2 376 (by decide) (by decide)).trans C.zeros.2, T.separator⟩ (T.token more)
      (N.parsed 1 more (by omega)) ⟨N.base.2, quiet⟩ ?_
    have three : j.H.room m ≤ j.H.room m3 + _ := total3.grown.room
    change (S 1).1.length * j.fee + spare ≤ j.H.room m3
    omega
  -- The copy is still there.
  have saved : Saved j.p (fun x => w.I x ∨ Hits (q, 24 * items.length) x) m3 j.pl.vm q items := by
    refine C.saved.kept (fun x mem => ⟨mem, ?_⟩) (fun x hit => ?_) e.read.1
    · rcases mem with old | new
      · exact ((h.stretch (turn_spent (advance_turn total3))).1 x old).trans (same x old).symm
      refine T.changes x fun r one => ?_
      rcases List.mem_cons.mp one with rfl | one
      · have off : w.a.depth + w.a.top ≤ (x - (w.a.sp - word w.a.depth)).toNat :=
          ready.frame.off x (.inr new)
        have deep := h2.area.1
        have floor := h2.frame.held.deep
        have := x.isLt
        have := w.a.sp.isLt
        rw [BitVec.toNat_sub, StackArea.below_nat (by omega)] at off ⊢
        dsimp only
        omega
      · by_contra! inside
        obtain ⟨o, lt, rfl⟩ := Hits.offset (r := r) inside
        exact (C.fresh _ new).2 (spent1.grown.live _ ((owned0 r one).safe.2 o lt).live)
    · refine spent3.kept x ?_ fun r one => ?_
      · obtain ⟨o, lt, rfl⟩ := hit.offset
        have whole : GoOwned j.p j.H w.a w.I (j.pl.vm + 176) 112 m :=
          h.advance_own (j.pl.vm + 176, 112) (.tail _ (.head _))
        have safe := (whole.after total.grown).safe.2 (88 + o) (by omega)
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc j.pl.vm] at safe
      · by_contra! inside
        have fits := e.read.1
        simp only [lastWords, List.mem_cons, List.not_mem_nil, or_false] at one
        rcases one with rfl | rfl | rfl
        · exact field_apart fits 264 24 152 8 (by decide) (by decide) x hit inside
        · exact field_apart fits 264 24 168 8 (by decide) (by decide) x hit inside
        · exact field_apart fits 264 24 176 88 (by decide) (by decide) x hit inside
  refine Served.block (enters (j := Job.at_ j S 1) (N.loop _ _ ready.extra) ready top
    (T.hold h2 C.keeps C.hold) T.stack T.thread (T.reply.1.trans (ite_eq_left more)) T.reply.2)
    fun t ⟨round, mem⟩ => .done ⟨q, items, eq, round, ?_, ?_⟩
  · rw [mem]
    exact saved
  · rw [mem]
    exact total3

end BtcLean.Impl.ISA.RV64.Loop
