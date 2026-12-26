import BtcLean.Impl.ISA.LoopSaved
import BtcLean.Impl.ISA.X86.LoopClosed
import BtcLean.Impl.ISA.X86.LoopForward
import BtcLean.Impl.ISA.X86.PayToHashFirst

/-!
  # The end of the first script of a P2SH input on x86-64

  If the second script has the P2SH form, then Step copies the main stack at the
  end of the first script. Then it goes on with the second one.

  Checked claims:
  * The loop calls Step for the first opcode of the second script, on the stack
    that the first one left. The engine holds a copy of this stack.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (movedWords)

/-- What the P2SH case of Step needs besides the general loop. The calls of the
runtime get `d` bytes of the stack. -/
structure HashNeeds (j : Job) (lib : Library) (d fee : Nat) : Prop where
  /-- The code and the constants. -/
  image : ∀ I m, j.extra I m → PayToHash.Image j.p I m
  /-- The calls that the proof does not follow. -/
  calls : PayToHash.Calls j.p lib j.H d fee
  /-- The stack for Step. -/
  deep : 272 + d ≤ j.need ∧ 312 ≤ j.need

variable {j : Job} {lib : Library} {w : Turn} {d e fee : Nat} {link : Word} {S : Scripts}
  {s : State} {H : GoHeap} {sp : Word} {cost : Nat} {m heap : Memory}

/-- Step changes the words of the default case, if the header of the list and the
depth of the main stack have their old values. -/
theorem moved_advance {pl : Place} (h : GoSpent H sp (movedWords pl.vm) cost m heap)
    (same : ∀ off ∈ [128, 136, 144, 296],
      readLE heap (pl.vm + word off) 8 = readLE m (pl.vm + word off) 8) :
    GoSpent H sp (advanceWords pl) cost m heap := by
  have at_ (a b : Nat) : pl.vm + word a + word b = pl.vm + word (a + b) := by
    rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]
  have wide : GoSpent H sp ((pl.vm + word 128, 8 * 3) :: (pl.vm + word 296, 8 * 1) ::
      advanceWords pl) cost m heap := by
    refine ⟨h.grown, fun x safe away => h.kept x safe fun r mem => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · by_contra! inside
      obtain ⟨o, lt, rfl⟩ := Hits.offset (r := (pl.vm + 128, 40)) inside
      dsimp only at lt
      by_cases low : o < 24
      · exact absurd (hits_offset (a := pl.vm + word 128) (n := 8 * 3) low)
          (Nat.not_lt.mpr (away _ (.head _)))
      · have := hits_offset (a := pl.vm + word 152) (n := 16) (i := o - 24) (by omega)
        rw [at_, show 152 + (o - 24) = 128 + o by omega, ← at_] at this
        exact absurd this (Nat.not_lt.mpr (away (pl.vm + 152, 16)
          (.tail _ (.tail _ (.head _)))))
    all_goals exact away _ (by simp [advanceWords, word])
  refine (wide.unchanged fun i lt => ?_).unchanged fun i lt => ?_
  · rw [at_]
    refine same _ ?_
    interval_cases i <;> simp
  · obtain rfl : i = 0 := by omega
    rw [at_]
    exact same _ (by simp)

/-- Step copies the stack and starts the second script. -/
theorem saves (N : TurnNeeds j lib d S) (C : HashNeeds j lib e fee)
    (h : Ready (j.under 256) w s.mem) (top : 64 ≤ w.a.top) (closed : w.st.conditions = [])
    (first : j.pl.index = 0) (more : 1 < j.pl.count) (some : (S 1).1 ≠ [])
    (marked : readLE s.mem (j.pl.vm + 82) 1 = 1)
    (mode : readLE s.mem (j.pl.vm + 392) 8 = 0 ∨ ∀ t ∈ Script.Token.readAll (S 1).1, Bare t.opcode)
    {spare : Nat} (rich : (S 1).1.length * j.fee + spare + j.H.charge 24 +
      j.H.charge (24 * w.st.stack.length) ≤ w.spare)
    (run : Runs (btcdAMD64EngineStepBase + word 412) (w.a.sp - word 248) w.g s)
    (self : s.regs 0 = j.pl.vm)
    (keeps : Keeps (btcdAMD64ExecuteLoopBase + word 31) j.pl.vm w.a.sp s.mem)
    (hold : Holding link j.pl.vm w.a.sp s.mem) :
    Served j.p lib (fun t => ∃ q items, w.st.stack = items.map Item.bytes ∧
      Round (j.script S 1) (w.start (Hits (q, 24 * items.length)) w.st.stack 0 spare) link t ∧
      Saved j.p (fun x => w.I x ∨ Hits (q, 24 * items.length) x) t.mem j.pl.vm q items ∧
      GoSpent j.H w.a.sp (advanceWords j.pl)
        (j.H.charge 24 + j.H.charge (24 * w.st.stack.length)) s.mem t.mem) s := by
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have enough : j.H.charge 24 + j.H.charge (24 * w.st.stack.length) +
      ((S 1).1.length * j.fee + spare) ≤ j.H.room s.mem := by
    have : _ + w.spare ≤ j.H.room s.mem := h.enough
    omega
  have list := N.entry _ _ h.extra
  have few := N.few
  have deep := C.deep
  have clear := N.clear _ _ h.extra
  have image := C.image _ _ h.extra
  have e0 : Engine j.p w.I j.ctx j.pl s.mem := h.holds.engine
  refine (clears_alt clear h N.deep top closed (by omega) run self keeps).bind
    fun t ⟨run1, k1, spent1, none1⟩ => ?_
  change Served j.p lib _ t
  obtain ⟨items, K⟩ := h.closed closed marked (N.version _ _ h.extra) N.base.2 N.rows top spent1
    none1
  have size : w.st.stack.length = items.length := by rw [K.eq, List.length_map]
  rw [size] at enough ⊢
  have room1 := spent1.grown.room
  refine (PayToHash.Tail.copy_run held_turn image C.calls ⟨k1, .refl⟩ K.engine (by omega) run1 K.few
    (K.list.2.2.trans (by rw [first]; rfl)) (.owned K.engine.table)
    (by change 0 + j.H.charge (24 * items.length) ≤ _; omega)).bind
    fun u ⟨run2, self2, q, b2, e2, own2, ⟨new, even⟩, copies⟩ => ?_
  change Served j.p lib _ u
  have wide1 : GoSpent j.H w.a.sp (advanceWords j.pl) (j.H.charge 24) s.mem t.mem :=
    spent1.wider (fun q mem => by
      simp only [altWords, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> simp [advanceWords]) le_rfl
  have frame1 := (h.stretch (turn_spent (advance_turn wide1))).2
  have second := moved_advance (narrow frame1 (by omega) b2.effect k1.holds b2.kept.holds)
    fun off mem => by
      have eq (x : Word) (old : (off, 8, x) ∈ (viewOf t.mem j.pl.vm items.length).fields j.pl.main)
          (new : (off, 8, x) ∈ ({ viewOf t.mem j.pl.vm items.length with
            ordinal := 0, counted := 0, index := 1,
            saved := (q, word items.length, word items.length) } : PayToHash.View).fields
              j.pl.main) :
          readLE u.mem (j.pl.vm + word off) 8 = readLE t.mem (j.pl.vm + word off) 8 :=
        (e2.holds _ new).trans (K.engine.holds _ old).symm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact eq (viewOf t.mem j.pl.vm items.length).list (by simp) (by simp)
      · exact eq (viewOf t.mem j.pl.vm items.length).count (by simp) (by simp)
      · exact eq (viewOf t.mem j.pl.vm items.length).limit (by simp) (by simp)
      · exact eq (word (viewOf t.mem j.pl.vm items.length).items) (by simp) (by simp)
  have wide2 : GoSpent j.H w.a.sp (advanceWords j.pl)
      (j.H.charge 24 + (0 + j.H.charge (24 * items.length))) s.mem u.mem := wide1.trans second
  obtain ⟨same2, frame2⟩ := h.stretch (turn_spent (advance_turn wide2))
  have same1 := (h.stretch (turn_spent (advance_turn wide1))).1
  have board := e2.board e0.write (n := 1) (k := j.pl.count) (table := j.pl.table) rfl
    K.list.2.1 K.list.1 rfl rfl
  refine Served.block (tail (S := S) clear.step (N.code _ _ h.extra).tables image.user frame2
    (by have := N.deep; omega) b2.kept board run2 self2 (by omega) (by decide)
    fun i _ lt => list i lt) fun v T => ?_
  rw [show nextIndex S 1 j.pl.count = 1 from ite_eq_right fun yes => some yes.2] at T
  have total := wide2.trans (switch_advance T.spent)
  rw [show j.H.charge 24 + (0 + j.H.charge (24 * items.length)) + 0 =
    j.H.charge 24 + j.H.charge (24 * items.length) by omega] at total
  have live : ∀ x, Hits (q, 24 * items.length) x → j.H.live u.mem x ∧ ¬j.H.live s.mem x := by
    intro x hit
    obtain ⟨o, lt, rfl⟩ := hit.offset
    exact ⟨new.live o lt, fun was => new.free o lt (spent1.grown.live _ was)⟩
  have ready : Ready ((j.script S 1).under 256)
      (w.start (Hits (q, 24 * items.length)) w.st.stack 0 spare) v.mem := by
    refine Ready.advance_new (j := j.under 256) h total
      (fun x hit => ⟨T.spent.grown.live x (live x hit).1, (live x hit).2⟩) closed N.base.1
      (list 1 more) ⟨T.index, more⟩ T.zeros (T.token more) (N.parsed 1 more)
      ⟨N.base.2, mode⟩ ?_
    have three : j.H.room s.mem ≤ j.H.room v.mem + _ := total.grown.room
    change (S 1).1.length * j.fee + spare ≤ j.H.room v.mem
    omega
  -- The copy is in the memory, and the rest of Step keeps it.
  have made : Saved j.p (fun x => w.I x ∨ Hits (q, 24 * items.length) x) u.mem j.pl.vm q items := {
    first := e2.holds (264, 8, q) (by simp)
    cap := e2.holds (280, 8, word items.length) (by simp [viewOf])
    stack := by
      refine ⟨e2.holds (272, 8, word items.length) (by simp [viewOf]), K.few,
        K.stack.2.2.1.copied fun k lt x mem => ?_, fun x mem => item_kept (K.stack.2.2.2 x mem)
          fun x mem => ⟨.inl mem, (same2 x mem).trans (same1 x mem).symm⟩⟩
      obtain ⟨one, two, three⟩ := copies k lt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact one.trans (congrArg (readLE t.mem · 8) (BitVec.add_zero _).symm)
      · exact two
      · exact three
    rows := ⟨own2.read.1, fun i lt => ⟨own2.read.2 i lt, .inr (hits_offset lt)⟩⟩
    lined := even }
  have saved := made.kept (heap := v.mem) (J := fun x => w.I x ∨ Hits (q, 24 * items.length) x)
    (fun x mem => ⟨mem, ?_⟩) (fun x hit => ?_) e0.read.1
  · refine Served.block (enters (j := j.script S 1) (N.loop _ _ ready.extra) image.user ready (by
      change 48 ≤ w.a.top; omega) (T.holding hold) T.stays T.run
      (T.reply.1.trans (ite_eq_left more)) T.reply.2)
      fun x ⟨round, mem⟩ => .done ⟨q, items, K.eq, round, ?_, ?_⟩
    · rw [mem]
      exact saved
    · rw [mem]
      exact total
  · rcases mem with old | new'
    · exact ((h.stretch (turn_spent (advance_turn total))).1 x old).trans (same2 x old).symm
    have safe := ready.frame.safe x (.inr new')
    refine T.spent.kept x ⟨(live x new').1, safe.user, safe.high⟩ fun r one => ?_
    by_contra! inside
    obtain ⟨o, lt, rfl⟩ := Hits.offset (r := r) inside
    exact (live _ new').2 ((switch_own h r one).safe.2 o lt).live
  · refine T.spent.kept x ?_ fun r one => ?_
    · obtain ⟨o, lt, rfl⟩ := hit.offset
      have whole : GoOwned j.p j.H w.a w.I (j.pl.vm + 176) 112 s.mem :=
        h.advance_own (j.pl.vm + 176, 112) (.tail _ (.head _))
      have safe := (whole.after wide2.grown).safe.2 (88 + o) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc j.pl.vm] at safe
    · by_contra! inside
      have fits := e0.read.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl | rfl | rfl
      · exact field_apart fits 264 24 152 16 (by decide) (by decide) x hit inside
      · exact field_apart fits 264 24 168 8 (by decide) (by decide) x hit inside
      · exact field_apart fits 264 24 176 88 (by decide) (by decide) x hit inside
      · exact field_apart fits 264 24 376 8 (by decide) (by decide) x hit inside

end BtcLean.Impl.ISA.X86.Loop
