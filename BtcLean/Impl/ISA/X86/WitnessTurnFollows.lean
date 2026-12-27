import BtcLean.Impl.ISA.LoopCrammed
import BtcLean.Impl.ISA.X86.LoopHalted
import BtcLean.Impl.ISA.X86.LoopRewound
import BtcLean.Impl.ISA.X86.LoopTail
import BtcLean.Impl.ISA.X86.WitnessTurnMoved

/-!
  # The start of a witness script with more than 1,000 items on x86-64

  The witness program put its script on the list of scripts, and it put more than 1,000 items on
  the main stack. Step goes on with this script if it is not empty.

  Checked claims:
  * The loop calls Step for the first opcode of the script. The main stack is in the table that
    verifyWitnessProgram left.
  * If the script is empty, then the engine is done with these items.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTurn

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {v : View} {o : Nat → Word}
  {new text table link : Word} {limit room cap cost spare d : Nat} {script : List UInt8}
  {rest : List Item} {m : Memory} {s : State}

/-- What the last part of Step needs of the engine. -/
theorem Heaped.board (Y : Heaped j w v o new limit text room script rest table cap cost m s)
    (h : Ready (j.under 256) w m) (E : Extra j w v.setup.rows m)
    (guard : Span (headless j.pl.vm w.I) (w.g + 16) 8) (top : 64 ≤ w.a.top)
    (index : v.index = j.pl.count) (count : v.count = j.pl.count) :
    Board j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩
      (fun x => headless j.pl.vm w.I x ∨ entryRow new v x) s.mem j.pl.vm
      [(152, 8, word j.pl.count), (160, 8, 0), (376, 8, 0), (136, 8, word (j.pl.count + 1)),
        (128, 8, new), (80, 2, 0), (328, 8, 0)] := by
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  obtain ⟨-, frame, clear⟩ := Y.joined h E guard
  have grown := Y.spent.grown
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have source : Source j.p j.H w.a m j.pl.vm 440 :=
    ⟨e.read, h.holds.engine_safe h.frame, h.holds.engine_off h.frame⟩
  refine ⟨(source.callee (k := 248) h.frame.held (by omega) (by change 312 ≤ _; omega)).grown grown,
    e.write, fun r one => ?_, fun q mem => ?_, fun q mem => ?_⟩
  · exact owned_fewer ((owned_apart (switch_own (j := j.under 256) h r one) grown fun x new =>
      switch_clear rfl clear x new r one).callee (k := 248) frame (by omega)
        (by change 312 ≤ _; omega)) fun x mem => mem.imp_left And.left
  · refine Y.stowed.fields q ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← index]
      exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
    · simp
    · simp
    · rw [← count]
      exact .tail _ (.tail _ (.head _))
    · simp
    · simp
    · simp
  · revert q
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide

/-- The loop calls Step for the first opcode of the script, or the script is empty and the
engine is done. In the last case the script starts in the memory `mid`, which is not a memory of
the run. -/
def Follows (j k : Job) (w u : Turn) (link : Word) (ex : List (Word × Nat)) (script : List UInt8)
    (rest : List Item) (cost : Nat) (m : Memory) (t : State) : Prop :=
  GoSpent j.H w.a.sp (ex ++ (j.pl.vm + 288, 24) :: turnWords j.pl) cost m t.mem ∧
    ((script = [] ∧ ∃ mid, GoSpent j.H w.a.sp (ex ++ (j.pl.vm + 288, 24) :: turnWords j.pl) cost m
        mid ∧ Halted k u link [] rest mid t) ∨
      (script ≠ [] ∧ AtCall k u t ∧ readLE t.mem u.a.sp 8 = btcdAMD64ExecuteLoopBase + word 31 ∧
        Holding link k.pl.vm u.a.sp t.mem ∧
        Packed k u.a u.g u.I u.st (headless k.pl.vm u.I) t.mem))

/-- From the place where all cases of the end of a script meet to the first opcode of the script,
or to the end of the loop. -/
theorem Heaped.begins (N : TurnCode j lib d)
    (Y : Heaped j w v (outer m (w.a.sp - word 248)) new limit text room script rest table cap cost
      m s)
    (h : Ready (j.under 256) w m) (E : Extra j w v.setup.rows m)
    (guard : Span (headless j.pl.vm w.I) (w.g + 16) 8)
    (extra : j.extra (headless j.pl.vm w.I) m) (rows : j.pl.rows = 1003)
    (small : j.pl.count ≤ 3) (index : v.index = j.pl.count) (count : v.count = j.pl.count)
    (closed : w.st.conditions = [])
    (mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0)
    (parsed : Spend.Parses script) (few : cap < 2 ^ 30) (many : 1000 < rest.length)
    (top : 64 ≤ w.a.top) (hold : Holding link j.pl.vm w.a.sp m)
    (rich : cost + (script.length * j.fee + spare) ≤ j.H.room m) :
    Served j.p lib (Follows j (movedJob j new text room script table cap) w
      (w.start (entryRow new v) (rest.map Item.bytes) 0 spare) link v.setup.rows script rest cost m)
      s := by
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have deep := N.deep
  obtain ⟨same, frame, clear⟩ := Y.joined h E guard
  have grown := Y.spent.grown
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have thin : GoFrame j.p j.H w.a w.g (fun x => headless j.pl.vm w.I x ∨ entryRow new v x) s.mem
      s.mem := frame.fewer (fun x mem => mem.imp_left And.left) (guard.mono fun _ => .inl)
  have extra1 : j.extra (fun x => headless j.pl.vm w.I x ∨ entryRow new v x) s.mem :=
    j.steady _ _ _ _ extra fun x mem => ⟨.inl mem, same x mem⟩
  have user := (N.clear _ _ extra1).needs.slices.user
  have code := N.code _ _ extra1
  have kept : Kept j.p j.H turnLayout (w.a.sp - word 248) w.g (w.a.depth - 248)
      (fun x => headless j.pl.vm w.I x ∨ entryRow new v x) s.mem s.mem
      (stepSaved j.pl.vm (btcdAMD64ExecuteLoopBase + word 31) (outer m (w.a.sp - word 248))) 0
      s.mem :=
    ⟨thin.callee (k := 248) (by omega) (by change 312 ≤ _; omega) (by decide), .refl,
      Y.kept.holds, Y.kept.inside⟩
  refine Served.block (tail (S := fun _ => (script, text, room)) code.step code.tables user thin
    (by omega) kept (Y.board h E guard top index count) Y.run Y.self (by omega) (by decide)
    fun i le lt => by
      obtain rfl : i = j.pl.count := by omega
      exact count ▸ Y.stowed.entry) fun t T => ?_
  obtain ⟨own, later, -⟩ := Y.steady h E guard T.spent
  have wider {heap out : Memory} (last : GoSpent j.H w.a.sp (switchWords j.pl.vm) 0 heap out) :
      GoSpent j.H w.a.sp (v.setup.rows ++ (j.pl.vm + 288, 24) :: turnWords j.pl) 0 heap out :=
    (advance_turn (switch_advance last)).wider
      (fun _ mem => List.mem_append_right _ (.tail _ mem)) le_rfl
  have total := Y.spent.trans (wider T.spent)
  obtain ⟨stack, -, list⟩ := Y.stacked h E guard rows T.spent
  have primed {heap : Memory} (last : GoSpent j.H w.a.sp (switchWords j.pl.vm) 0 s.mem heap)
      (at_ : readLE heap (j.pl.vm + 152) 8 = word j.pl.count) (zeros) (token) :=
    Y.primed (spare := spare) h E guard extra rows count closed mode parsed (by omega) last at_
      zeros token (by have := grown.room; have := last.grown.room; omega)
  by_cases none : script = []
  · rw [show nextIndex (fun _ => (script, text, room)) j.pl.count (j.pl.count + 1) =
      j.pl.count + 1 from ite_eq_left ⟨Nat.lt_succ_self _, none⟩] at T
    obtain ⟨mid, writes, zero, token⟩ := rewound (vm := j.pl.vm) s.mem text script.length room
    have sub : ∀ r ∈ [(j.pl.vm + word 168, 8), (j.pl.vm + word 176, 88)],
        r ∈ switchWords j.pl.vm := List.forall_mem_cons.mpr ⟨.tail _ (.head _),
      List.forall_mem_singleton.mpr (.tail _ (.tail _ (.head _)))⟩
    obtain ⟨fore, return_⟩ := spent_changes own (writes.mono sub)
    have still (off : Nat) (value : Word) (free : off + 8 ≤ 168 ∨ 264 ≤ off ∧ off + 8 ≤ 440)
        (now : readLE s.mem (j.pl.vm + word off) 8 = value) :
        readLE mid (j.pl.vm + word off) 8 = value :=
      (writes.read (List.forall_mem_cons.mpr ⟨fields_apart (by omega) (by omega),
        List.forall_mem_singleton.mpr (fields_apart (by omega) (by omega))⟩)).trans now
    have at_ : readLE s.mem (j.pl.vm + word 152) 8 = word j.pl.count := by
      rw [← index]
      exact Y.stowed.fields (152, 8, word v.index) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    have start := primed fore (still 152 _ (by omega) at_)
      ⟨still 328 0 (by omega) (Y.stowed.fields (328, 8, 0) (by simp)),
        still 376 0 (by omega) (Y.stowed.fields (376, 8, 0) (by simp)), zero⟩ token
    have after : readLE t.mem (j.pl.vm + 136) 8 = word (j.pl.count + 1) := by
      rw [← count]
      exact list.2
    refine .done ⟨total, .inl ⟨none, mid, Y.spent.trans (wider fore), {
      run := T.run
      reply := ⟨T.reply.1.trans (ite_eq_right (Nat.lt_irrefl _)), T.reply.2⟩
      hold := T.holding hold
      primed := start
      free := .none
      spent := ⟨_, advance_turn (switch_advance (return_.trans T.spent))⟩
      index := ⟨_, _, T.index, after, le_rfl, by omega⟩
      held := ⟨stack.1, stack.2.1, stack.2.2.1, fun x mem => item_kept (stack.2.2.2 x mem)
        fun x mem => ⟨.inl mem.1, rfl⟩⟩ }⟩⟩
  rw [show nextIndex (fun _ => (script, text, room)) j.pl.count (j.pl.count + 1) = j.pl.count from
    ite_eq_right fun yes => none yes.2] at T
  have start := primed T.spent T.index T.zeros (T.token (Nat.lt_succ_self _))
  refine Served.block (recalls (j := movedJob j new text room script table cap)
    (N.loop _ _ start.extra) user start (by change 48 ≤ w.a.top; omega) (T.holding hold) T.stays
    T.run (T.reply.1.trans (ite_eq_left (Nat.lt_succ_self _))) T.reply.2) fun u ⟨call, mem⟩ =>
      .done ⟨by rw [mem]; exact total, .inr ⟨none, call, by rw [mem]; exact T.stays,
        by rw [mem]; exact T.holding hold, ?_⟩⟩
  rw [mem]
  exact {
    less := fun _ => And.left
    guard := guard.mono fun x mem => ⟨.inl mem.1, mem.2⟩
    header := start.header_owned
    extra := j.steady _ _ _ _ extra fun x mem =>
      ⟨⟨.inl mem.1, mem.2⟩, (later x (.inl mem.1)).trans (same x mem)⟩
    stack := ⟨rest, rfl, stack.1, stack.2.1, stack.2.2.1, fun x mem =>
      item_kept (stack.2.2.2 x mem) fun x mem => ⟨⟨.inl mem.1, mem.2⟩, rfl⟩⟩
    many := by simpa [Turn.start, Script.ExecState.initial] using many
    size := ⟨Y.stowed.size.2.1, few⟩
    fresh := ⟨rfl, rfl⟩ }

end BtcLean.Impl.ISA.X86.WitnessTurn
