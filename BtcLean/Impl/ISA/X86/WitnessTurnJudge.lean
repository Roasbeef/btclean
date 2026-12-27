import BtcLean.Impl.ISA.ScriptStackEngine
import BtcLean.Impl.ISA.X86.FinalCheck
import BtcLean.Impl.ISA.X86.LoopJudge
import BtcLean.Impl.ISA.X86.PayToHashFar
import BtcLean.Impl.ISA.X86.WitnessTurnBetween

/-!
  # Step checks the script with the witness program on x86-64

  At the end of the output script Step clears the altstack, counts the script
  and calls CheckErrorCondition.

  Checked claims:
  * `judges`: without a true item on the top of the stack the loop returns an error.
    Else Step goes on, and the engine still holds the witness program. The script is
    the output script, or it is the redeem script of a P2SH input.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTurn

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (Holds Owned)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.PayToHash (engineWrites movedWords)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {heap m : Memory} {link : Word}
  {d i cap count room : Nat} {s : State} {v : View} {p : Permissions} {H : GoHeap} {a : StackArea}
  {I : Word → Prop} {vm main g : Word} {start : Memory} {wit prog number : Word}
  {items its : List Item} {program : List UInt8} {E : Segwit.Fields}
  {mark : Word} {ex : List (Word × Nat)}

/-- The main stack of the engine as the object of a stack method. -/
theorem owned (e : PayToHash.Engine p H a I m vm main E) (write : Span p.writable vm 440)
    (lined : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0) : Owned p H a I (vm + 288) main 1003 m where
  fixed := ⟨e.source 288 8 (by decide), by
    rw [show vm + 288 + 16 = vm + word 304 by rw [BitVec.add_assoc]; rfl]
    exact e.source 304 8 (by decide)⟩
  write := write.field 288 24 (by decide)
  count := by
    rw [show vm + 288 + 8 = vm + word 296 by rw [BitVec.add_assoc]; rfl]
    exact e.part 296 8 (by decide)
  array := e.table
  apart := (e.apart.field 288 24 (by decide)).flip
  lined := ⟨by
    have := lined.1
    bv_omega, lined.2⟩
  small := by decide

/-- What CheckErrorCondition may change does not matter for what it reads. -/
theorem known_check (e : PayToHash.Engine p H a I m vm main (v.fields main))
    (f : GoFrame p H a g I start m) (top : 24 ≤ a.top) (index : v.index = v.count)
    (clean : v.flags.getLsbD 5 = false) (one : GoSpent H a.sp [(a.sp + word 8, 16)] 0 m heap) :
    FinalCheck.Behind vm heap ∧ FinalCheck.Rules p vm heap false false := by
  have read (off k : Nat) (x : Word) (mem : (off, k, x) ∈ v.fields main) (fits : off + k ≤ 440) :
      readLE heap (vm + word off) k = x := by
    have source := e.source off k fits
    refine (one.read source.2.1 fun r mem i lt => ?_).trans (e.holds _ mem)
    obtain rfl := List.mem_singleton.mp mem
    exact f.held.off_high (source.2.2.2 i lt) (by omega)
  refine ⟨?_, ?_, read 424 8 0 (by simp) (by decide), .inl rfl⟩
  · unfold FinalCheck.Behind
    have one : readLE heap (vm + 136) 8 = word v.count := read 136 8 _ (by simp) (by decide)
    have two : readLE heap (vm + 152) 8 = word v.index := read 152 8 _ (by simp) (by decide)
    rw [one, two, index]
  · have := read 0 4 v.flags (.head _) (by decide)
    rw [show vm + word 0 = vm from BitVec.add_zero _] at this
    rw [this]
    exact clean

/-- The check took the top item. The other items of the script are still on the main stack. -/
def Below (j : Job) (w : Turn) (v : View) (m : Memory) : Prop :=
  ∃ rest, w.st.stack.tail = rest.map Item.bytes ∧ v.items = rest.length ∧
    Stacked j.p w.I m (j.pl.vm + 296) j.pl.main 1003 rest

/-- The state of Step after the script passed the check. -/
def Passed (j : Job) (w : Turn) (ex : List (Word × Nat)) (number prog : Word) (i cap length : Nat)
    (s t : State) : Prop :=
  Runs (step + word 1095) (w.a.sp - word 248) w.g t ∧ t.regs 0 = 0 ∧
    ∃ v : View, (v.list = j.pl.table ∧ v.count = j.pl.count ∧ v.limit = cap) ∧
      (v.index = j.pl.count ∧ v.ordinal = 0 ∧ v.counted = 0) ∧
      (v.items ≤ 1000 ∧ Below j w v t.mem) ∧
      (v.data = prog ∧ v.length = length ∧ v.input = i ∧ v.size < 2 ^ 64 ∧ v.number = number) ∧
      PayToHash.Engine j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I t.mem
        j.pl.vm j.pl.main (v.fields j.pl.main) ∧
      Between j w (btcdAMD64ExecuteLoopBase + word 31) (outer s.mem (w.a.sp - word 248)) ex
        (2 * j.H.charge 24) s.mem t.mem

/-- From the end of the script to the return of CheckErrorCondition. -/
theorem judges (N : EndNeeds j lib d)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (h : Ready (j.under 256) w s.mem) (free : Extra j w ex s.mem) (top : 64 ≤ w.a.top)
    (closed : w.st.conditions = []) (before : Precedes j.pl.index j.pl.count mark)
    (marked : readLE s.mem (j.pl.vm + 82) 1 = mark)
    (V : InputSlice j.p j.pl.vm i wit count room w.I s.mem) (some' : prog ≠ 0)
    (P : Names j.pl.vm prog program.length number cap s.mem)
    (canonical : link.toNat < 2 ^ 47) (deep : 232 + d ≤ j.need ∧ 296 ≤ j.need)
    (rich : 2 * j.H.charge 24 ≤ w.spare)
    (run : Runs (btcdAMD64EngineStepBase + word 412) (w.a.sp - word 248) w.g s)
    (self : s.regs 0 = j.pl.vm)
    (keeps : Loop.Keeps (btcdAMD64ExecuteLoopBase + word 31) j.pl.vm w.a.sp s.mem)
    (hold : Holding link j.pl.vm w.a.sp s.mem) :
    Served j.p lib (fun t =>
      (¬TopTrue false w.st.stack ∧ Over j w link ex False s.mem t) ∨
      (TopTrue false w.st.stack ∧ Passed j w ex number prog i cap program.length s t)) s := by
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have held : PayToHash.Tail.Held turnLayout j.pl.vm (stepSaved j.pl.vm
      (btcdAMD64ExecuteLoopBase + word 31) (outer s.mem (w.a.sp - word 248))) := held_turn
  have enough : 2 * j.H.charge 24 ≤ j.H.room s.mem := by
    have : _ + w.spare ≤ j.H.room s.mem := h.enough
    omega
  have code := N.code _ _ h.extra
  have clear := N.clear _ _ h.extra
  have check := C _ _ h.extra
  have user := clear.needs.slices.user
  have e0 : Engine j.p w.I j.ctx j.pl s.mem := h.holds.engine
  refine (clears_alt clear h N.deep top closed (by omega) run self keeps).bind
    fun t ⟨run1, k1, spent1, none1⟩ => ?_
  change Served j.p lib _ t
  obtain ⟨its, K⟩ := programs h (N.version _ _ h.extra) marked V P N.base.2 N.rows top spent1 none1
  have wide1 : GoSpent j.H w.a.sp (advanceWords j.pl) (j.H.charge 24) s.mem t.mem :=
    spent1.wider (fun q mem => by
      simp only [altWords, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> simp [advanceWords]) le_rfl
  have same1 := (h.stretch (turn_spent (advance_turn wide1))).1
  have M0 : Between j w (btcdAMD64ExecuteLoopBase + word 31) (outer s.mem (w.a.sp - word 248)) ex
      (j.H.charge 24) s.mem t.mem :=
    ⟨h, free, k1, (advance_turn wide1).wider (fun _ => List.mem_append_right _) le_rfl, N.rows⟩
  refine Served.block (asks_check held_turn ⟨k1, .refl⟩ K.engine (fun _ mem => mem)
    code.step user (by omega) run1 before some')
    fun t2 ⟨m2, b2, e2, at2, r0, r3⟩ => ?_
  have inner : 8 + (w.a.depth - 256) ≤ w.a.depth - 248 := by omega
  have tall : 24 ≤ 8 + turnLayout.top := by decide
  have inside := e2.enter b2.kept at2 inner tall
  have hidden := at2.hidden b2.kept.frame (by omega)
  have wide2 := b2.widen (qs := engineWrites j.pl.vm j.pl.main)
    fun _ mem => List.mem_append_left _ mem
  have M1 := M0.went (wide2.widen fun _ => List.mem_append_right _)
  have enter := at2.enter b2.kept.frame check.code inner tall (by decide)
  have rows := ((b2.turn (b2.kept.entered at2 (by omega))).far (.owned K.engine.table)
    (PayToHash.moved_clear K.engine.apart.flip)).2
  have place : j.pl.vm + 288 + 8 = j.pl.vm + 296 := by rw [BitVec.add_assoc]; rfl
  have holds : Holds t2.mem (j.pl.vm + 288) j.pl.main 1003 its := {
    table := inside.holds (288, 8, j.pl.main) (by simp)
    count := by
      rw [place]
      exact inside.holds (296, 8, word its.length) (by simp [viewOf])
    limit := by
      rw [show j.pl.vm + 288 + 16 = j.pl.vm + 304 by rw [BitVec.add_assoc]; rfl]
      exact inside.holds (304, 8, word 1003) (by simp)
    rows := ScriptStack.rows_iff.mp (K.stack.2.2.1.kept fun off n fits =>
      rows off n (by have := K.few; omega))
    room := by have := K.few; omega }
  have room2 := M1.spent.grown.room
  have room3 := hidden.grown.room
  refine (FinalCheck.check_run (final := false) (clean := false) enter check (by omega) r0 r3
    e0.read (fun heap one => known_check inside enter.frame le_rfl rfl (flag_clear _) one)
    (owned inside e0.write ⟨e0.lined.1, e0.lined.2.1⟩) holds
    (fun x mem => item_kept (K.stack.2.2.2 x mem) fun x mem => ⟨mem, (same1 x mem).symm⟩)
    (by have := K.few; omega) (by omega)).bind fun u ⟨back, judged, effect⟩ => ?_
  change Served j.p lib _ u
  have ⟨effect, b3⟩ := wide2.rebase.settle at2 (by omega) effect (fun q mem => ?_) (fun q mem => ?_)
    (held.away (by decide)) (held.under (by decide))
  · have at_ := at2.back back
    let k := (readLE u.mem (j.pl.vm + 296) 8).toNat
    have value : readLE u.mem (j.pl.vm + 296) 8 = word k := by
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    let last : View := {viewOf j t.mem mark number prog i cap program.length its.length with
      ordinal := 0, counted := 0, index := j.pl.count, items := k}
    have e3 := e2.resized (n := 16) (F := last.fields j.pl.main) b2.kept
      (by simpa only [ScriptStack.ranges, place] using effect) value (held.under (by decide))
      rfl rfl
    have M2 := M1.went (b3.widen fun _ => List.mem_append_right _)
    rw [show j.H.charge 24 + 0 + (0 + j.H.charge 24) = 2 * j.H.charge 24 by omega] at M2
    rcases judged with ⟨yes, zero, _, left⟩ | ⟨no, bad⟩
    · rw [← K.eq] at yes
      have tail : k = its.tail.length := by
        have eq := left.count
        rw [place] at eq
        have := K.few
        dsimp only [k]
        rw [eq, word, BitVec.toNat_ofNat, List.length_tail]
        omega
      have small : k ≤ 1000 := by
        have := K.few
        rw [tail, List.length_tail]
        omega
      have same2 := M2.steady.1
      have rest : Below j w last u.mem := ⟨its.tail, by rw [K.eq, List.map_tail], tail,
        left.stacked place.symm fun y mem =>
          item_kept (K.stack.2.2.2 y (List.mem_of_mem_tail mem)) fun x mem =>
            ⟨mem, (same2 x mem).trans (same1 x mem).symm⟩⟩
      exact .done (.inr ⟨yes, at_, zero, last, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨small, rest⟩,
        ⟨rfl, rfl, rfl, BitVec.isLt _, rfl⟩, e3, M2⟩)
    · rw [← K.eq] at no
      exact (M2.breaks N.toTurnCode top canonical hold (.inl rfl) at_ bad).mono
        fun t broke => .inl ⟨no, broke⟩
  · simp only [ScriptStack.ranges, place, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨(j.pl.vm + 296, 8), by simp, .refl _⟩
    exact ⟨(j.pl.main, 24 * 1003), by simp, .refl _⟩
  simp only [ScriptStack.ranges, place, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact e2.part 296 8 (by decide)
  exact e2.table

end BtcLean.Impl.ISA.X86.WitnessTurn
