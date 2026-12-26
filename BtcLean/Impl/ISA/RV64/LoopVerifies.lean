import BtcLean.Impl.ISA.LoopWitnessInput
import BtcLean.Impl.ISA.RV64.LoopPassed
import BtcLean.Impl.ISA.RV64.LoopVerified
import BtcLean.Impl.ISA.RV64.LoopVerifyNeeds
import BtcLean.Impl.ISA.RV64.WitnessStartRuns

/-!
  # Step calls verifyWitnessProgram on RV64

  Checked claims:
  * The state of Step meets the premises of the call.
  * The function returns an error if the program starts no script on this witness. Else
    it returns nil, and the engine is ready for the witness script.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground home)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64.WitnessStart (Ask Asked Seated StartCode)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link back prog wit : Word}
  {program : List UInt8} {items : List Item} {rs : List (Word × Nat)}
  {i n k room cap cost e depth fee turn copy : Nat}

/-- The places and the values of the call. -/
def verifyAsk (j : Job) (w : Turn) (heap : Memory) (prog : Word) (program : List UInt8)
    (wit : Word) (items : List Item) (room cap : Nat) : Ask where
  G := ground j ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩ heap
  f := w.a.sp - word 640
  d := w.a.depth - 640
  link := btcdRV64EngineStepBase + word 768
  prog := prog
  program := program
  wit := wit
  items := items
  total := items.length
  room := room
  table := j.pl.table
  count := j.pl.count
  capacity := cap

/-- The stack area of the call is below the frame of Step. -/
theorem verify_area (deep : 640 ≤ w.a.depth) :
    (⟨w.a.sp - word 640 + word 384, 384 + (w.a.depth - 640), 48⟩ : StackArea) =
      w.a.callee 256 (w.a.depth - 256) 48 := by
  have : w.a.sp - word 640 + word 384 = w.a.sp - word 256 := by
    rw [word, word, word]
    bv_omega
  rw [this, show 384 + (w.a.depth - 640) = w.a.depth - 256 by omega]
  rfl

/-- The fields for the witness program have not changed. -/
theorem Passing.programs (h : Passing j w back link n rs cost m heap) {size : Nat}
    (P : Programs j.pl.vm prog size m) : Programs j.pl.vm prog size heap := by
  have small := (h.ready.holds.engine.read.field 384 48 (by decide)).1
  have at_ (o : Nat) (fits : o + 8 ≤ 48) :
      readLE heap (j.pl.vm + 384 + word o) 8 = readLE m (j.pl.vm + 384 + word o) 8 :=
    read_part h.fields small fits
  have one := at_ 0 (by decide)
  have two := at_ 8 (by decide)
  have three := at_ 16 (by decide)
  rw [show j.pl.vm + 384 + word 0 = j.pl.vm + 384 from BitVec.add_zero _] at one
  rw [show j.pl.vm + 384 + word 8 = j.pl.vm + 392 from BitVec.add_assoc _ _ _] at two
  rw [show j.pl.vm + 384 + word 16 = j.pl.vm + 400 from BitVec.add_assoc _ _ _] at three
  exact ⟨two.trans P.1, three.trans P.2.1, one.trans P.2.2⟩

/-- The free row is one range at most. -/
theorem spareRows_pair {pl : Place} : (spareRows pl cap).Pairwise Apart := by
  unfold spareRows
  split
  · exact List.pairwise_singleton _ _
  · exact .nil

/-- What the call finds in the engine for every kind of program. -/
theorem Passing.seated (h : Passing j w back link n rs cost m heap) (S : Spare j w cap m)
    (listed : ∀ x, Hits (j.pl.vm + 128, 24) x → heap x = m x)
    (N : VerifyNeeds j lib e depth fee turn copy)
    (V : WitnessHeld j.p j.pl.vm i prog program wit items room w.I heap)
    (count : readLE heap (j.pl.vm + 296) 8 = word k) (few : k ≤ 1000) (top : 48 ≤ w.a.top) :
    Seated (verifyAsk j w heap prog program wit items room cap) lib e depth fee := by
  have deep : j.need + 256 ≤ w.a.depth := h.ready.area.1
  have need := N.deep
  have E : Engine j.p w.I j.ctx j.pl m := h.ready.holds.engine
  have area := verify_area (w := w) (by omega)
  have down {o : Word} {l : Nat} (own : GoOwned j.p j.H w.a w.I o l m) :
      GoOwned j.p j.H (w.a.callee 256 (w.a.depth - 256) 48) w.I o l heap :=
    (own.after h.spent.grown).callee h.frames.frame (by omega) (by omega)
  have still := h.ready.holds.still
  have clear := h.ready.holds.clear
  have small := E.read.1
  have head := h.ready.late_own _ (.head _)
  have first : (j.pl.vm + 128, 40) ∈ stillWords j.pl.vm := .head _
  have last : (j.pl.vm + 384, 32) ∈ stillWords j.pl.vm := .tail _ (.tail _ (.head _))
  have depth_ : (j.pl.vm + 296, 8) ∈ cells j.pl w.conds w.room j.ctx.sigVersion :=
    List.mem_of_getElem? (i := 1) rfl
  have main_ : (j.pl.main, 24 * j.pl.rows) ∈ cells j.pl w.conds w.room j.ctx.sigVersion :=
    List.mem_of_getElem? (i := 5) rfl
  have part : Part (j.pl.vm + 128, 24) (j.pl.vm + 128, 40) := Part.head (by decide)
  have others {r : Word × Nat} (mem : r ∈ home (ground j ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I,
      w.conds, w.room⟩ heap)) : r = (j.pl.vm + 296, 8) ∨ r = (j.pl.main, 24 * j.pl.rows) := by
    simpa [home, ground] using mem
  exact {
    code := fun J m' same => by
      refine N.code ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, fun x => w.I x ∨ J x, w.conds, w.room⟩ m' ?_
      exact j.steady _ _ _ _ h.extra fun x mem => ⟨.inl mem, same x mem⟩
    stage := by
      change Handler.Stage _ ⟨w.a.sp - word 640 + word 384, 384 + (w.a.depth - 640), 48⟩ _
      rw [area]
      exact h.stage.callee (by omega) (by omega) rfl
    deep := by
      change 328 ≤ w.a.depth - 640 ∧ e + 144 ≤ w.a.depth - 640 ∧ depth ≤ w.a.depth - 640
      omega
    engine := E.write
    witness := V.witness
    few := V.small
    before := ⟨k, few, count⟩
    list := by
      have at_ (o : Nat) (fits : o + 8 ≤ 24) :
          readLE heap (j.pl.vm + 128 + word o) 8 = readLE m (j.pl.vm + 128 + word o) 8 :=
        read_part listed (E.read.field 128 24 (by decide)).1 fits
      have zero : j.pl.vm + 128 + word 0 = j.pl.vm + 128 := BitVec.add_zero _
      have one := at_ 0 (by decide)
      rw [zero] at one
      refine ⟨⟨?_, (at_ 8 (by decide)).trans ?_, (at_ 16 (by decide)).trans ?_⟩, S.table⟩
      · exact (congrArg (readLE heap · 8) zero).trans (one.trans E.scripts.1)
      · rw [BitVec.add_assoc]
        exact E.scripts.2
      · rw [BitVec.add_assoc]
        exact S.header
    records := S.records
    space := S.space
    mine := fun r mem => by
      change GoOwned _ _ ⟨w.a.sp - word 640 + word 384, 384 + (w.a.depth - 640), 48⟩ _ _ _ _
      rw [area]
      rcases List.mem_append.mp mem with mem | mem
      · exact down (S.extra r mem).1
      · obtain rfl := List.mem_singleton.mp mem
        exact down head
    apart := by
      refine ⟨List.pairwise_append.mpr ⟨spareRows_pair, List.pairwise_singleton _ _,
        fun r one q two => ?_⟩, fun r mem x hit q two => Nat.le_of_not_lt fun other => ?_⟩
      · obtain rfl := List.mem_singleton.mp two
        exact ((S.extra r one).2 _ (.inl first)).mono_right part
      · have there : q ∈ cells j.pl w.conds w.room j.ctx.sigVersion := by
          rcases others two with rfl | rfl <;> assumption
        rcases List.mem_append.mp mem with mem | mem
        · exact (S.extra r mem).2 q (.inr there) x hit other
        · obtain rfl := List.mem_singleton.mp mem
          exact clear _ first q there x (part x hit) other }

/-- The premises of the call. -/
theorem Passing.asked (h : Passing j w back link n rs cost m heap) (S : Spare j w cap m)
    (listed : ∀ x, Hits (j.pl.vm + 128, 24) x → heap x = m x)
    (N : VerifyNeeds j lib e depth fee turn copy)
    (V : WitnessHeld j.p j.pl.vm i prog program wit items room w.I heap)
    (P : Programs j.pl.vm prog program.length m) (version : readLE heap (j.pl.vm + 80) 2 = 0)
    (count : readLE heap (j.pl.vm + 296) 8 = word k) (few : k ≤ 1000) (top : 48 ≤ w.a.top)
    (rich : verifyPrice j.H turn copy ≤ j.H.room heap) :
    Asked (verifyAsk j w heap prog program wit items room cap) lib e depth fee turn copy := by
  have deep : j.need + 256 ≤ w.a.depth := h.ready.area.1
  have need := N.deep
  have E : Engine j.p w.I j.ctx j.pl m := h.ready.holds.engine
  have area := verify_area (w := w) (by omega)
  have down {o : Word} {l : Nat} (own : GoOwned j.p j.H w.a w.I o l m) :
      GoOwned j.p j.H (w.a.callee 256 (w.a.depth - 256) 48) w.I o l heap :=
    (own.after h.spent.grown).callee h.frames.frame (by omega) (by omega)
  have still := h.ready.holds.still
  have clear := h.ready.holds.clear
  have small := E.read.1
  have head := h.ready.late_own _ (.head _)
  have first : (j.pl.vm + 128, 40) ∈ stillWords j.pl.vm := .head _
  have last : (j.pl.vm + 384, 32) ∈ stillWords j.pl.vm := .tail _ (.tail _ (.head _))
  have depth_ : (j.pl.vm + 296, 8) ∈ cells j.pl w.conds w.room j.ctx.sigVersion :=
    List.mem_of_getElem? (i := 1) rfl
  have main_ : (j.pl.main, 24 * j.pl.rows) ∈ cells j.pl w.conds w.room j.ctx.sigVersion :=
    List.mem_of_getElem? (i := 5) rfl
  have part : Part (j.pl.vm + 128, 24) (j.pl.vm + 128, 40) := Part.head (by decide)
  have others {r : Word × Nat} (mem : r ∈ home (ground j ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I,
      w.conds, w.room⟩ heap)) : r = (j.pl.vm + 296, 8) ∨ r = (j.pl.main, 24 * j.pl.rows) := by
    simpa [home, ground] using mem
  exact {
    toSeated := h.seated S listed N V count few top
    even := by
      change btcdRV64EngineStepBase + word 768 &&& ~~~1 = btcdRV64EngineStepBase + word 768
      decide
    known := by
      have := h.programs P
      exact ⟨E.read, E.lined.1, this.1, V.some.1, this.2⟩
    fields := by
      change GoOwned _ _ ⟨w.a.sp - word 640 + word 384, 384 + (w.a.depth - 640), 48⟩ _ _ _ _ ∧ _
      rw [area]
      refine ⟨down (still _ last), fun r mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · rcases List.mem_append.mp mem with mem | mem
        · exact (S.extra r mem).2 _ (.inl last)
        · obtain rfl := List.mem_singleton.mp mem
          exact field_apart small 128 24 384 32 (by decide) (by decide)
      · rcases others mem with rfl | rfl
        · exact field_apart small 296 8 384 32 (by decide) (by decide)
        · exact (clear _ last _ main_).symm
    version := ⟨(E.fixed (j.pl.vm, 128) (.head _)).field 80 2 (show 80 + 2 ≤ 128 by decide),
      version⟩
    program := V.bytes
    short := V.some.2
    cached := N.cached
    turns := N.turns
    copies := N.copies
    rich := rich
    total := rfl }

/-- The changes of the call are changes of Step. -/
theorem Passing.leaves {price : Nat} {t : State}
    (h : Passing j w back link n (turnWords j.pl) cost m heap) (S : Spare j w cap m)
    (deep : 640 ≤ w.a.depth)
    (L : WitnessStart.Leaving (verifyAsk j w heap prog program wit items room cap).G
      (w.a.sp - word 640) (verifyAsk j w heap prog program wit items room cap).rs price
      (btcdRV64EngineStepBase + word 768) t) :
    t.pc = btcdRV64EngineStepBase + word 768 ∧ t.regs 2 = w.a.sp - word 256 ∧
      t.regs 27 = w.g ∧ Passing j w back link n (spareRows j.pl cap ++ turnWords j.pl)
        (cost + price) m t.mem := by
  have at_ : w.a.sp - word 640 + word 384 = w.a.sp - word 256 :=
    congrArg StackArea.sp (verify_area (w := w) deep)
  have up : w.a.sp - word 640 + word 392 = w.a.sp - word 256 + word 8 := by
    rw [← at_, BitVec.add_assoc]
    rfl
  obtain ⟨pc, sp, g, spent⟩ := L
  rw [at_, up] at spent
  have wide : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) ::
      (spareRows j.pl cap ++ lateWords j.pl)) price heap t.mem :=
    GoSpent.mono spent fun q mem => by
      have zero (x : Word) : x = x + word 0 := (BitVec.add_zero x).symm
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, .head _, 0, zero _, show 0 + 32 ≤ 40 by decide⟩
      refine ⟨q, .tail _ ?_, 0, zero _, by omega⟩
      rcases List.mem_append.mp mem with mem | mem
      · rcases List.mem_append.mp mem with mem | mem
        · exact List.mem_append_left _ mem
        · exact List.mem_append_right _ (List.mem_singleton.mp mem ▸ .head _)
      · exact List.mem_append_right _ (.tail _ mem)
  have done := h.called S.extra wide fun _ => id
  exact ⟨pc, sp.trans at_, g, { done with spent := late_spread done.spent }⟩

/-- After an answer without an error the engine is ready for the script. -/
theorem Passing.started {total price size : Nat} {K : Word → Prop} {script : List UInt8}
    {arr text : Word} {capacity : Nat} {rest : List Item} {t : State}
    (h : Passing j w back link n (turnWords j.pl) cost m heap) (S : Spare j w cap m)
    (deep : 640 ≤ w.a.depth)
    (S' : WitnessStart.Started
      { verifyAsk j w heap prog program wit items room cap with total := total } K price script arr
      capacity text size rest t) :
    t.pc = btcdRV64EngineStepBase + word 768 ∧ t.regs 2 = w.a.sp - word 256 ∧
      t.regs 27 = w.g ∧ t.regs 10 = 0 ∧ ∃ J,
        (∀ x, J x → ¬j.H.live heap x ∨ ∃ q ∈ spareRows j.pl cap, Hits q x) ∧
          Verified j w back link n cap (cost + price) J arr text size script rest m t.mem := by
  obtain ⟨pc, sp, g, done⟩ := h.leaves (prog := prog) (program := program) (wit := wit)
    (items := items)
    (room := room) S deep S'.leaves
  obtain ⟨_, nil, _, fresh, live, L, main⟩ := S'
  refine ⟨pc, sp, g, nil, fun x => K x ∧ ¬Hits (j.pl.vm + 128, 24) x,
    fun x ⟨new, away⟩ => (fresh x new).imp_right fun ⟨q, one, hit⟩ => ?_,
    done, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (List.mem_append.mp one).elim (fun one => ⟨q, one, hit⟩) fun one => ?_
    obtain rfl := List.mem_singleton.mp one
    exact absurd hit away
  · obtain ⟨one, two, _⟩ := L.header
    exact ⟨(congrArg (readLE t.mem · 8) (BitVec.add_zero (j.pl.vm + 128))).symm.trans one,
      (congrArg (readLE t.mem · 8) (BitVec.add_assoc j.pl.vm 128 8)).symm.trans two⟩
  · obtain ⟨lined, ⟨rec, words⟩, fits, code, bytes⟩ := L.entry
    refine ⟨lined, ⟨⟨rec.1, fun i lt => ⟨(rec.2 i lt).1, (rec.2 i lt).2.imp_right fun new =>
      ⟨new, ?_⟩⟩⟩, words⟩, fits, ⟨code.1, fun i lt => ⟨(code.2 i lt).1,
      (code.2 i lt).2.imp_right fun new => ⟨new, ?_⟩⟩⟩, bytes⟩
    · have away := L.away.1 (24 * j.pl.count + i)
        (show _ < 24 * (j.pl.count + 1) by omega) _ (.head _)
      rw [word, BitVec.ofNat_add, ← BitVec.add_assoc] at away
      exact Nat.not_lt.mpr away
    · exact Nat.not_lt.mpr (L.away.2 i lt _ (.head _))
  · exact ⟨main.1, (main.2.1.trans (by decide)).trans h.ready.holds.engine.wide.1, main.2.2⟩
  · exact main.2.1
  · rintro x ⟨new, away⟩
    rcases fresh x new with free | ⟨q, one, hit⟩
    · have used := h.frames.frame.used
      exact ⟨used.free_off h.frames.frame.held free, GoHeap.fresh_safe used.whole free
        (live x new)⟩
    · rcases List.mem_append.mp one with one | one
      · obtain ⟨i, lt, rfl⟩ := hit.offset
        have own := (S.extra q one).1.after done.spent.grown
        exact ⟨own.off.2 i lt, own.safe.2 i lt⟩
      · obtain rfl := List.mem_singleton.mp one
        exact absurd hit away
  · rintro x ⟨new, away⟩ q mem inside
    rcases fresh x new with free | ⟨p, one, hit⟩
    · exact h.ready.fresh_clear (j := j.under 256) (fun was => free (h.spent.grown.live x was))
        mem inside
    · rcases List.mem_append.mp one with one | one
      · exact (S.extra p one).2 q mem x hit inside
      · obtain rfl := List.mem_singleton.mp one
        exact absurd hit away

/-- The call of verifyWitnessProgram. -/
theorem Passing.verifies {r : Nat → Word}
    (h : Passing j w back link n (turnWords j.pl) cost m heap) (S : Spare j w cap m)
    (listed : ∀ x, Hits (j.pl.vm + 128, 24) x → heap x = m x)
    (N : VerifyNeeds j lib e depth fee turn copy)
    (V : WitnessInput j.p j.pl.vm i prog program wit items room w.I heap)
    (P : Programs j.pl.vm prog program.length m) (version : readLE heap (j.pl.vm + 80) 2 = 0)
    (count : readLE heap (j.pl.vm + 296) 8 = word k) (few : k ≤ 1000) (top : 48 ≤ w.a.top)
    (rich : verifyPrice j.H turn copy ≤ j.H.room heap)
    (ret : r 1 = btcdRV64EngineStepBase + word 768) (stack : r 2 = w.a.sp - word 256)
    (thread : r 27 = w.g) (args : r 10 = j.pl.vm ∧ r 11 = wit ∧ r 12 = word items.length ∧
      r 13 = word room) :
    Served j.p lib (fun t => t.pc = btcdRV64EngineStepBase + word 768 ∧
      t.regs 2 = w.a.sp - word 256 ∧ t.regs 27 = w.g ∧
      ((t.regs 10 ≠ 0 ∧
        (∀ script stack, ¬Starts program (items.map Item.bytes).reverse script stack) ∧
        Passing j w back link n (spareRows j.pl cap ++ turnWords j.pl)
          (cost + verifyPrice j.H turn copy) m t.mem) ∨
      (t.regs 10 = 0 ∧ ∃ J arr text size script rest,
        Starts program (items.map Item.bytes).reverse script (rest.map Item.bytes) ∧
        Verified j w back link n cap (cost + verifyPrice j.H turn copy) J arr text size script
          rest m t.mem)))
      ⟨btcdRV64VerifyWitnessProgramBase, r, heap⟩ := by
  have deep : j.need + 256 ≤ w.a.depth := h.ready.area.1
  have need := N.deep
  have at_ : w.a.sp - word 640 + word 384 = w.a.sp - word 256 :=
    congrArg StackArea.sp (verify_area (w := w) (by omega))
  have few1 := V.few
  have A := h.asked S listed N V.toWitnessHeld P version count few top rich
  refine (A.runs few1 ret (stack.trans at_.symm) thread args).mono fun t out => ?_
  rcases out with ⟨some, L, none⟩ | ⟨K, script, arr, capacity, text, size, rest, opens, S'⟩
  · obtain ⟨pc, sp, g, done⟩ := h.leaves S (by omega) L
    exact ⟨pc, sp, g, .inl ⟨some, none, done⟩⟩
  obtain ⟨pc, sp, g, nil, J, _, V'⟩ := h.started S (by omega) S'
  exact ⟨pc, sp, g, .inr ⟨nil, J, arr, text, size, script, rest, opens, V'⟩⟩

end BtcLean.Impl.ISA.RV64.Loop
