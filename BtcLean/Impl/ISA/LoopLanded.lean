import BtcLean.Impl.ISA.LoopFetch
import BtcLean.Impl.ISA.LoopNested
import BtcLean.Impl.ISA.LoopWent

/-!
  # From the return of executeOpcode to the next opcode

  After executeOpcode returned nil, Step checks the size of the two stacks and
  counts the opcode. This module does not depend on the architecture.

  Checked claims:
  * The changes of executeOpcode are changes of Step.
  * The frame of Step above the argument slots of executeOpcode is as before.
  * After the size check and the store of the opcode index, the memory is ready
    for the next opcode, with the state of the reference after one step.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ExecState ScriptError Token)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g err : Word} {I : Word → Prop}
  {rs : List (Word × Nat)} {cost k : Nat} {m mid heap out : Memory} {j : Job} {w : Turn}
  {t : Token} {rest : List UInt8} {res : Except ScriptError ExecState} {new : ExecState}

/-- The changes of a function whose frame base lies `k` bytes lower, as the
caller sees them. The argument slots belong to the frame of the caller. -/
theorem spent_up (f : GoFrame p H a g I m m) (size : 48 ≤ k) (deep : k ≤ a.depth)
    (h : GoSpent H (a.sp - word k) (slots (a.sp - word k) :: rs) cost m heap) :
    GoSpent H a.sp rs cost m heap := by
  have floor := f.held.deep
  have base : (a.sp - word k).toNat = a.sp.toNat - k := StackArea.below_nat (by omega)
  refine ⟨h.grown, fun x safe away => h.kept x (safe.deeper (by rw [base]; omega)) fun r mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · have := x.isLt
    have := a.sp.isLt
    change 40 ≤ (x - (a.sp - word k + word 8)).toNat
    rw [BitVec.toNat_sub, BitVec.toNat_add, base, word, BitVec.toNat_ofNat]
    rcases safe.high with low | high <;> omega
  · exact away r mem

/-- The words of the caller's frame above these argument slots. The ranges `rs`
lie outside of the stack. -/
theorem spent_frame (f : GoFrame p H a g I m m) (size : 48 ≤ k) (deep : k ≤ a.depth)
    (h : GoSpent H (a.sp - word k) (slots (a.sp - word k) :: rs) cost m heap)
    (clear : ∀ x, ¬a.Off x → Outside rs x) {off n : Nat} (low : 48 ≤ off)
    (high : off + n ≤ k + a.top) :
    readLE heap (a.sp - word k + word off) n = readLE m (a.sp - word k + word off) n := by
  have floor := f.held.deep
  have base : (a.sp - word k).toNat = a.sp.toNat - k := StackArea.below_nat (by omega)
  have area : Span (H.Safe (a.sp - word k) m) (a.sp - word k) (k + a.top) :=
    (f.used.callee f.held (d := 0) (n := k + a.top) deep le_rfl).area
  refine h.read (area.field off n high) fun r mem i lt => ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · have := area.1
    change 40 ≤ (a.sp - word k + word off + BitVec.ofNat 64 i - (a.sp - word k + word 8)).toNat
    rw [word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · refine clear _ ?_ r mem
    have := area.1
    unfold StackArea.Off
    rw [BitVec.toNat_sub, StackArea.below_nat (by omega), BitVec.toNat_add, BitVec.toNat_add,
      base, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-- The stores of Step are stores to the words of the loop. -/
theorem outside_loop {vm x : Word} {sp : Word} (away : Outside (loopWords sp vm ++ rs) x) :
    Outside (stepWords sp vm) x ∧ Outside rs x := by
  refine ⟨?_, fun r mem => away r (List.mem_append_right _ mem)⟩
  have own (r : Word × Nat) (mem : r ∈ loopWords sp vm) := away r (List.mem_append_left _ mem)
  intro r mem
  simp only [stepWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact own _ (.head _)
  · refine Nat.le_of_not_lt fun hit => ?_
    exact absurd (index_hits hit) (Nat.not_lt.mpr (own (vm + 128, 40) (.tail _ (.head _))))
  · exact own _ (.tail _ (.tail _ (.head _)))

/-- The state that a function leaves, as its caller sees it. -/
theorem Holds.raised {b : StackArea} {ctx : Script.Context} {pl : Place} {conds conds' : Word}
    {room room' : Nat} {st : ExecState} {J : Word → Prop}
    (h : Holds p H a I ctx pl conds room st m) (f : GoFrame p H a g I m m)
    (grown : H.Grown cost m heap) (fresh : ∀ x, J x → H.live heap x ∧ ¬H.live m x)
    (place : (conds' = conds ∧ room' = room) ∨ ∀ i < 8 * room', ¬H.live m (conds' + word i))
    (done : Holds p H b (fun x => I x ∨ J x) ctx pl conds' room' new heap) :
    Holds p H a (fun x => I x ∨ J x) ctx pl conds' room' new heap := by
  refine done.seen (fun r mem => ?_)
    fun r mem => owned_joined (h.still r mem) grown fun x new => (fresh x new).2
  by_cases mine : r ∈ cells pl conds room ctx.sigVersion
  · exact owned_joined (h.owned r mine) grown fun x new => (fresh x new).2
  obtain rfl := (cells_moved mem).resolve_right mine
  have free := place.resolve_left fun ⟨eq, eq'⟩ => mine (by
    rw [eq, eq']
    simp [cells])
  have own := done.owned _ mem
  exact { GoOwned.fresh f own.read own.write free fun i lt => (own.safe.2 i lt).live with
    apart := own.apart }

/-- What Step finds after executeOpcode returned nil. -/
structure Landed (j : Job) (w : Turn) (next : Nat) (new : ExecState) (J : Word → Prop)
    (conds : Word) (room : Nat) (m out : Memory) : Prop where
  /-- The changes since the entry of Step. -/
  went : Went j w (w.after next new J conds room) j.fee m out
  /-- The stack area, the goroutine and the inputs. -/
  frame : GoFrame j.p j.H w.a w.g (fun x => w.I x ∨ J x) out out
  /-- The memory holds the new state of the rule. -/
  holds : Holds j.p j.H w.a (fun x => w.I x ∨ J x) j.ctx j.pl conds room new out
  /-- The inputs have their old values. -/
  same : ∀ x, w.I x → out x = m x
  /-- The words of the current script have their old values. -/
  script : ∀ r ∈ scriptWords j.pl.vm, ∀ x, Hits r x → out x = m x
  /-- The tokenizer is behind the opcode. -/
  token : TokenAt j.pl.vm j.pl.text j.ctx.script.length j.pl.cap next out ∧
    readLE out (j.pl.vm + 208) 4 = word w.st.opcodePosition

/-- The tokenizer of an unchanged record. -/
theorem TokenAt.kept {vm text : Word} {size cap pos : Nat} (h : TokenAt vm text size cap pos m)
    (same : ∀ x, Hits (vm + 176, 112) x → heap x = m x)
    (fits : (vm + 176).toNat + 112 ≤ 2 ^ 64) :
    TokenAt vm text size cap pos heap ∧
      readLE heap (vm + 208) 4 = readLE m (vm + 208) 4 := by
  have field (off n : Nat) (inner : off + n ≤ 112) :
      readLE heap (vm + BitVec.ofNat 64 (176 + off)) n =
        readLE m (vm + BitVec.ofNat 64 (176 + off)) n := by
    have := read_part same fits inner
    rwa [show vm + 176 + word off = vm + BitVec.ofNat 64 (176 + off) by
      rw [BitVec.add_assoc, word, BitVec.ofNat_add]; rfl] at this
  exact ⟨⟨(field 0 8 (by decide)).trans h.1, (field 8 8 (by decide)).trans h.2.1,
    (field 16 8 (by decide)).trans h.2.2.1, (field 28 4 (by decide)).trans h.2.2.2.1,
    (field 72 8 (by decide)).trans h.2.2.2.2⟩, field 32 4 (by decide)⟩

/-- executeOpcode returned nil. -/
theorem After.landed (h : Ready (j.under k) w m) (large : 48 ≤ k)
    (first : GoSpent j.H w.a.sp (stepWords w.a.sp j.pl.vm) 0 m mid)
    (there : Fetched j (w.fetched j k t) mid)
    (token : TokenAt j.pl.vm j.pl.text j.ctx.script.length j.pl.cap (w.pos + t.byteSize) mid)
    (done : After j (w.fetched j k t) mid (.ok new) err out) :
    err = 0 ∧ ∃ J conds room, Landed j w (w.pos + t.byteSize) new J conds room m out := by
  have deep : j.need + k ≤ w.a.depth := h.area.1
  have top : 16 ≤ w.a.top := h.area.2
  obtain ⟨same, script, frame, holds⟩ := h.holds.between h.frame top first
  obtain ⟨spent, nil, J, conds, room, fresh, place, landed⟩ := done
  have up : GoSpent j.H w.a.sp (cells j.pl w.conds w.room j.ctx.sigVersion) j.fee mid out :=
    spent_up frame large (by omega) spent
  have quiet := there.holds.quiet there.frame there.area.2.ge spent
  have spare : ∀ x, w.I x → Outside (cells j.pl w.conds w.room j.ctx.sigVersion) x :=
    fun x mem r one => (holds.owned r one).apart x mem
  have kept : ∀ x, w.I x → out x = mid x := fun x mem =>
    up.kept x (frame.safe x mem) (spare x mem)
  have live {x : Word} (used : j.H.live m x) : j.H.live mid x := first.grown.live x used
  refine ⟨nil, J, conds, room, ?_, ?_, holds.raised frame up.grown fresh place landed,
    fun x mem => (kept x mem).trans (same x mem),
    fun r mem x hit => (script_still quiet r mem x hit).trans (script r mem x hit), ?_⟩
  · refine ⟨⟨?_, fun x safe away => ?_⟩, ⟨rfl, rfl, rfl⟩, fun x => ?_, ?_⟩
    · have := first.grown.trans up.grown
      rwa [Nat.zero_add] at this
    · obtain ⟨one, two⟩ := outside_loop away
      exact (up.kept x (safe.grown first.grown) two).trans (first.kept x safe one)
    · refine ⟨fun mem => mem.imp_right fun new => ⟨.inr new, fun used => ?_⟩,
        fun mem => mem.elim .inl And.left⟩
      exact (fresh x new).2 (live used)
    · exact place.imp_right fun free i lt used => free i lt (live used)
  · exact (up.frame frame spare).rebase.protect
      (fun x new => frame.used.free_off frame.held (fresh x new).2)
      fun x new => GoHeap.fresh_safe frame.used.whole (fresh x new).2 (fresh x new).1
  · have own := holds.steps.2
    obtain ⟨one, two⟩ := token.kept (quiet (j.pl.vm + 176, 112) (by simp [stillWords])) own.read.1
    exact ⟨one, two.trans there.position.1⟩

end BtcLean.Impl.ISA.Loop
