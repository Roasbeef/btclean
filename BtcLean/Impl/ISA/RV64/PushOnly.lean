import BtcLean.Impl.ISA.RV64.PushOnlyBranch
import BtcLean.Impl.ISA.Spend.PushOnly

/-!
  # Linked RV64 push-only verdicts

  The constructor asks whether every unlocking opcode is at most
  OP_16. Each successful Next call advances by a whole token. The
  payload bytes never enter the opcode comparison.

  Checked claims:
  * With the write barrier disabled and adequate stack space, the
    linked helper returns the independent push-only bit for any
    complete script. It preserves the script and external reads.
  * With arbitrary bytes, execution returns directly or reaches
    the first failed Next call with its exact cursor and receiver.
  * A true push-only predicate supplies the complete parse.
-/

namespace BtcLean.Impl.ISA.RV64.PushOnly

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.Scan
  (Returned savedAfter initMemory initial_input framed saved_caller Clear)
open BtcLean.Script

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp ra g data : Word} {bytes : List UInt8} {cap : Nat}

private theorem keepIncoming {args : Nat → Word} {heap out : Memory}
    (stack : args 2 = sp) (tok : args 10 = sp + 16)
    (atEntry : readLE heap (sp + 104) 8 = readLE m (sp + 104) 8)
    (kept : Next.Preserves args heap out) :
    readLE out (sp + 104) 8 = readLE m (sp + 104) 8 := by
  unfold Next.Preserves at kept
  rw [stack, tok] at kept
  have addr : Next.frame sp + 112 = sp + 8 := by
    rw [Next.frame, BitVec.add_assoc]
    rfl
  refine (kept _ _ (DisjointRead.atOffsets _ (by decide)) ?_ ?_).trans atEntry
  · exact (Parse.below sp).field 104 8 (by decide)
  · rw [addr]
    exact DisjointRead.atOffsets _ (by decide)

/-- Entry to the linked Next call on the first unparseable token,
with both caller words and the input slice intact. -/
def AtFailure (sp ra g data : Word) (bytes : List UInt8) (cap : Nat) (m : Memory)
    (t : State) : Prop :=
  t.pc = btcdRV64NextBase ∧ t.regs 1 = btcdRV64PushOnlyBase + 112 ∧
  t.regs 2 = sp ∧ t.regs 10 = sp + 16 ∧ t.regs 27 = g ∧
  Framed m t.mem (Next.frame sp) 224 ∧ readLE t.mem sp 8 = ra ∧
  readLE t.mem (sp + 104) 8 = readLE m (sp + 104) 8 ∧
  ∃ (pos : Nat) (lt : pos < bytes.length),
    Input t.mem (sp + 16) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap ∧
    Token.read bytes[pos] (bytes.drop (pos + 1)) = none

private theorem loop (access : Access p sp g data bytes)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (room : (readLE m (g + 16) 8).toNat < sp.toNat) (even : ra &&& ~~~1 = ra)
    (pos : Nat) (r : Nat → Word) (heap : Memory)
    (scan : Mapped btcdRV64PushOnlyBase btcdRV64PushOnly heap)
    (next : Mapped btcdRV64NextBase btcdRV64Next heap)
    (stack : r 2 = sp) (arg : r 5 = sp + 16) (thread : r 27 = g)
    (frame : Framed m heap (Next.frame sp) 224) (saved : readLE heap sp 8 = ra)
    (atEntry : readLE heap (sp + 104) 8 = readLE m (sp + 104) 8)
    (input : Input heap (sp + 16) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap) :
    Returns p ⟨btcdRV64PushOnlyBase + 106, r, heap⟩
      (Returned sp ra g (fun out => Framed m out (Next.frame sp) 224 ∧
        readLE out (sp + 104) 8 = readLE m (sp + 104) 8)
        (isPushOnly (bytes.drop pos))) ∨
    ¬ Spend.Parses (bytes.drop pos) ∧ CheckedArrives p ⟨btcdRV64PushOnlyBase + 106, r, heap⟩
      (AtFailure sp ra g data bytes cap m) := by
  obtain ⟨⟨pc, args, cur⟩, start, dest, link, top, tok, goroutine, mem⟩ :=
    callNext access.scan scan arg
  dsimp only at dest link top tok goroutine mem
  subst pc cur
  have spEq := top.trans stack
  have gEq := goroutine.trans thread
  have h : Access p sp (args 27) data bytes := by rwa [gEq]
  have space : (readLE heap (args 27 + 16) 8).toNat < sp.toNat := by
    rw [gEq, frame _ _ access.safe]
    exact room
  by_cases lt : pos < bytes.length
  · cases parsed : Token.read bytes[pos] (bytes.drop (pos + 1)) with
    | none =>
      right
      refine ⟨?_, _, start, rfl, link, spEq, tok, gEq, frame, saved, atEntry, pos, lt, input,
        parsed⟩
      intro valid
      obtain ⟨_, _, ok, _⟩ := valid.read lt
      rw [parsed] at ok
      contradiction
    | some pair =>
      obtain ⟨token, rest⟩ := pair
      have outcome := Spend.isPushOnly_read lt parsed
      rw [← (Token.read_consumes parsed).1] at outcome
      have push := h.toNextAccess.push (by rw [link]; decide +kernel) spEq tok next space
        input lt bound fits limit
      obtain ⟨_, ⟨pc, rs, out⟩, path, _, ret, addr, _, rsp, tg, yes, kept, _, report⟩ :=
        Next.checked_of_read push parsed
      dsimp only at addr rsp tg yes kept report
      rw [link] at addr
      subst pc
      have trace := path.tail ret
      have mapped := CheckedTrace.mapped trace scan access.scan.2
      have again := CheckedTrace.mapped trace next access.next.2
      obtain ⟨stable, caller⟩ := savedAfter spEq tok frame saved kept
      rw [tok] at report
      obtain ⟨progress, suffix, ready, _, ptr, _⟩ := report
      rw [BitVec.add_assoc] at ptr
      by_cases accept : token.opcode.toNat ≤ 0x60
      · obtain ⟨⟨pc, cur, heap'⟩, path', addr', s, a, g', same⟩ :=
          advance access mapped (rsp.trans spEq) yes token.opcode ptr ready.live accept
        dsimp only at addr' s a g' same
        subst pc heap'
        have prefixPath := (start.trans trace).trans path'
        rcases loop access bound fits limit room even (bytes.length - rest.length)
            cur out mapped again s a (g'.trans (tg.trans gEq)) stable caller
            (keepIncoming spEq tok atEntry kept) ready with done | ⟨bad, t, restPath, stop⟩
        · left
          rw [outcome, decide_eq_true accept, Bool.true_and, suffix]
          exact Returns.prepend prefixPath done
        · right
          refine ⟨?_, t, prefixPath.trans restPath, stop⟩
          intro valid
          obtain ⟨_, _, ok, more⟩ := valid.read lt
          rw [parsed] at ok
          cases ok
          exact bad (by rwa [← suffix])
      left
      apply Returns.prepend (start.trans trace)
      apply testOpcode access mapped (rsp.trans spEq) caller even yes token.opcode ptr ready.live
      · intro reject t done
        rw [outcome, decide_eq_false reject, Bool.false_and]
        obtain ⟨ret, sp', link', g', value, final⟩ := done
        exact ⟨ret, sp', link', g'.trans (tg.trans gEq), value,
          by rw [final]; exact ⟨stable, keepIncoming spEq tok atEntry kept⟩⟩
      · intro le
        exact (accept le).elim
  left
  apply Returns.prepend start
  have stop := stopped_at_end input.view bound (Nat.le_of_not_lt lt)
  obtain ⟨_, ⟨pc, rs, out⟩, path, _, ret, addr, _, rsp, tg, zero, result⟩ :=
    Next.checked_stopped args heap (h.entry spEq tok) next (by rwa [spEq])
      (by rw [spEq]; exact fun j hj => le_trans (by decide : 8 ≤ 224) (access.code j hj))
      (by rw [spEq, tok]; exact (Parse.below sp).field 16 88 (by decide))
      (by rw [link]; decide +kernel) (by rwa [tok])
  dsimp only at addr rsp tg zero result
  rw [link] at addr
  subst pc
  have kept : Next.Preserves args heap out := by
    intro a n _ slot _
    rw [result]
    exact slot.read_store _ _
  obtain ⟨stable, caller⟩ := savedAfter spEq tok frame saved kept
  have trace := path.tail ret
  apply Returns.prepend trace
  have loaded := CheckedTrace.mapped trace scan access.scan.2
  have clean : readLE out (sp + 88) 8 = 0 := by
    have clear := input.clear
    rw [BitVec.add_assoc] at clear
    rw [result, spEq, store64]
    have safe : DisjointRead (Next.frame sp) 8 (sp + 88) 8 :=
      (Parse.below sp).field 88 8 (by decide)
    rw [safe.read_store]
    exact clear
  obtain ⟨before, t, path', last, step, back, sp', link', g', value, final⟩ :=
    returnTrue access loaded (rsp.trans spEq) caller even zero clean
  rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt lt), isPushOnly]
  exact ⟨before, t, path', last, step, back, sp', link', g'.trans (tg.trans gEq), value,
    by rw [final]; exact ⟨stable, keepIncoming spEq tok atEntry kept⟩⟩
termination_by bytes.length - pos
decreasing_by omega

/-- On return the scanner restores the caller's link, stack and goroutine,
reports exactly the independent push-only verdict and preserves both
the original script and reads outside the combined stack frame. -/
def CheckedResult (sp : Word) (r : Nat → Word) (m : Memory) (bytes : List UInt8)
    (t : State) : Prop :=
  t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
  t.regs 10 = (if isPushOnly bytes then 1 else 0) ∧
  (t.regs 10 = 1 ↔ isPushOnly bytes = true) ∧
  Framed m t.mem (Next.frame sp) 224 ∧
  ∀ i, ∀ hi : i < bytes.length, t.mem (r 10 + word i) = bytes[i].toBitVec

/-- On an arbitrary represented script, the scanner either returns
the independent verdict directly or reaches a failed read. In particular,
a non-push before a malformed suffix requires no error allocation. -/
theorem reachOrReturn (access : Access p sp (r 27) (r 10) bytes)
    (scan : Mapped btcdRV64PushOnlyBase btcdRV64PushOnly m)
    (next : Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : r 2 = sp + 104) (size : r 11 = word bytes.length) (even : r 1 &&& ~~~1 = r 1)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 10 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 12).toNat)
    (limit : (r 12).toNat < 2 ^ 63) :
    Returns p ⟨btcdRV64PushOnlyBase, r, m⟩ (fun t =>
      CheckedResult sp r m bytes t ∧ readLE t.mem (r 2) 8 = readLE m (r 2) 8) ∨
    ¬ Spend.Parses bytes ∧ CheckedArrives p ⟨btcdRV64PushOnlyBase, r, m⟩
      (AtFailure sp (r 1) (r 27) (r 10) bytes (r 12).toNat m) := by
  have space : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat := by
    have safe := access.write.1
    rw [stack, BitVec.toNat_add]
    change _ < (sp.toNat + 104) % 2 ^ 64
    omega
  have origin : r 2 + (-104) = sp := by
    rw [stack, BitVec.add_assoc]
    exact BitVec.add_zero _
  obtain ⟨⟨pc, cur, heap⟩, path, atPC, top, arg, thread, mem⟩ :=
    start scan access origin space
  dsimp only at atPC top arg thread mem
  subst pc heap
  have init := initial_input sp r m bytes (r 12).toNat size (by simp [word])
    access.outerTables access.flag.outer disabled contents live
  have stable : Framed m (initMemory sp r m) (Next.frame sp) 224 :=
    fun a n safe => framed sp r m a n (Clear.outer safe)
  have mapped := CheckedTrace.mapped path scan access.scan.2
  have loaded := CheckedTrace.mapped path next access.next.2
  have either := loop access bound fits limit room even 0 cur _ mapped loaded top arg
    thread stable (saved_caller sp r m) (Scan.incomingLink sp r m) init
  rw [List.drop_zero] at either
  rcases either with done | ⟨bad, t, run, stop⟩
  · left
    obtain ⟨before, t, run, ret, step, dest, rsp, link, g', value, frame, incoming⟩ := done
    refine ⟨before, t, path.trans run, ret, step, ?_, by rwa [stack]⟩
    refine ⟨dest, link, rsp.trans stack.symm, g', value, ?_, frame,
      fun i hi => (Framed.byte frame access.tables.1 hi).trans (contents i hi)⟩
    rw [value]
    by_cases push : isPushOnly bytes = true <;> simp [push]
  exact .inr ⟨bad, t, path.trans run, stop⟩

/-- On every complete script the checked helper returns the
independent push-only bit with the write barrier disabled. The
caller's saved link at the incoming stack pointer is unchanged. -/
theorem returns_preserving (access : Access p sp (r 27) (r 10) bytes)
    (scan : Mapped btcdRV64PushOnlyBase btcdRV64PushOnly m)
    (next : Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : r 2 = sp + 104) (size : r 11 = word bytes.length) (even : r 1 &&& ~~~1 = r 1)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 10 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 12).toNat)
    (limit : (r 12).toNat < 2 ^ 63) (valid : Spend.Parses bytes) :
    Returns p ⟨btcdRV64PushOnlyBase, r, m⟩ (fun t =>
      CheckedResult sp r m bytes t ∧ readLE t.mem (r 2) 8 = readLE m (r 2) 8) := by
  rcases reachOrReturn access scan next stack size even room disabled contents live bound fits
      limit with ok | ⟨bad, _⟩
  · exact ok
  exact (bad valid).elim

/-- On every complete script the checked helper returns the
independent push-only bit with the write barrier disabled. -/
theorem returns_complete (access : Access p sp (r 27) (r 10) bytes)
    (scan : Mapped btcdRV64PushOnlyBase btcdRV64PushOnly m)
    (next : Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : r 2 = sp + 104) (size : r 11 = word bytes.length) (even : r 1 &&& ~~~1 = r 1)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 10 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 12).toNat)
    (limit : (r 12).toNat < 2 ^ 63) (valid : Spend.Parses bytes) :
    Returns p ⟨btcdRV64PushOnlyBase, r, m⟩ (CheckedResult sp r m bytes) := by
  obtain ⟨before, t, path, ret, step, ok, _⟩ := returns_preserving access scan next stack size
    even room disabled contents live bound fits limit valid
  exact ⟨before, t, path, ret, step, ok⟩

/-- A push-only input suffices for the successful return without
a separate assumption about the parse. -/
theorem returns_pushOnly (access : Access p sp (r 27) (r 10) bytes)
    (scan : Mapped btcdRV64PushOnlyBase btcdRV64PushOnly m)
    (next : Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : r 2 = sp + 104) (size : r 11 = word bytes.length) (even : r 1 &&& ~~~1 = r 1)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 10 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 12).toNat)
    (limit : (r 12).toNat < 2 ^ 63) (valid : isPushOnly bytes = true) :
    Returns p ⟨btcdRV64PushOnlyBase, r, m⟩
      (fun t => CheckedResult sp r m bytes t ∧ t.regs 10 = 1) := by
  obtain ⟨before, t, path, ret, step, ok⟩ := returns_complete access scan next stack size even
    room disabled contents live bound fits limit (Spend.parses_of_isPushOnly valid)
  exact ⟨before, t, path, ret, step, ok, ok.2.2.2.2.2.1.mpr valid⟩

end BtcLean.Impl.ISA.RV64.PushOnly
