import BtcLean.Impl.ISA.RV64.PushOnlySupport

/-!
  # Malformed reads in the RV64 push-only scan

  Failure is possible only at the active receiver's actual byte
  cursor. The failed read concatenates a message and converts the
  error before the scanner reads its nonzero error interface.

  Checked claims:
  * The cursor and opcode determine the failed read and error calls.
  * The scanner returns false with the error and both links intact.
  * The helper returns the push-only verdict on every represented slice.
-/

namespace BtcLean.Impl.ISA.RV64.PushOnly

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Scan (Keep Clear caller_away)

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word} {bytes : List UInt8}
  {protect : Word → Prop} {respond : State → Option State}

/-- The scanner returns zero with the tokenizer's boxed error.
The script and both links remain available to the caller. -/
def MalformedResult (protect readable : Word → Prop) (sp : Word) (r : Nat → Word)
    (m : Memory) (bytes : List UInt8) (active call t : State) : Prop :=
  t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
  readLE t.mem (r 2) 8 = readLE m (r 2) 8 ∧ Keep protect sp m t.mem ∧
  (∀ i, ∀ hi : i < bytes.length, t.mem (r 10 + word i) = bytes[i].toBitVec) ∧
  Rejected protect readable active.mem t.mem (sp + 16) btcdRV64ErrorITabBase
    (message call.mem (Next.strings call.regs))

/-- A checked prefix reaches the first failing token, the two typed
runtime responses and the scanner return through its saved link. -/
def ViaFailure (p : Permissions) (protect : Word → Prop) (respond : State → Option State)
    (sp : Word) (r : Nat → Word) (m : Memory) (bytes : List UInt8) : Prop :=
    ∃ (i : Nat) (_hi : i < bytes.length) (why : PushFailure) (active s u : State),
      Script.Token.read bytes[i] (bytes.drop (i + 1)) = none ∧
      CheckedTrace p ⟨btcdRV64PushOnlyBase, r, m⟩ active ∧ active.pc = btcdRV64NextBase ∧
      active.regs 10 = sp + 16 ∧
      ScriptView active.mem (sp + 16) (r 10) bytes i ∧
      FailedAt active.mem (r 10) bytes[i] i bytes.length why ∧ CheckedTrace p active s ∧
      Next.ConcatArgs s.mem (Next.frame sp) (r 27) bytes[i] why s.regs ∧
      Next.ViaError p respond why s u ∧
      Returns p u (MalformedResult protect p.readable sp r m bytes active s)

/-- At a failed read Next boxes the error and the linked scanner
returns false with the receiver, original input and caller links intact. -/
theorem failed (access : Access p sp (r 27) (r 10) bytes)
    (support : ErrorSupport p protect m sp (r 10) bytes.length)
    (scan : Mapped btcdRV64PushOnlyBase btcdRV64PushOnly m)
    (stack : r 2 = sp + 104) (even : r 1 &&& ~~~1 = r 1)
    (guard : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 10 + word i) = bytes[i].toBitVec)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 12).toNat)
    (limit : (r 12).toNat < 2 ^ 63)
    (runtime : Next.ErrorRuntime respond protect p.readable ⟨btcdRV64PushOnlyBase, r, m⟩
      (Next.frame sp) (r 27))
    (reached : CheckedArrives p ⟨btcdRV64PushOnlyBase, r, m⟩
      (AtFailure sp (r 1) (r 27) (r 10) bytes (r 12).toNat m)) :
    ViaFailure p protect respond sp r m bytes := by
  obtain ⟨⟨pc, args, heap⟩, path, dest, link, top, tok, thread, frame, saved, incoming,
    i, hi, input, bad⟩ := reached
  dsimp only at dest link top tok thread frame saved incoming input
  subst pc
  have h : Access p sp (args 27) (r 10) bytes := by rwa [thread]
  have room : (readLE heap (args 27 + 16) 8).toNat < sp.toNat := by
    rw [thread, frame _ _ access.safe]
    exact guard
  have current := support.after access path frame
  have push := h.toNextAccess.push (by rw [link]; decide +kernel) top tok current.code.1
    room input hi bound fits limit
  have service : Next.ErrorRuntime respond protect p.readable ⟨btcdRV64NextBase, args, heap⟩
      (Next.frame (args 2)) (args 27) := by
    rw [top, thread]
    intro s run
    exact runtime s ((Through.native (CheckedTrace.reaches path)).trans run)
  obtain ⟨why, s, cur, out, reason, trace, actual, calls, _, ⟨pc, rs, result⟩, tail, _, ret,
    back, _, rsp, g, no, preserved, boxed⟩ :=
    Next.checked_failed_read push (by rw [top]; exact support.access _)
      (by rw [top, tok]; exact current) service bad
  dsimp only at back rsp g no preserved boxed
  rw [top, thread] at actual
  rw [top, tok] at preserved
  rw [tok] at boxed
  rw [link] at back
  subst pc
  have keep : Keep protect sp m heap := fun a n _ outside => frame a n outside
  have stable : Keep protect sp m result :=
    Outside.next keep preserved (fun _ _ safe => Clear.nested safe)
  have caller := (preserved _ _ support.link (caller_away sp)).trans saved
  have original := (preserved _ _ support.caller (incomingAway sp)).trans incoming
  have mapped := Outside.mapped stable support.code support.text scan
  have failed : readLE result (sp + 88) 8 = btcdRV64ErrorITabBase := by
    obtain ⟨_, _, ⟨tab, _⟩, _⟩ := boxed
    rwa [BitVec.add_assoc] at tab
  obtain ⟨before, t, run, last, step, dest, spEq, ra, tg, value, mem⟩ :=
    returnError access mapped (rsp.trans top) caller even no failed
  refine ⟨i, hi, why, _, s, _, bad, path, rfl, tok, input.view, reason, trace, actual, calls,
    before, t, (tail.tail ret).trans run, last, step, dest, ra, spEq.trans stack.symm,
    tg.trans (g.trans thread), value, ?_, ?_, ?_, ?_⟩
  all_goals rw [mem]
  · rwa [stack]
  · exact stable
  · exact fun j hj => (Outside.byte stable support.script access.tables.1 hj).trans (contents j hj)
  · exact boxed

/-- A direct scanner return needs no runtime transition. Reaching
a truncated push requires the two error responses and returns false.
Both exits preserve the selected script and the caller's link. -/
def Outcome (p : Permissions) (protect : Word → Prop) (respond : State → Option State)
    (sp : Word) (r : Nat → Word) (m : Memory) (bytes : List UInt8) : Prop :=
  Returns p ⟨btcdRV64PushOnlyBase, r, m⟩ (fun t =>
    CheckedResult sp r m bytes t ∧ readLE t.mem (r 2) 8 = readLE m (r 2) 8) ∨
  Script.isPushOnly bytes = false ∧ ViaFailure p protect respond sp r m bytes

/-- With sufficient stack and the barrier disabled, the linked helper
returns the independent push-only bit for arbitrary represented script
bytes. A non-push stops the scan even before an unparseable suffix. -/
theorem returns_all (access : Access p sp (r 27) (r 10) bytes)
    (scan : Mapped btcdRV64PushOnlyBase btcdRV64PushOnly m)
    (next : Mapped btcdRV64NextBase btcdRV64Next m)
    (support : ErrorSupport p protect m sp (r 10) bytes.length)
    (stack : r 2 = sp + 104) (size : r 11 = word bytes.length) (even : r 1 &&& ~~~1 = r 1)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 10 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 12).toNat)
    (limit : (r 12).toNat < 2 ^ 63)
    (runtime : Next.ErrorRuntime respond protect p.readable ⟨btcdRV64PushOnlyBase, r, m⟩
      (Next.frame sp) (r 27)) :
    Outcome p protect respond sp r m bytes := by
  rcases reachOrReturn access scan next stack size even room disabled contents live bound fits
      limit with done | ⟨bad, reached⟩
  · exact .inl done
  refine .inr ⟨?_, failed access support scan stack even room contents bound fits limit
    runtime reached⟩
  exact Bool.eq_false_iff.mpr (fun ok => bad (Spend.parses_of_isPushOnly ok))

end BtcLean.Impl.ISA.RV64.PushOnly
