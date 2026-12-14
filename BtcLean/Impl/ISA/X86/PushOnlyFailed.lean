import BtcLean.Impl.ISA.X86.PushOnlyError

/-!
  # A malformed read in the x86-64 push-only scanner

  The ordinary prefix uses the scanner and tokenizer frames
  exclusively. On failure, concatstring4 and convT can allocate
  outside protected memory. The scanner still holds its saved
  RBP and link above the receiver.

  Checked claims:
  * The actual Next receiver and cursor identify the failed read.
  * A reached malformed token takes exactly the two typed error
    calls before the scanner returns false.
  * The local tokenizer holds the boxed description of that
    failure and protected reads outside both frames survive.
-/

namespace BtcLean.Impl.ISA.X86.PushOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 readLE_store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.Scan (bottom Clear Keep saved_after)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 16384

/-- The scanner reaches a malformed read without a runtime call.
After the two typed helper responses, Next publishes the boxed
error in the local receiver and the scanner returns false. -/
def ViaFailure (p : Permissions) (protect : Word → Prop) (respond : State → Option State)
    (sp ra bp g fs data : Word) (bytes : List UInt8) (m : Memory) (origin : State) : Prop :=
  ∃ (i : Nat) (_hi : i < bytes.length) (why : PushFailure) (active s u : State) (entry : Memory),
    Script.Token.read bytes[i] (bytes.drop (i + 1)) = none ∧
    CheckedTrace p origin active ∧ Framed m active.mem (bottom sp) 248 ∧
    active.pc = btcdAMD64NextBase ∧ active.regs 0 = sp + 8 ∧
    ScriptView active.mem (sp + 8) data bytes i ∧
    FailedAt active.mem data bytes[i] i bytes.length why ∧ CheckedTrace p active s ∧
    s.mem = store64 entry (Next.frame (sp - 8) - 8) (Next.afterConcat why) ∧
    Next.ConcatArgs entry (Next.frame (sp - 8)) (sp - 8 - 8) g 0 0 bytes[i] why s.regs ∧
    Next.ViaError p respond why s u ∧
    Returns p u (fun t => Returned sp ra bp g fs (Keep protect sp m) false t ∧
      ∃ obj, HasError t.mem (sp + 8) btcdAMD64ErrorITabBase obj ∧
        PackedError protect (Next.ErrorReadable p) t.mem obj (message s.mem (Next.strings s.regs)))

variable {p : Permissions} {m : Memory} {sp ra bp g data fs : Word} {bytes : List UInt8}
  {protect : Word → Prop} {respond : State → Option State} {origin : State} {cap pos : Nat}

/-- A failed read at a live cursor reaches concatstring4 and convT
with the tokenizer's description and returns false through the saved
scanner link. -/
theorem failed (h : Access p sp g data bytes)
    (scan : Mapped btcdAMD64PushOnlyBase btcdAMD64PushOnly m)
    (support : ErrorSupport p protect m sp)
    (room : (readLE m (g + 16) 8).toNat < (sp - 8).toNat)
    (canonical : ra.toNat < 2 ^ 47)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (start : origin.mem = m)
    (reached : Reached p sp ra bp g fs data bytes cap m origin pos)
    (lt : pos < bytes.length)
    (bad : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = none)
    (runtime : Next.ErrorRuntime respond protect (Next.ErrorReadable p) origin
      (Next.frame (sp - 8)) (sp - 8 - 8) g fs) :
    ViaFailure p protect respond sp ra bp g fs data bytes m origin := by
  subst m
  obtain ⟨rs, flags, heap, path, top, tok, thread, low, high, keep, saved, link,
    _, input⟩ := reached
  have shared := h.toNextAccess
  let pushed := store64 heap (sp - 8) (btcdAMD64PushOnlyBase + 91)
  let active : State := ⟨btcdAMD64NextBase, rs, flags, pushed, fs⟩
  have loaded := (keep.mapped h.code support.layout.code.1).afterStore
    8 (btcdAMD64PushOnlyBase + 91) h.code.call
  have push := shared.push top tok thread low high loaded (shared.room keep room)
    (by rw [readLE_store64]; decide) (shared.pushed input) lt bound fits limit
  have frame : Framed origin.mem pushed (bottom sp) 248 := by
    intro a n off
    exact ((Clear.call off).read_store _ _).trans (keep _ _ off)
  have layout : Next.ErrorLayout protect (Next.ErrorReadable p) pushed (rs 4) (rs 0) := by
    rw [top, tok]
    exact support.after h path frame
  have helpers : Next.ErrorRuntime respond protect (Next.ErrorReadable p) active
      (Next.frame (rs 4)) (rs 4 - 8) (rs 14) fs := by
    rw [top, thread]
    intro s tail
    exact runtime s ((Through.native (CheckedTrace.reaches path)).trans tail)
  obtain ⟨why, s, entry, cur, cc, out, reason, trace, written, actual, calls,
    before, ⟨q, regs, fl, result, seg⟩, tail, _, ret, back, rsp, _, g', base, l, u, no,
    preserved, _, obj, err, boxed⟩ :=
    Next.checked_failed_read push (by rw [top]; exact support.access _) layout helpers bad
  dsimp only at back rsp g' base l u no preserved err boxed
  rw [top, thread] at actual
  rw [top] at written rsp
  rw [top, tok] at preserved
  rw [tok] at err
  rw [top, readLE_store64] at back
  rw [BitVec.sub_add_cancel] at rsp
  subst q seg
  have stable : Keep protect sp origin.mem result :=
    Outside.next (fun a n _ off => frame a n off) preserved (fun _ _ off => Clear.nested off)
  have bpSpan : Span protect (sp + 96) 8 := by simpa using support.caller.field 0 8 (by decide)
  have raSpan : Span protect (sp + 104) 8 := by
    simpa [BitVec.add_assoc] using support.caller.field 8 8 (by decide)
  have bpEq := (saved_after preserved bpSpan (.inl rfl)).trans saved
  have raEq := (saved_after preserved raSpan (.inr rfl)).trans link
  obtain ⟨pre, t, finish, dec, last, ⟨addr, stack, rbp, tg, segment, value, mem⟩, ll, uu⟩ :=
    returnError (f := fl) (fs := fs) h (stable.mapped support.scanner h.scanText scan)
      rsp bpEq raEq canonical (l.trans low) (u.trans high) no err
  exact ⟨pos, lt, why, active, s, _, entry, bad, path, frame, rfl, tok, (shared.pushed input).view,
    reason, trace, written, actual, calls, pre, t, (tail.tail ret).trans finish, dec, last,
    ⟨⟨addr, stack, rbp, tg.trans (g'.trans thread), segment, value, by rwa [mem]⟩, ll, uu⟩,
    obj, by rwa [mem], by rwa [mem]⟩

end BtcLean.Impl.ISA.X86.PushOnly
