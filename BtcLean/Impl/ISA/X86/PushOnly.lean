import BtcLean.Impl.ISA.X86.PushOnlyFailed
import BtcLean.Impl.ISA.Spend.PushOnly

/-!
  # The linked x86-64 IsPushOnlyScript return

  A complete script may contain arbitrary direct and length-prefixed
  pushes. The loop stops on the first non-push or at exhaustion.
  Neither case needs an external runtime call. A malformed push
  encountered before a non-push invokes the two error helpers.

  Checked claims:
  * The scanner returns the independent Script push-only predicate.
  * Every script satisfying that predicate returns one.
  * The checked return restores the Go caller, leaves XMM15 zero
    and preserves reads outside the combined 248-byte stack area
    on the direct path, or protected reads there after the helpers.
-/

namespace BtcLean.Impl.ISA.X86.PushOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead readLE_store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.Scan (bottom frame callAddr slotAddrs)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Script

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp ra bp g data fs : Word} {bytes : List UInt8} {cap pos : Nat} {origin : State}

private theorem roomAtEntry {rsp : Word} (h : Access p (frame rsp) g data bytes)
    (room : (readLE m (g + 16) 8).toNat < (frame rsp - 8).toNat) :
    (readLE m (g + 16) 8).toNat < rsp.toNat := by
  have caller : bottom (frame rsp) + word 232 = rsp := by
    simp [frame, bottom, Next.frame, word, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have span := h.read.1
  apply room.trans_le
  conv_rhs => rw [← caller]
  rw [← callAddr, BitVec.toNat_add, BitVec.toNat_add]
  change (_ + 120) % 2 ^ 64 ≤ (_ + 232) % 2 ^ 64
  omega

/-- At the end of the script, Next stops with a nil error and
the scanner returns true through its saved link. -/
theorem exhausted (h : Access p sp g data bytes)
    (scan : Mapped btcdAMD64PushOnlyBase btcdAMD64PushOnly m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (room : (readLE m (g + 16) 8).toNat < (sp - 8).toNat)
    (canonical : ra.toNat < 2 ^ 47) (bound : bytes.length < 2 ^ 31)
    (reached : Reached p sp ra bp g fs data bytes cap m origin pos)
    (endOfScript : bytes.length ≤ pos) :
    Returns p origin (Returned sp ra bp g fs (fun out => Framed m out (bottom sp) 248) true) := by
  obtain ⟨rs, flags, heap, path, top, tok, thread, low, high, keep, saved, link,
    _, input⟩ := reached
  have shared := h.toNextAccess
  have loaded := (keep.mapped h.code next).afterStore 8 (btcdAMD64PushOnlyBase + 91) h.code.call
  have slot := shared.slot 112 (by decide)
  rw [(slotAddrs sp).1] at slot
  have pushed := shared.pushed (link := btcdAMD64PushOnlyBase + 91) input
  obtain ⟨_, ⟨pc, cur, cc, out, tls⟩, trace, _, ret, dest, rsp, _, tg, seg, lo, hi, zero, mem⟩ :=
    Next.checked_stopped rs flags (store64 heap (sp - 8) (btcdAMD64PushOnlyBase + 91)) fs
      (shared.entry top tok thread) loaded
      (by rw [thread, top]; exact shared.room keep room)
      (by rw [top, ← (slotAddrs sp).1]; exact DisjointRead.storeField h.code 112 8 (by decide))
      (by rw [top, tok]; exact slot.1)
      (by rw [top, readLE_store64]; decide)
      (by rw [tok]; exact stopped_at_end pushed.view bound endOfScript)
  dsimp only at dest rsp tg seg lo hi zero mem
  rw [top, readLE_store64] at dest
  rw [top, BitVec.sub_add_cancel] at rsp
  subst pc tls
  have kept : Next.Preserves rs (store64 heap (sp - 8) (btcdAMD64PushOnlyBase + 91)) out := by
    intro a n _ off _ _
    rw [mem]
    exact off.read_store _ _
  obtain ⟨stable, bpEq, raEq⟩ := shared.savedAfter top tok keep saved link kept
  have clear : readLE out (sp + 80) 8 = 0 := by
    have away := DisjointRead.field slot.1 72 8 (by decide)
    rw [BitVec.add_assoc] at away
    have nil := pushed.clear
    rw [BitVec.add_assoc] at nil
    rw [mem, top]
    exact (away.read_store _ _).trans nil
  obtain ⟨before, t, run, last, step, ⟨addr, stack, rbp, g', fs', value, final⟩, l, u⟩ :=
    returnTrue (f := cc) (fs := fs) h (stable.mapped h.scanText scan) rsp bpEq raEq canonical
      (lo.trans low) (hi.trans high) zero clear
  exact ⟨before, t, (path.trans (trace.tail ret)).trans run, last, step,
    ⟨addr, stack, rbp, g'.trans (tg.trans thread), fs', value, by rwa [final]⟩, l, u⟩

/-- Starting at a complete suffix, the scanner returns the push-only
predicate on that suffix, preserving memory outside both frames. -/
theorem loop_complete (h : Access p sp g data bytes)
    (scan : Mapped btcdAMD64PushOnlyBase btcdAMD64PushOnly m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (room : (readLE m (g + 16) 8).toNat < (sp - 8).toNat)
    (canonical : ra.toNat < 2 ^ 47)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (pos : Nat) (reached : Reached p sp ra bp g fs data bytes cap m origin pos)
    (valid : Spend.Parses (bytes.drop pos)) :
    Returns p origin (Returned sp ra bp g fs (fun out => Framed m out (bottom sp) 248)
      (isPushOnly (bytes.drop pos))) := by
  by_cases lt : pos < bytes.length
  · obtain ⟨token, rest, read, more⟩ := valid.read lt
    have step := consume h scan next room canonical bound fits limit reached lt read
    rw [Spend.isPushOnly_read lt read]
    by_cases small : bytes[pos].toNat ≤ 0x60
    · rw [ite_eq_left small] at step
      obtain ⟨i, progress, suffix, current⟩ := step
      rw [decide_eq_true small, Bool.true_and, suffix]
      exact loop_complete h scan next room canonical bound fits limit i current (suffix ▸ more)
    rw [decide_eq_false small, Bool.false_and]
    rwa [ite_eq_right small] at step
  have stop := Nat.le_of_not_lt lt
  rw [List.drop_eq_nil_of_le stop, isPushOnly]
  exact exhausted h scan next room canonical bound reached stop
termination_by bytes.length - pos
decreasing_by omega

/-- On a complete input within the tokenizer bounds, the linked
scanner returns precisely the independent push-only verdict. It
restores the Go caller and leaves every input byte unchanged. -/
theorem returns_complete (h : Access p (frame (r 4)) (r 14) (r 0) bytes)
    (scan : Mapped btcdAMD64PushOnlyBase btcdAMD64PushOnly m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (room : (readLE m (r 14 + 16) 8).toNat < (frame (r 4) - 8).toNat)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (low : r 46 = 0) (high : r 47 = 0) (size : r 3 = word bytes.length)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 0 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 1).toNat)
    (limit : (r 1).toNat < 2 ^ 63) (valid : Spend.Parses bytes) :
    Returns p ⟨btcdAMD64PushOnlyBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 0 = (if isPushOnly bytes then 1 else 0) ∧
      Framed m t.mem (bottom (frame (r 4))) 248 ∧
      ∀ i, ∀ hi : i < bytes.length, t.mem (r 0 + word i) = bytes[i].toBitVec) := by
  have first := initial (f := f) (fs := fs) h scan (roomAtEntry h room) low high size disabled
    contents live
  obtain ⟨before, t, run, last, step, ⟨addr, stack, rbp, g', fs', value, stable⟩, l, u⟩ :=
    loop_complete h scan next room canonical bound fits limit 0 first valid
  have restored : frame (r 4) + 112 = r 4 + 8 := by
    simp [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact ⟨before, t, run, last, step, addr, stack.trans restored, rbp, g', fs', l, u, value,
    stable, fun i hi => (Framed.byte stable h.tables.1 hi).trans (contents i hi)⟩

/-- A push-only script within the tokenizer bounds returns one.
Its push-only proof also supplies the complete parse. -/
theorem returns_pushOnly (h : Access p (frame (r 4)) (r 14) (r 0) bytes)
    (scan : Mapped btcdAMD64PushOnlyBase btcdAMD64PushOnly m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (room : (readLE m (r 14 + 16) 8).toNat < (frame (r 4) - 8).toNat)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (low : r 46 = 0) (high : r 47 = 0) (size : r 3 = word bytes.length)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 0 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 1).toNat)
    (limit : (r 1).toNat < 2 ^ 63) (push : isPushOnly bytes = true) :
    Returns p ⟨btcdAMD64PushOnlyBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 0 = 1 ∧
      Framed m t.mem (bottom (frame (r 4))) 248 ∧
      ∀ i, ∀ hi : i < bytes.length, t.mem (r 0 + word i) = bytes[i].toBitVec) := by
  have result := returns_complete (f := f) (fs := fs) h scan next room canonical
    low high size disabled contents live bound fits limit (Spend.parses_of_isPushOnly push)
  rw [push, ite_eq_left rfl] at result
  exact result

variable {respond : State → Option State} {protect : Word → Prop}

/-- A direct scanner return needs no allocation. Reaching a failed
read instead makes two runtime calls and returns false. -/
def Outcome (p : Permissions) (protect : Word → Prop) (respond : State → Option State)
    (sp ra bp g fs data : Word) (bytes : List UInt8) (m : Memory) (origin : State)
    (result : Bool) : Prop :=
  Returns p origin (Returned sp ra bp g fs (fun out => Framed m out (bottom sp) 248) result) ∨
  result = false ∧ ViaFailure p protect respond sp ra bp g fs data bytes m origin

/-- The scanner returns the suffix's push-only predicate. A non-push
stops the scan immediately even if a later push is malformed. -/
theorem loop_all (h : Access p sp g data bytes)
    (scan : Mapped btcdAMD64PushOnlyBase btcdAMD64PushOnly m)
    (support : ErrorSupport p protect m sp)
    (room : (readLE m (g + 16) 8).toNat < (sp - 8).toNat)
    (canonical : ra.toNat < 2 ^ 47)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (start : origin.mem = m)
    (runtime : Next.ErrorRuntime respond protect (Next.ErrorReadable p) origin
      (Next.frame (sp - 8)) (sp - 8 - 8) g fs)
    (pos : Nat) (reached : Reached p sp ra bp g fs data bytes cap m origin pos) :
    Outcome p protect respond sp ra bp g fs data bytes m origin (isPushOnly (bytes.drop pos)) := by
  by_cases lt : pos < bytes.length
  · cases read : Token.read bytes[pos] (bytes.drop (pos + 1)) with
    | none =>
      refine .inr ⟨?_, failed h scan support room canonical bound fits limit start reached lt
        read runtime⟩
      rw [List.drop_eq_getElem_cons lt, isPushOnly, read]
    | some pair =>
      obtain ⟨token, rest⟩ := pair
      have step := consume h scan support.layout.code.1 room canonical bound fits limit
        reached lt read
      rw [Spend.isPushOnly_read lt read]
      by_cases small : bytes[pos].toNat ≤ 0x60
      · rw [ite_eq_left small] at step
        obtain ⟨i, progress, suffix, current⟩ := step
        rw [decide_eq_true small, Bool.true_and, suffix]
        exact loop_all h scan support room canonical bound fits limit start runtime i current
      rw [decide_eq_false small, Bool.false_and]
      rw [ite_eq_right small] at step
      exact .inl step
  have stop := Nat.le_of_not_lt lt
  rw [List.drop_eq_nil_of_le stop, isPushOnly]
  exact .inl (exhausted h scan support.layout.code.1 room canonical bound reached stop)
termination_by bytes.length - pos
decreasing_by omega

/-- On every represented slice within the tokenizer bounds, the linked
scanner returns the independent push-only predicate. A failed read
uses both typed runtime responses. A direct return preserves all reads
outside the combined frame, and a helper path preserves the protected
reads there. -/
theorem returns_all (h : Access p (frame (r 4)) (r 14) (r 0) bytes)
    (scan : Mapped btcdAMD64PushOnlyBase btcdAMD64PushOnly m)
    (support : ErrorSupport p protect m (frame (r 4)))
    (room : (readLE m (r 14 + 16) 8).toNat < (frame (r 4) - 8).toNat)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (low : r 46 = 0) (high : r 47 = 0) (size : r 3 = word bytes.length)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 0 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 1).toNat)
    (limit : (r 1).toNat < 2 ^ 63)
    (runtime : Next.ErrorRuntime respond protect (Next.ErrorReadable p)
      ⟨btcdAMD64PushOnlyBase, r, f, m, fs⟩ (Next.frame (frame (r 4) - 8))
      (frame (r 4) - 8 - 8) (r 14) fs) :
    Outcome p protect respond (frame (r 4)) (readLE m (r 4) 8) (r 5) (r 14) fs (r 0) bytes m
      ⟨btcdAMD64PushOnlyBase, r, f, m, fs⟩ (isPushOnly bytes) := by
  have first := initial (f := f) (fs := fs) h scan (roomAtEntry h room) low high size disabled
    contents live
  exact loop_all h scan support room canonical bound fits limit rfl runtime 0 first

end BtcLean.Impl.ISA.X86.PushOnly
