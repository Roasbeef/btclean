import BtcLean.Impl.ISA.X86.PushOnlyIteration

/-!
  # Following a token in the linked x86-64 push-only scanner

  The invariant records memory immediately before CALL. The return
  link and the nested tokenizer's writes all lie inside the combined
  248-byte stack region.

  Checked claims:
  * The scanner first calls Next with a fresh tokenizer at byte zero.
  * A successful token read advances past the entire payload or
    returns false on the first opcode greater than OP_16.
-/

namespace BtcLean.Impl.ISA.X86.PushOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 readLE_store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.Scan (bottom frame initMemory Clear saved_caller initial_input
  outerSpan callSpan framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Script

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp ra bp g data fs : Word} {bytes rest : List UInt8} {pos cap : Nat} {origin : State}

/-- At the next tokenizer call the cursor is in bounds, the saved
caller is intact and the input bytes and opcode tables are live. -/
def Reached (p : Permissions) (sp ra bp g fs data : Word) (bytes : List UInt8)
    (cap : Nat) (m : Memory) (origin : State) (pos : Nat) : Prop :=
  ∃ (r : Nat → Word) (f : Flags) (heap : Memory),
    CheckedTrace p origin ⟨btcdAMD64NextBase, r, f,
      store64 heap (sp - 8) (btcdAMD64PushOnlyBase + 91), fs⟩ ∧
    r 4 = sp - 8 ∧ r 0 = sp + 8 ∧ r 14 = g ∧ r 46 = 0 ∧ r 47 = 0 ∧
    Framed m heap (bottom sp) 248 ∧ readLE heap (sp + 96) 8 = bp ∧
    readLE heap (sp + 104) 8 = ra ∧ pos ≤ bytes.length ∧
    Input heap (sp + 8) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap

/-- The initial stack check reaches Next with both saved words intact
and the local tokenizer positioned at the start of the script. -/
theorem initial (h : Access p (frame (r 4)) (r 14) (r 0) bytes)
    (scan : Mapped btcdAMD64PushOnlyBase btcdAMD64PushOnly m)
    (room : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (low : r 46 = 0) (high : r 47 = 0) (size : r 3 = word bytes.length)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 0 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase) :
    Reached p (frame (r 4)) (readLE m (r 4) 8) (r 5) (r 14) fs (r 0) bytes (r 1).toNat m
      ⟨btcdAMD64PushOnlyBase, r, f, m, fs⟩ 0 := by
  obtain ⟨_, ⟨pc, rs, flags, heap, tls⟩, path, dest, top, tok, tg, seg, lo, hi, mem⟩ :=
    start (f := f) (fs := fs) scan h.scan h.guard h.scanText.outer (outerSpan h.write)
      (callSpan h.write) room low high
  dsimp only at dest top tok tg seg lo hi mem
  subst pc tls heap
  obtain ⟨saved, link⟩ := saved_caller r m
  exact ⟨rs, flags, initMemory r m, path, top, tok, tg, lo, hi,
    fun a n off => framed r m a n (Clear.outer off), saved, link, Nat.zero_le _, initial_input
      r m bytes _ size (by simp [word]) h.toNextAccess.outerTables h.flag.outer
      disabled contents live⟩

/-- A successful read of a push reaches the tokenizer at the exact
remaining suffix. A larger opcode returns false without requiring
the remaining suffix to parse. -/
theorem consume {token : Token}
    (h : Access p sp g data bytes)
    (scan : Mapped btcdAMD64PushOnlyBase btcdAMD64PushOnly m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (room : (readLE m (g + 16) 8).toNat < (sp - 8).toNat)
    (canonical : ra.toNat < 2 ^ 47)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (reached : Reached p sp ra bp g fs data bytes cap m origin pos)
    (lt : pos < bytes.length)
    (read : Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)) :
    if bytes[pos].toNat ≤ 0x60 then
      ∃ i, pos < i ∧ rest = bytes.drop i ∧ Reached p sp ra bp g fs data bytes cap m origin i
    else
      Returns p origin (Returned sp ra bp g fs
        (fun out => Framed m out (bottom sp) 248) false) := by
  obtain ⟨rs, flags, heap, path, top, tok, thread, low, high, keep, saved, link,
    _, input⟩ := reached
  have shared := h.toNextAccess
  have loaded := (keep.mapped h.code next).afterStore 8 (btcdAMD64PushOnlyBase + 91) h.code.call
  have push := shared.push top tok thread low high loaded (shared.room keep room)
    (by rw [readLE_store64]; decide) (shared.pushed input) lt bound fits limit
  obtain ⟨_, ⟨pc, cur, cc, out, tls⟩, trace, _, ret, dest, rsp, _, tg, seg, lo, hi,
    yes, kept, _, report⟩ := Next.checked_of_read push flags fs read
  dsimp only at dest rsp tg seg lo hi yes kept report
  rw [top, readLE_store64] at dest
  rw [top, BitVec.sub_add_cancel] at rsp
  subst pc tls
  have result := path.trans (trace.tail ret)
  obtain ⟨stable, bpEq, raEq⟩ := shared.savedAfter top tok keep saved link kept
  rw [tok] at report
  obtain ⟨progress, suffixEq, ready, _, ptr, _⟩ := report
  rw [BitVec.add_assoc, (Token.read_consumes read).1] at ptr
  obtain ⟨_, t, test, branch⟩ := testOpcode (f := cc) (fs := fs) h
    (stable.mapped h.scanText scan) rsp bpEq raEq canonical (lo.trans low) (hi.trans high)
    yes bytes[pos] ptr ready.live
  have run := result.trans test
  by_cases small : bytes[pos].toNat ≤ 0x60
  · rw [ite_eq_left small] at branch ⊢
    obtain ⟨q, args, f', heap', tls'⟩ := t
    obtain ⟨addr, stack, obj, g', fs', l, u, mem⟩ := branch
    dsimp only at addr stack obj g' fs' l u mem
    subst q heap' tls'
    exact ⟨_, progress, suffixEq, args, f', out, run, stack, obj, g'.trans (tg.trans thread),
      l, u, stable, bpEq, raEq, Nat.sub_le _ _, ready⟩
  rw [ite_eq_right small] at branch ⊢
  obtain ⟨before, last, tail, dec, step, ⟨addr, sp', rbp, g', fs', ok, final⟩, l, u⟩ := branch
  exact ⟨before, last, run.trans tail, dec, step,
    ⟨addr, sp', rbp, g'.trans (tg.trans thread), fs', ok, by rwa [final]⟩, l, u⟩

end BtcLean.Impl.ISA.X86.PushOnly
