import BtcLean.Impl.ISA.X86.ScanIteration

/-!
  # Each reached x86-64 scanner call

  Keep the memory before CALL in the invariant. The pushed link, saved
  RBP, receiver spill and record slot all lie inside the same 248-byte
  stack region. The input relation survives the CALL itself.

  Checked claims:
  * The prologue supplies the invariant at byte zero.
  * Every ordinary token reaches Next on the exact remaining suffix.
  * An OP_SUCCESS returns immediately, independent of that suffix.
-/

namespace BtcLean.Impl.ISA.X86.Scan

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead readLE_store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Script

set_option maxRecDepth 16384

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word} {f : Flags}
  {sp ra bp g data fs : Word} {bytes suffix rest : List UInt8} {cap : Nat} {origin : State}

/-- Memory after the scanner pushes the link to its low-byte test. -/
def pushedMemory (sp : Word) (heap : Memory) : Memory :=
  store64 heap (sp - 8) (btcdAMD64ScanBase + 95)

/-- The scanner has called Next with the local tokenizer at the correct
cursor. The saved caller words and all reads outside both frames are intact. -/
def Reached (p : Permissions) (sp ra bp g fs data : Word) (bytes : List UInt8)
    (cap : Nat) (m : Memory) (origin : State) (suffix : List UInt8) : Prop :=
  ∃ (r : Nat → Word) (f : Flags) (heap : Memory) (pos : Nat),
    CheckedTrace p origin ⟨btcdAMD64NextBase, r, f, pushedMemory sp heap, fs⟩ ∧
    r 4 = sp - 8 ∧ r 0 = sp + 8 ∧ r 14 = g ∧ r 46 = 0 ∧ r 47 = 0 ∧
    Framed m heap (bottom sp) 248 ∧ readLE heap (sp + 96) 8 = bp ∧
    readLE heap (sp + 104) 8 = ra ∧ pos ≤ bytes.length ∧ suffix = bytes.drop pos ∧
    Input heap (sp + 8) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap

/-- The initial stack check reaches Next with both saved words intact
and the local tokenizer positioned at the start of the script. -/
theorem initial (h : Access p (frame (r 4)) (r 14) (r 0) bytes)
    (scan : Mapped btcdAMD64ScanBase btcdAMD64Scan m)
    (room : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (low : r 46 = 0) (high : r 47 = 0) (size : r 3 = word bytes.length)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 0 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase) :
    Reached p (frame (r 4)) (readLE m (r 4) 8) (r 5) (r 14) fs (r 0) bytes (r 1).toNat m
      ⟨btcdAMD64ScanBase, r, f, m, fs⟩ bytes := by
  obtain ⟨_, ⟨pc, rs, flags, heap, tls⟩, path, dest, top, tok, tg, seg, lo, hi, mem⟩ :=
    start (f := f) (fs := fs) scan h.scan h.guard h.scanText.outer (outerSpan h.write)
      (callSpan h.write) room low high
  dsimp only at dest top tok tg seg lo hi mem
  subst pc tls heap
  obtain ⟨saved, link⟩ := saved_caller r m
  exact ⟨rs, flags, initMemory r m, 0, path, top, tok, tg, lo, hi,
    fun a n off => framed r m a n (Clear.outer off), saved, link, Nat.zero_le _, rfl,
    initial_input r m bytes _ size (by simp [word]) h.outerTables h.flag.outer
      disabled contents live⟩

/-- Next sees the original stack guard even after the call pushed a link. -/
theorem Access.room (h : Access p sp g data bytes)
    (keep : Framed m heap (bottom sp) 248)
    (room : (readLE m (g + 16) 8).toNat < (sp - 8).toNat) :
    (readLE (pushedMemory sp heap) (g + 16) 8).toNat < (sp - 8).toNat := by
  rw [pushedMemory, h.safe.call.read_store, keep _ _ h.safe]
  exact room

/-- The checked tokenizer's writes and the return-address push preserve
the scanner's saved RBP, return PC and every read outside both frames. -/
theorem savedAfter (h : Access p sp g data bytes)
    (top : r 4 = sp - 8) (tok : r 0 = sp + 8)
    (keep : Framed m heap (bottom sp) 248) (saved : readLE heap (sp + 96) 8 = bp)
    (link : readLE heap (sp + 104) 8 = ra) (kept : Next.Preserves r (pushedMemory sp heap) out) :
    Framed m out (bottom sp) 248 ∧ readLE out (sp + 96) 8 = bp ∧
      readLE out (sp + 104) 8 = ra := by
  unfold Next.Preserves at kept
  rw [top, tok] at kept
  obtain ⟨base, recordSlot, _⟩ := slotAddrs sp
  have same (a : Word) (n : Nat) (off : (Next.writes (sp - 8) (sp + 8)).Away a n) :
      readLE out a n = readLE (pushedMemory sp heap) a n := by
    have frame : DisjointRead (bottom sp) 120 a n := off.1
    refine kept _ _ off.2.2 ?_ off.2.1 ?_
    · rw [← base]
      exact DisjointRead.storeField frame 112 8 (by decide)
    · rw [← recordSlot]
      exact DisjointRead.storeField frame 80 8 (by decide)
  have nested : (Next.writes (sp - 8) (sp + 8)).Preserves
      (fun x => x.toNat < 2 ^ 47 ∧ p.readable x) (pushedMemory sp heap) out :=
    fun a n _ off => same a n off
  have read := outerSpan h.read
  refine ⟨?_, (saved_after nested (read.field 96 8 (by decide)) (.inl rfl)).trans saved,
    (saved_after nested (read.field 104 8 (by decide)) (.inr rfl)).trans link⟩
  intro a n off
  rw [same _ _ (Clear.nested off), pushedMemory, (Clear.call off).read_store, keep _ _ off]

/-- A successful token read either returns one through the scanner's
saved link or reaches Next on the exact suffix. The opcode determines
which of these two outcomes occurs. -/
theorem consume {token : Token}
    (h : Access p sp g data bytes)
    (scan : Mapped btcdAMD64ScanBase btcdAMD64Scan m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (room : (readLE m (g + 16) 8).toNat < (sp - 8).toNat)
    (canonical : ra.toNat < 2 ^ 47)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (reached : Reached p sp ra bp g fs data bytes cap m origin suffix)
    (read : ISA.Scan.read suffix = some (token, rest)) :
    if isOpSuccess token.opcode then
      Returns p origin (Returned sp ra bp g fs (fun out => Framed m out (bottom sp) 248) true)
    else Reached p sp ra bp g fs data bytes cap m origin rest := by
  obtain ⟨rs, flags, heap, pos, path, top, tok, thread, low, high, keep, saved, link,
    _, rfl, input⟩ := reached
  have lt : pos < bytes.length := by
    by_contra bad
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt bad), ISA.Scan.read] at read
    contradiction
  rw [read_at lt] at read
  have loaded := (keep.mapped h.code next).afterStore 8 (btcdAMD64ScanBase + 95) h.code.call
  have push := h.push top tok thread low high loaded (h.room keep room)
    (readLE_store64 ..) (h.pushed input) lt bound fits limit
  obtain ⟨_, ⟨pc, cur, cc, out, tls⟩, trace, _, ret, dest, rsp, _, tg, seg, lo, hi,
    yes, kept, _, report⟩ := Next.checked_of_read push flags fs read
  dsimp only at dest rsp tg seg lo hi yes kept report
  rw [top, readLE_store64] at dest
  rw [top, BitVec.sub_add_cancel] at rsp
  subst pc tls
  have result := path.trans (trace.tail ret)
  obtain ⟨stable, bpEq, raEq⟩ := savedAfter h top tok keep saved link kept
  rw [tok] at report
  obtain ⟨_, suffixEq, ready, _, ptr, _⟩ := report
  rw [BitVec.add_assoc] at ptr
  obtain ⟨_, t, test, branch⟩ := testSuccess (f := cc) (fs := fs) h
    (stable.mapped h.scanText scan) rsp bpEq raEq canonical yes token.opcode ptr ready.live
  have run := result.trans test
  by_cases hit : isOpSuccess token.opcode = true
  · rw [ite_eq_left hit] at branch ⊢
    obtain ⟨before, last, path', dec, step, addr, sp', rbp, g', fs', ok, final⟩ := branch
    exact ⟨before, last, run.trans path', dec, step, addr, sp', rbp, g'.trans (tg.trans thread),
      fs', ok, by rwa [final]⟩
  rw [ite_eq_right hit] at branch ⊢
  obtain ⟨q, args, f', heap', tls'⟩ := t
  obtain ⟨addr, stack, obj, g', fs', l, u, mem⟩ := branch
  dsimp only at addr stack obj g' fs' l u mem
  subst q heap' tls'
  exact ⟨args, f', out, _, run, stack, obj, g'.trans (tg.trans thread), l.trans (lo.trans low),
    u.trans (hi.trans high), stable, bpEq, raEq, Nat.sub_le _ _, suffixEq, ready⟩

/-- A prefix of ordinary whole tokens reaches Next at the cursor for
its remaining suffix. No runtime response occurs along the way. -/
theorem reach_suffix (h : Access p sp g data bytes)
    (scan : Mapped btcdAMD64ScanBase btcdAMD64Scan m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (room : (readLE m (g + 16) 8).toNat < (sp - 8).toNat)
    (canonical : ra.toNat < 2 ^ 47)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (start : Reached p sp ra bp g fs data bytes cap m origin bytes)
    (path : Relation.ReflTransGen OpSuccessScan.PassesToken bytes suffix) :
    Reached p sp ra bp g fs data bytes cap m origin suffix := by
  induction path with
  | refl => exact start
  | tail _ step ih =>
    rename_i before after _
    cases before with
    | nil => exact False.elim step
    | cons op tail =>
      obtain ⟨skip, token, parsed⟩ := step
      have thru := consume h scan next room canonical bound fits limit ih
        (by rw [ISA.Scan.read]; exact parsed : ISA.Scan.read (op :: tail) = some (token, after))
      rw [(Token.read_consumes parsed).1, skip] at thru
      exact thru

end BtcLean.Impl.ISA.X86.Scan
