import BtcLean.Impl.ISA.X86.ScanReach

/-!
  # The checked x86-64 OP_SUCCESS return

  A prefix of ordinary tokens ends at OP_SUCCESS or an exhausted
  tokenizer. Reaching OP_SUCCESS does not require well-formed bytes
  after it. The malformed case uses separate runtime contracts.

  Checked claims:
  * On either ordinary endpoint the scanner restores its original
    caller and returns exactly the independent scan verdict.
  * Both paths preserve the script and all reads outside the shared
    stack region. They require no external runtime response.
-/

namespace BtcLean.Impl.ISA.X86.Scan

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead readLE_store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed found)
open BtcLean.Script

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp ra bp g data fs : Word} {bytes : List UInt8} {cap : Nat} {origin : State}

/-- The scanner's own guard admits entry whenever it admits the
nested call and the combined frame does not wrap. -/
theorem Access.callerRoom {rsp : Word} (h : Access p (frame rsp) g data bytes)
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

/-- The empty suffix leads to the checked stopped return from Next
and the scanner's own zero return to its saved caller. -/
theorem exhausted (h : Access p sp g data bytes)
    (scan : Mapped btcdAMD64ScanBase btcdAMD64Scan m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (room : (readLE m (g + 16) 8).toNat < (sp - 8).toNat)
    (canonical : ra.toNat < 2 ^ 47) (bound : bytes.length < 2 ^ 31)
    (reached : Reached p sp ra bp g fs data bytes cap m origin []) :
    Returns p origin (Restored sp ra bp g fs (fun out => Framed m out (bottom sp) 248 ∧
      readLE out (sp + 104) 8 = ra) false) := by
  obtain ⟨rs, flags, heap, pos, path, top, tok, thread, low, high, keep, saved, link,
    _, endOfScript, input⟩ := reached
  have done : bytes.length ≤ pos := by
    have empty := congrArg List.length endOfScript
    rw [List.length_drop, List.length_nil] at empty
    omega
  have loaded := (keep.mapped h.code next).afterStore 8 (btcdAMD64ScanBase + 95) h.code.call
  have slot := h.slot 112 (by decide)
  rw [(slotAddrs sp).1] at slot
  obtain ⟨_, ⟨pc, cur, cc, out, tls⟩, trace, _, ret, dest, rsp, _, tg, seg, lo, hi, zero, mem⟩ :=
    Next.checked_stopped rs flags (pushedMemory sp heap) fs (h.entry top tok thread) loaded
      (by rw [thread, top]; exact h.room keep room)
      (by rw [top, ← (slotAddrs sp).1]; exact DisjointRead.storeField h.code 112 8 (by decide))
      (by rw [top, tok]; exact slot.1)
      (by rw [top, pushedMemory, readLE_store64]; decide)
      (by rw [tok]; exact stopped_at_end (h.pushed input).view bound done)
  dsimp only at dest rsp tg seg lo hi zero mem
  rw [top, pushedMemory, readLE_store64] at dest
  rw [top, BitVec.sub_add_cancel] at rsp
  subst pc tls
  have kept : Next.Preserves rs (pushedMemory sp heap) out := by
    intro a n _ off _ _
    rw [mem]
    exact off.read_store _ _
  obtain ⟨stable, bpEq, raEq⟩ := savedAfter h top tok keep saved link kept
  obtain ⟨before, t, run, last, step, ⟨addr, stack, rbp, g', fs', value, final⟩, vector⟩ :=
    returnFalse (f := cc) (fs := fs) h (stable.mapped h.scanText scan) rsp bpEq raEq canonical
      (lo.trans low) (hi.trans high) zero
  exact ⟨before, t, (path.trans (trace.tail ret)).trans run, last, step, ⟨addr, stack, rbp,
    g'.trans (tg.trans thread), fs', value, by rw [final]; exact ⟨stable, raEq⟩⟩, vector⟩

/-- A checked scan through OP_SUCCESS or ordinary exhaustion returns
one exactly when the independent scan finds OP_SUCCESS. It restores the
caller's stack, RBP, goroutine, zero vector and FS base and preserves the script. -/
theorem returns_checked (h : Access p (frame (r 4)) (r 14) (r 0) bytes)
    (scan : Mapped btcdAMD64ScanBase btcdAMD64Scan m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (room : (readLE m (r 14 + 16) 8).toNat < (frame (r 4) - 8).toNat)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (low : r 46 = 0) (high : r 47 = 0) (size : r 3 = word bytes.length)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 0 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 1).toNat)
    (limit : (r 1).toNat < 2 ^ 63) (valid : OpSuccessScan.scan bytes ≠ .malformed) :
    Returns p ⟨btcdAMD64ScanBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 0 = (if found bytes then 1 else 0) ∧
      (t.regs 0 = 1 ↔ OpSuccessScan.scan bytes = .found) ∧
      Framed m t.mem (bottom (frame (r 4))) 248 ∧
      readLE t.mem (r 4) 8 = readLE m (r 4) 8 ∧
      ∀ i, ∀ hi : i < bytes.length, t.mem (r 0 + word i) = bytes[i].toBitVec) := by
  have first := initial (f := f) (fs := fs) h scan (h.callerRoom room) low high size disabled
    contents live
  obtain ⟨suffix, path, stop⟩ :=
    (OpSuccessScan.scan_eq_iff bytes (OpSuccessScan.scan bytes)).mp rfl
  have reached := reach_suffix h scan next room canonical bound fits limit first path
  have result : Returns p ⟨btcdAMD64ScanBase, r, f, m, fs⟩
      (Restored (frame (r 4)) (readLE m (r 4) 8) (r 5) (r 14) fs
        (fun out => Framed m out (bottom (frame (r 4))) 248 ∧
          readLE out (frame (r 4) + 104) 8 = readLE m (r 4) 8) (found bytes)) := by
    unfold found
    cases outcome : OpSuccessScan.scan bytes with
    | malformed => exact (valid outcome).elim
    | exhausted =>
      rw [outcome] at stop
      cases suffix with
      | nil => exact exhausted h scan next room canonical bound reached
      | cons => exact False.elim stop
    | found =>
      rw [outcome] at stop
      cases suffix with
      | nil => exact False.elim stop
      | cons op tail =>
        change isOpSuccess op = true at stop
        have read : ISA.Scan.read (op :: tail) = some (⟨op, []⟩, tail) :=
          read_of_isOpSuccess stop tail
        have hit := consume h scan next room canonical bound fits limit reached read
        rw [ite_eq_left stop] at hit
        exact hit
  obtain ⟨before, t, run, last, step, ⟨addr, stack, rbp, g', fs', value, stable, kept⟩, lo, hi⟩ :=
    result
  have saved : r 4 = frame (r 4) + 104 := by
    simp [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have restored : frame (r 4) + 112 = r 4 + 8 := by
    simp [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  refine ⟨before, t, run, last, step, addr, stack.trans restored, rbp, g', fs', lo, hi, value,
    ?_, stable, by rwa [← saved] at kept,
    fun i hi => (Framed.byte stable h.tables.1 hi).trans (contents i hi)⟩
  rw [value, found]
  by_cases hit : OpSuccessScan.scan bytes = .found <;> simp [hit]

end BtcLean.Impl.ISA.X86.Scan
