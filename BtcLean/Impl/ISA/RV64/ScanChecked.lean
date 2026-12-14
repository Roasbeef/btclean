import BtcLean.Impl.ISA.RV64.ScanIteration

/-!
  # The checked RV64 ScriptHasOpSuccess loop

  A successful read always advances to a shorter suffix. The scanner
  tests each opcode before requesting another read, so bytes after an
  early OP_SUCCESS need not form a complete script.

  Checked claims:
  * The permission-checked scanner returns one on the first OP_SUCCESS.
    It returns zero when the independent scan exhausts the input.
  * With the write barrier off, neither case needs any runtime calls.
  * The caller's link, stack, goroutine and every read outside the
    combined stack frame survive all iterations.
-/

namespace BtcLean.Impl.ISA.RV64.Scan

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed found)
open BtcLean.Script

set_option maxRecDepth 16384

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word}
  {sp ra g data : Word} {bytes : List UInt8} {pos cap : Nat}

private theorem savedAfter (stack : r 2 = sp) (tok : r 10 = sp + 16)
    (frame : Framed m heap (Next.frame sp) 224) (saved : readLE heap sp 8 = ra)
    (kept : Next.Preserves r heap out) :
    Framed m out (Next.frame sp) 224 ∧ readLE out sp 8 = ra := by
  unfold Next.Preserves at kept
  rw [stack, tok] at kept
  have same (a : Word) (n : Nat) (safe : (Next.writes sp (sp + 16)).Away a n) :
      readLE out a n = readLE heap a n :=
    kept _ _ safe.2.2 (fun i hi => le_trans (by decide : 8 ≤ 104) (safe.1 i hi)) safe.2.1
  exact ⟨fun a n clear => (same a n (Clear.nested clear)).trans (frame a n clear),
    (same _ _ (caller_away sp)).trans saved⟩

private theorem nextToken (lt : pos < bytes.length)
    (valid : OpSuccessScan.scan (bytes.drop pos) ≠ .malformed) :
    ∃ token rest, Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest) ∧
      OpSuccessScan.scan (bytes.drop pos) =
        if isOpSuccess token.opcode then .found else OpSuccessScan.scan rest := by
  rw [List.drop_eq_getElem_cons lt] at valid ⊢
  rw [OpSuccessScan.scan]
  by_cases hit : isOpSuccess bytes[pos] = true
  · exact ⟨_, _, read_of_isOpSuccess hit _, by simp [hit]⟩
  rw [ite_eq_right hit]
  cases h : Token.read bytes[pos] (bytes.drop (pos + 1)) with
  | none => exact (valid ((OpSuccessScan.scan_eq_iff _ _).mpr ⟨_, .refl, h⟩)).elim
  | some pair =>
    obtain ⟨token, rest⟩ := pair
    refine ⟨token, rest, rfl, ?_⟩
    simp [(Token.read_consumes h).1, hit]

private theorem loop (access : Access p sp g data bytes)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (room : (readLE m (g + 16) 8).toNat < sp.toNat) (even : ra &&& ~~~1 = ra)
    (pos : Nat) (r : Nat → Word) (heap : Memory)
    (scan : Mapped btcdRV64ScanBase btcdRV64Scan heap)
    (next : Mapped btcdRV64NextBase btcdRV64Next heap)
    (stack : r 2 = sp) (arg : r 5 = sp + 16) (thread : r 27 = g)
    (frame : Framed m heap (Next.frame sp) 224) (saved : readLE heap sp 8 = ra)
    (input : Input heap (sp + 16) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap) (valid : OpSuccessScan.scan (bytes.drop pos) ≠ .malformed) :
    Returns p ⟨btcdRV64ScanBase + 106, r, heap⟩
      (Returned sp ra g (fun out => Framed m out (Next.frame sp) 224)
        (found (bytes.drop pos))) := by
  obtain ⟨⟨pc, args, cur⟩, start, dest, link, top, tok, goroutine, mem⟩ :=
    callNext access.scan scan arg
  dsimp only at dest link top tok goroutine mem
  subst pc cur
  apply Returns.prepend start
  have spEq := top.trans stack
  have gEq := goroutine.trans thread
  have h : Access p sp (args 27) data bytes := by rwa [gEq]
  have space : (readLE heap (args 27 + 16) 8).toNat < sp.toNat := by
    rw [gEq, frame _ _ access.safe]
    exact room
  by_cases lt : pos < bytes.length
  · obtain ⟨token, rest, parsed, outcome⟩ := nextToken lt valid
    have push := h.push link spEq tok next space input lt bound fits limit
    obtain ⟨_, ⟨pc, rs, out⟩, path, _, ret, addr, _, rsp, tg, yes, kept, _, report⟩ :=
      Next.checked_of_read push parsed
    dsimp only at addr rsp tg yes kept report
    rw [link] at addr
    subst pc
    have trace := path.tail ret
    have mapped := CheckedTrace.mapped trace scan access.scan.2
    have again := CheckedTrace.mapped trace next access.next.2
    apply Returns.prepend trace
    obtain ⟨stable, caller⟩ := savedAfter spEq tok frame saved kept
    rw [tok] at report
    obtain ⟨progress, suffix, ready, _, ptr, _⟩ := report
    rw [BitVec.add_assoc] at ptr
    apply testSuccess access mapped (rsp.trans spEq) caller even yes token.opcode ptr ready.live
    · intro success t done
      rw [ite_eq_left success] at outcome
      rw [found, outcome]
      obtain ⟨ret, sp', link', g', value, final⟩ := done
      exact ⟨ret, sp', link', g'.trans (tg.trans gEq), value, by rwa [final]⟩
    · intro miss cur s a g'
      rw [ite_eq_right miss, suffix] at outcome
      rw [outcome] at valid
      unfold found
      rw [outcome]
      exact loop access bound fits limit room even (bytes.length - rest.length)
        cur out mapped again s a (g'.trans (tg.trans gEq)) stable caller ready valid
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
  obtain ⟨before, t, path', last, step, back, sp', link', g', value, final⟩ :=
    returnFalse access loaded (rsp.trans spEq) caller even zero
  rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt lt), found, OpSuccessScan.scan]
  exact ⟨before, t, path', last, step, back, sp', link', g'.trans (tg.trans gEq), value,
    by rwa [final]⟩
termination_by bytes.length - pos
decreasing_by omega

/-- On return the scanner restores the caller's link, stack and goroutine,
reports exactly the independent OP_SUCCESS verdict and preserves both
the original script and reads outside the combined stack frame. -/
def CheckedResult (sp : Word) (r : Nat → Word) (m : Memory) (bytes : List UInt8)
    (t : State) : Prop :=
  t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
  t.regs 10 = (if found bytes then 1 else 0) ∧
  (t.regs 10 = 1 ↔ OpSuccessScan.scan bytes = .found) ∧
  Framed m t.mem (Next.frame sp) 224 ∧
  ∀ i, ∀ hi : i < bytes.length, t.mem (r 10 + word i) = bytes[i].toBitVec

/-- A represented script that reaches OP_SUCCESS or exhaustion before a
failed read returns through the linked scanner's RET with its Lean verdict.
The write barrier is off and the stack suffices for every Next call. -/
theorem returns_checked (access : Access p sp (r 27) (r 10) bytes)
    (scan : Mapped btcdRV64ScanBase btcdRV64Scan m)
    (next : Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : r 2 = sp + 104) (size : r 11 = word bytes.length) (even : r 1 &&& ~~~1 = r 1)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 10 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 12).toNat)
    (limit : (r 12).toNat < 2 ^ 63) (valid : OpSuccessScan.scan bytes ≠ .malformed) :
    Returns p ⟨btcdRV64ScanBase, r, m⟩ (CheckedResult sp r m bytes) := by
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
  obtain ⟨before, t, run, ret, step, dest, rsp, link, g', value, frame⟩ :=
    loop access bound fits limit room even 0 cur _ mapped loaded top arg thread stable
      (saved_caller sp r m) init (by simpa using valid)
  rw [List.drop_zero] at value
  refine ⟨before, t, path.trans run, ret, step, dest, link, rsp.trans stack.symm, g', value,
    ?_, frame, fun i hi => (Framed.byte frame access.tables.1 hi).trans (contents i hi)⟩
  rw [value, found]
  by_cases hit : OpSuccessScan.scan bytes = .found <;> simp [hit]

end BtcLean.Impl.ISA.RV64.Scan
