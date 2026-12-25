import BtcLean.Impl.ISA.RV64.ScanChecked

/-!
  # The OP_SUCCESS scan of any script on RV64

  ScriptHasOpSuccess reads a script opcode by opcode. The scan stops at the first
  OP_SUCCESS, at the end of the script, or at a push without enough bytes.

  Checked claims:
  * Every run returns the verdict of the independent scan, or it reaches the
    call of the tokenizer for the push without enough bytes.
  * The word at the stack pointer of the caller is unchanged in both cases.
-/

namespace BtcLean.Impl.ISA.RV64.Scan

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed found)
open BtcLean.Script

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp ra g data : Word} {bytes : List UInt8} {cap : Nat}

/-- One token decides the scan or leaves it to the rest of the script. -/
private theorem scan_read {pos : Nat} {token : Token} {rest : List UInt8}
    (lt : pos < bytes.length)
    (parsed : Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)) :
    OpSuccessScan.scan (bytes.drop pos) =
      if isOpSuccess token.opcode then .found else OpSuccessScan.scan rest := by
  rw [List.drop_eq_getElem_cons lt, OpSuccessScan.scan, (Token.read_consumes parsed).1]
  by_cases hit : isOpSuccess bytes[pos] = true
  · simp [hit]
  · rw [ite_eq_right hit, ite_eq_right hit]
    split <;> simp_all

/-- Another opcode leads to the next call. -/
private theorem advance (h : Access p sp g data bytes)
    (mapped : Mapped btcdRV64ScanBase btcdRV64Scan m) (stack : r 2 = sp)
    (yes : r 10 = 1) (op : UInt8) (ptr : readLE m (sp + 56) 8 = record btcdRV64OpcodesBase op)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (skip : isOpSuccess op = false) :
    CheckedArrives p ⟨btcdRV64ScanBase + 112, r, m⟩ (fun t =>
      t.pc = btcdRV64ScanBase + 106 ∧ t.regs 2 = sp ∧ t.regs 5 = sp + 16 ∧ t.regs 27 = r 27 ∧
      t.mem = m) := by
  have ex := h.scan
  rv_block mapped
  rw [yes, ite_eq_right (by decide)]
  rv_block mapped
  have addr : btcdRV64ScanBase + (120#64 + (2#64 + (4#64 + (0x746000 + (-1774))))) =
      btcdRV64SuccessBase := by decide
  obtain ⟨opcode, _, flag⟩ := live.2 op
  rw [stack, ptr, addr, readByte m (record _ _), opcode,
    BitVec.add_comm _ btcdRV64SuccessBase, readByte, flag, skip]
  refine ⟨Spend.rvSlot h.read h.aligned (by decide) (by decide) (by decide),
    h.opcode op, h.hit op, ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped 106
  exact ⟨_, .refl, rfl, stack, by simp [put_apply, stack], rfl, rfl⟩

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
  t.pc = btcdRV64NextBase ∧ t.regs 1 = btcdRV64ScanBase + 112 ∧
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
    (scan : Mapped btcdRV64ScanBase btcdRV64Scan heap)
    (next : Mapped btcdRV64NextBase btcdRV64Next heap)
    (stack : r 2 = sp) (arg : r 5 = sp + 16) (thread : r 27 = g)
    (frame : Framed m heap (Next.frame sp) 224) (saved : readLE heap sp 8 = ra)
    (atEntry : readLE heap (sp + 104) 8 = readLE m (sp + 104) 8)
    (input : Input heap (sp + 16) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap) :
    Returns p ⟨btcdRV64ScanBase + 106, r, heap⟩
      (Returned sp ra g (fun out => Framed m out (Next.frame sp) 224 ∧
        readLE out (sp + 104) 8 = readLE m (sp + 104) 8)
        (found (bytes.drop pos))) ∨
    OpSuccessScan.scan (bytes.drop pos) = .malformed ∧
      CheckedArrives p ⟨btcdRV64ScanBase + 106, r, heap⟩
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
      rw [List.drop_eq_getElem_cons lt, OpSuccessScan.scan]
      have hit : isOpSuccess bytes[pos] = false := by
        by_contra yes
        rw [read_of_isOpSuccess (by simpa using yes)] at parsed
        cases parsed
      rw [ite_eq_right (by simp [hit])]
      split
      · rfl
      · rename_i more
        rw [parsed] at more
        cases more
    | some pair =>
      obtain ⟨token, rest⟩ := pair
      have outcome := scan_read lt parsed
      have push := h.push link spEq tok next space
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
      by_cases hit : isOpSuccess token.opcode = true
      · left
        rw [ite_eq_left hit] at outcome
        apply Returns.prepend (start.trans trace)
        apply testSuccess access mapped (rsp.trans spEq) caller even yes token.opcode ptr ready.live
        · intro _ t done
          rw [found, outcome]
          obtain ⟨ret, sp', link', g', value, final⟩ := done
          exact ⟨ret, sp', link', g'.trans (tg.trans gEq), value,
            by rw [final]; exact ⟨stable, keepIncoming spEq tok atEntry kept⟩⟩
        · intro miss
          exact (miss hit).elim
      rw [ite_eq_right hit, suffix] at outcome
      obtain ⟨⟨pc, cur, heap'⟩, path', addr', s, a, g', same⟩ :=
        advance access mapped (rsp.trans spEq) yes token.opcode ptr ready.live
          (Bool.eq_false_iff.mpr hit)
      dsimp only at addr' s a g' same
      subst pc heap'
      have prefixPath := (start.trans trace).trans path'
      unfold found
      rw [outcome]
      rcases loop access bound fits limit room even (bytes.length - rest.length)
          cur out mapped again s a (g'.trans (tg.trans gEq)) stable caller
          (keepIncoming spEq tok atEntry kept) ready with done | ⟨bad, t, restPath, stop⟩
      · exact .inl (Returns.prepend prefixPath done)
      · exact .inr ⟨bad, t, prefixPath.trans restPath, stop⟩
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
  obtain ⟨before, t, path', last, step, back, sp', link', g', value, final⟩ :=
    returnFalse access loaded (rsp.trans spEq) caller even zero
  rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt lt), found, OpSuccessScan.scan]
  exact ⟨before, t, path', last, step, back, sp', link', g'.trans (tg.trans gEq), value,
    by rw [final]; exact ⟨stable, keepIncoming spEq tok atEntry kept⟩⟩
termination_by bytes.length - pos
decreasing_by omega

/-- On any script the scanner returns the verdict of the independent scan, or it
reaches the call for the push without enough bytes. -/
theorem reachOrReturn (access : Access p sp (r 27) (r 10) bytes)
    (scan : Mapped btcdRV64ScanBase btcdRV64Scan m)
    (next : Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : r 2 = sp + 104) (size : r 11 = word bytes.length) (even : r 1 &&& ~~~1 = r 1)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 10 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 12).toNat)
    (limit : (r 12).toNat < 2 ^ 63) :
    Returns p ⟨btcdRV64ScanBase, r, m⟩ (fun t =>
      CheckedResult sp r m bytes t ∧ readLE t.mem (r 2) 8 = readLE m (r 2) 8) ∨
    OpSuccessScan.scan bytes = .malformed ∧ CheckedArrives p ⟨btcdRV64ScanBase, r, m⟩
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
    thread stable (saved_caller sp r m) (incomingLink sp r m) init
  rw [List.drop_zero] at either
  rcases either with done | ⟨bad, t, run, stop⟩
  · left
    obtain ⟨before, t, run, ret, step, dest, rsp, link, g', value, frame, incoming⟩ := done
    refine ⟨before, t, path.trans run, ret, step, ?_, by rwa [stack]⟩
    refine ⟨dest, link, rsp.trans stack.symm, g', value, ?_, frame,
      fun i hi => (Framed.byte frame access.tables.1 hi).trans (contents i hi)⟩
    rw [value]
    by_cases hit : OpSuccessScan.scan bytes = .found <;> simp [found, hit]
  exact .inr ⟨bad, t, path.trans run, stop⟩

end BtcLean.Impl.ISA.RV64.Scan
