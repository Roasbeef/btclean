import BtcLean.Impl.ISA.RV64.ScanChecked
import BtcLean.Impl.ISA.RV64.NextFailureAccess

/-!
  # Reaching the failed read in the RV64 OP_SUCCESS scanner

  The independent malformed verdict identifies a prefix of whole
  ordinary tokens and then a truncated push. Each token in that prefix
  executes one checked Next return and skips the scanner's early exit.

  Checked claims:
  * The scanner reaches the actual failed cursor without a runtime call.
  * Its stack, caller link, script and live tables remain available.
-/

namespace BtcLean.Impl.ISA.RV64.Scan

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Script

set_option maxRecDepth 16384

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp ra g data : Word} {bytes suffix rest : List UInt8} {cap : Nat}
  {protect : Word → Prop} {origin : State}

private theorem miss (h : Access p sp g data bytes)
    (mapped : Mapped btcdRV64ScanBase btcdRV64Scan m) (stack : r 2 = sp)
    (yes : r 10 = 1) (op : UInt8) (ptr : readLE m (sp + 56) 8 = record btcdRV64OpcodesBase op)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (skip : isOpSuccess op = false) :
    CheckedArrives p ⟨btcdRV64ScanBase + 112, r, m⟩ (fun t =>
      t.pc = btcdRV64NextBase ∧ t.regs 1 = btcdRV64ScanBase + 112 ∧ t.regs 2 = sp ∧
      t.regs 10 = sp + 16 ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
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
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, stack, by simp [put_apply, stack], rfl, rfl⟩

private def Reached (p : Permissions) (protect : Word → Prop) (sp ra g data : Word)
    (bytes : List UInt8) (cap : Nat) (m : Memory) (origin : State) (suffix : List UInt8) : Prop :=
  ∃ r heap, CheckedTrace p origin ⟨btcdRV64NextBase, r, heap⟩ ∧
    r 1 = btcdRV64ScanBase + 112 ∧ r 2 = sp ∧ r 10 = sp + 16 ∧ r 27 = g ∧
    Ready protect sp ra data bytes cap m suffix heap

private theorem advance (access : Access p sp g data bytes)
    (layout : Layout protect p.readable m sp data g bytes.length)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (reached : Reached p protect sp ra g data bytes cap m origin suffix)
    (step : OpSuccessScan.PassesToken suffix rest) :
    Reached p protect sp ra g data bytes cap m origin rest := by
  obtain ⟨args, heap, path, link, stack, tok, thread, keep, saved, pos, le, rfl, input⟩ := reached
  have lt : pos < bytes.length := by
    by_contra bad
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt bad)] at step
    exact step
  rw [List.drop_eq_getElem_cons lt] at step
  obtain ⟨skip, token, parsed⟩ := step
  have h : Access p sp (args 27) data bytes := by rwa [thread]
  have room : (readLE heap (args 27 + 16) 8).toNat < sp.toNat := by
    rw [thread, keep _ _ layout.guard layout.guardSafe]
    exact layout.stack
  have code := (layout.current keep).code.1
  have push := h.push link stack tok code room input lt bound fits limit
  obtain ⟨_, ⟨pc, cur, out⟩, run, _, ret, addr, _, rsp, tg, yes, kept, _, report⟩ :=
    Next.checked_of_read push parsed
  dsimp only at addr rsp tg yes kept report
  rw [link] at addr
  subst pc
  unfold Next.Preserves at kept
  rw [stack, tok] at kept
  have nested : (Next.writes sp (sp + 16)).Preserves protect heap out :=
    fun _ _ _ safe => kept _ _ safe.2.2
      (fun i hi => le_trans (by decide : 8 ≤ 104) (safe.1 i hi)) safe.2.1
  have stable : Keep protect sp m out :=
    Outside.next keep nested (fun _ _ safe => Clear.nested safe)
  have caller := (nested _ _ layout.caller (caller_away sp)).trans saved
  have mapped := Outside.mapped stable layout.protectedScan layout.scanText layout.scan
  rw [tok] at report
  obtain ⟨_, suffixEq, ready, _, ptr, _⟩ := report
  rw [BitVec.add_assoc] at ptr
  obtain ⟨⟨pc, rs, tail⟩, trace, dest, back, top, receiver, g', mem⟩ :=
    miss access mapped (rsp.trans stack) yes token.opcode ptr ready.live
      (by rw [(Token.read_consumes parsed).1]; exact skip)
  dsimp only at dest back top receiver g' mem
  subst pc tail
  exact ⟨rs, out, (path.trans (run.tail ret)).trans trace, back, top, receiver,
    g'.trans (tg.trans thread), stable, caller, _, Nat.sub_le _ _, suffixEq, ready⟩

/-- A malformed scan reaches a live call at a failed cursor. Every
earlier token has already been processed by checked instructions. -/
theorem reach_malformed (access : Access p sp (r 27) (r 10) bytes)
    (layout : Layout protect p.readable m sp (r 10) (r 27) bytes.length)
    (stack : r 2 = sp + 104) (size : r 11 = word bytes.length)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 10 + word i) = bytes[i].toBitVec)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 12).toNat)
    (limit : (r 12).toNat < 2 ^ 63) (invalid : OpSuccessScan.scan bytes = .malformed) :
    ∃ (args : Nat → Word) (heap : Memory) (pos : Nat) (_lt : pos < bytes.length),
      CheckedTrace p ⟨btcdRV64ScanBase, r, m⟩ ⟨btcdRV64NextBase, args, heap⟩ ∧
      args 1 = btcdRV64ScanBase + 112 ∧ args 2 = sp ∧ args 10 = sp + 16 ∧ args 27 = r 27 ∧
      Keep protect sp m heap ∧ readLE heap sp 8 = r 1 ∧
      Input heap (sp + 16) (r 10) btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
        btcdRV64Barrier bytes pos (r 12).toNat ∧
      Token.read bytes[pos] (bytes.drop (pos + 1)) = none := by
  let atNext := Reached p protect sp (r 1) (r 27) (r 10) bytes (r 12).toNat m
    ⟨btcdRV64ScanBase, r, m⟩
  have initial : atNext bytes := by
    have space : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat := by
      have safe := access.write.1
      have room := layout.stack
      rw [stack, BitVec.toNat_add]
      change _ < (sp.toNat + 104) % 2 ^ 64
      omega
    have origin : r 2 + (-104) = sp := by
      rw [stack, BitVec.add_assoc]
      exact BitVec.add_zero _
    obtain ⟨⟨pc, cur, heap⟩, path, atPC, top, arg, thread, mem⟩ :=
      start layout.scan access origin space
    dsimp only at atPC top arg thread mem
    subst pc heap
    have mapped := CheckedTrace.mapped path layout.scan access.scan.2
    obtain ⟨⟨dest, args, out⟩, trace, next, link, rsp, tok, tg, same⟩ :=
      callNext access.scan mapped arg
    dsimp only at next link rsp tok tg same
    subst dest out
    have first := initial_input sp r m bytes (r 12).toNat size (by simp [word])
      access.outerTables access.flag.outer disabled contents (layout.live (fun _ _ _ _ => rfl))
    exact ⟨args, _, path.trans trace, link, rsp.trans top, tok, tg.trans thread,
      Outside.initial (framed sp r m) (fun _ _ off => Clear.outer off),
      saved_caller sp r m, 0, Nat.zero_le _, rfl, first⟩
  obtain ⟨suffix, prefixPath, stop⟩ := (OpSuccessScan.scan_eq_iff bytes _).mp invalid
  have active : atNext suffix := by
    clear stop
    induction prefixPath with
    | refl => exact initial
    | tail _ step ih => exact advance access layout bound fits limit ih step
  obtain ⟨args, heap, path, link, top, tok, tg, keep, saved, pos, _, rfl, input⟩ := active
  have lt : pos < bytes.length := by
    by_contra bad
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt bad)] at stop
    exact stop
  rw [List.drop_eq_getElem_cons lt] at stop
  exact ⟨args, heap, pos, lt, path, link, top, tok, tg, keep, saved, input, stop⟩

end BtcLean.Impl.ISA.RV64.Scan
