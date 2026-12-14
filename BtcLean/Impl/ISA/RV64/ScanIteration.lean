import BtcLean.Impl.ISA.RV64.ScanAccess

/-!
  # The two checked RV64 scanner exits

  The scanner makes a linked call at the top of each iteration.
  A false return from Next ends the scan. A true return makes the
  scanner read the published record and test the success flag.

  Checked claims:
  * The call passes the stack tokenizer and saves the correct link.
  * A stopped Next leads to a zero return to the original caller.
  * A published opcode selects the live success byte. A hit returns
    one, while any other byte reaches the same loop header.
-/

namespace BtcLean.Impl.ISA.RV64.Scan

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp ra g data : Word} {bytes : List UInt8}

/-- The scanner calls Next with the address of its local tokenizer. -/
theorem callNext (ex : TextAccess p btcdRV64ScanBase btcdRV64Scan.size)
    (mapped : Mapped btcdRV64ScanBase btcdRV64Scan m) (arg : r 5 = sp + 16) :
    CheckedArrives p ⟨btcdRV64ScanBase + 106, r, m⟩ (fun t =>
      t.pc = btcdRV64NextBase ∧ t.regs 1 = btcdRV64ScanBase + 112 ∧
      t.regs 2 = r 2 ∧ t.regs 10 = sp + 16 ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, arg, rfl, rfl⟩

private theorem linkRead (h : Access p sp g data bytes) : DataAccess p.readable sp 8 :=
  ⟨h.aligned, by simpa using h.read.field 0 8 (by decide)⟩

/-- When Next returns false the scanner restores its caller and
returns zero without reading any opcode. -/
theorem returnFalse (h : Access p sp g data bytes)
    (mapped : Mapped btcdRV64ScanBase btcdRV64Scan m) (stack : r 2 = sp)
    (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra) (stop : r 10 = 0) :
    RunToRet (some p) ⟨btcdRV64ScanBase + 112, r, m⟩
      (Returned sp ra (r 27) (fun out => out = m) false) := by
  have ex : Need (some p) (fun p => TextAccess p btcdRV64ScanBase btcdRV64Scan.size) :=
    Need.some.mpr h.scan
  rv_block mapped
  rw [stop, ite_eq_left (by decide)]
  rv_block mapped
  rw [stack, saved, even]
  exact ⟨linkRead h, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The opcode record and success table determine the scanner's branch.
A hit restores the original caller. A miss sets up the next call. -/
theorem testSuccess (h : Access p sp g data bytes)
    (mapped : Mapped btcdRV64ScanBase btcdRV64Scan m) (stack : r 2 = sp)
    (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra) (yes : r 10 = 1)
    (op : UInt8) (ptr : readLE m (sp + 56) 8 = record btcdRV64OpcodesBase op)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (post : State → Prop)
    (hit : Script.isOpSuccess op = true →
      ∀ t, Returned sp ra (r 27) (fun out => out = m) true t → post t)
    (miss : ¬ Script.isOpSuccess op = true → ∀ cur : Nat → Word,
      cur 2 = sp → cur 5 = sp + 16 → cur 27 = r 27 →
      Returns p ⟨btcdRV64ScanBase + 106, cur, m⟩ post) :
    RunToRet (some p) ⟨btcdRV64ScanBase + 112, r, m⟩ post := by
  have ex : Need (some p) (fun p => TextAccess p btcdRV64ScanBase btcdRV64Scan.size) :=
    Need.some.mpr h.scan
  rv_block mapped
  rw [yes, ite_eq_right (by decide)]
  rv_block mapped
  have addr : btcdRV64ScanBase + (120#64 + (2#64 + (4#64 + (0x746000 + (-1774))))) =
      btcdRV64SuccessBase := by decide
  obtain ⟨opcode, _, flag⟩ := live.2 op
  rw [stack, ptr, addr, readByte m (record _ _), opcode,
    BitVec.add_comm _ btcdRV64SuccessBase, readByte, flag]
  refine ⟨Spend.rvSlot h.read h.aligned (by decide) (by decide) (by decide),
    h.opcode op, h.hit op, ?_⟩
  by_cases found : Script.isOpSuccess op = true
  · rw [ite_eq_left found, ite_eq_right (by decide)]
    rv_block mapped
    rw [stack, saved, even]
    exact ⟨linkRead h, hit found _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [ite_eq_right found, ite_eq_left (by decide)]
    rv_block mapped 106
    exact miss found _ stack (by simp [put_apply, stack]) rfl

end BtcLean.Impl.ISA.RV64.Scan
