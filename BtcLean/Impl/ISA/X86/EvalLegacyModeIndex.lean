import BtcLean.Impl.ISA.X86.EvalLegacyInputIndex
import BtcLean.Impl.ISA.X86.EvalLegacyModeId
import BtcLean.Impl.ISA.X86.EvalLegacyIsolatedIndex
import BtcLean.Impl.ISA.X86.EvalLegacyAllCount

/-!
  # Copying the selected output number in each mode

  Checked claims:
  * Both branches copy the four bytes following the signed outpoint hash.
  * The isolated branch retains its original offset in R12.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

open BtcLean.Script.Sighash (anyoneCanPay)

/-- Each outpoint writer returns to its own script selection site. -/
def pointReturn (method : UInt8) : Word :=
  if anyoneCanPay method.toUInt32 then 392 else 709

/-- The measured local output number and the caller link. -/
def pointFrame (m : Memory) (sp base record : Word) (method : UInt8) : Memory :=
  storeLE 8 (storeLE 4 m (sp + 152) (resize false (readLE m (record + 32) 4)))
    (sp - 8) (base + pointReturn method)

/-- Either checked first return issues the call for the four-byte output number. -/
theorem modeIndex {method : UInt8} {record : Word} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (item : r 5 = record) (ptr : readLE m (sp + 32) 8 = sp + 152)
    (read : UserSpan p.readable (record + 32) 4) (temp : UserSpan p.readable (sp + 32) 8)
    (save : UserSpan p.writable (sp + 152) 4) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 98272).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + idReturn method, r, f, m, fs⟩ (fun t =>
      t.pc = base + 98272 ∧ t.fsBase = fs ∧ t.mem = pointFrame m sp base record method ∧
      t.regs 4 = sp - 8 ∧ t.regs 15 = r 15 ∧ t.regs 14 = r 14 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 13 ∧ t.regs 7 = r 13 ∧ t.regs 5 = record ∧
      t.regs 6 = sp + 152 ∧ t.regs 2 = 4 ∧ (anyoneCanPay method.toUInt32 → t.regs 12 = r 12)) := by
  by_cases acp : anyoneCanPay method.toUInt32
  · simp only [idReturn, pointFrame, pointReturn, ite_eq_left acp]
    obtain ⟨a, b, path, pc, fs, mem, sp, tx, pos, bx, off, ctx, obj, row, src, len⟩ :=
      isolatedIndex (f := f) (fs := fs) code ex top item ptr read temp save link user
    exact ⟨a, b, path, pc, fs, mem, sp, tx, pos, bx, ctx, obj, row, src, len, fun _ => off⟩
  simp only [idReturn, pointFrame, pointReturn, ite_eq_right acp]
  obtain ⟨a, b, path, pc, fs, mem, sp, tx, pos, bx, ctx, obj, row, src, len⟩ :=
    voutCall (f := f) (fs := fs) code ex top item ptr read temp save link user
  exact ⟨a, b, path, pc, fs, mem, sp, tx, pos, bx, ctx, obj, row, src, len,
    fun one => (acp one).elim⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
