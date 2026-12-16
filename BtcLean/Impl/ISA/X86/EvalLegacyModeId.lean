import BtcLean.Impl.ISA.X86.EvalLegacyIsolatedId
import BtcLean.Impl.ISA.X86.EvalLegacyInputHash
import BtcLean.Impl.ISA.X86.EvalLegacyInputCheck

/-!
  # Choosing the x86-64 input row

  Checked claims:
  * The saved mask selects the base load for the actual outpoint.
  * Both outpoint calls use the original row at the effective index.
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
open Core.Legacy (inputSource)

/-- The selected and full-vector first loads start at distinct instructions. -/
def idSite (method : UInt8) : Word := if anyoneCanPay method.toUInt32 then 339 else 640

/-- The first return link selects the corresponding output-number copy. -/
def idReturn (method : UInt8) : Word := if anyoneCanPay method.toUInt32 then 364 else 681

/-- Only the full-vector branch saves its current offset before the first call. -/
def idSlot (m : Memory) (sp : Word) (j : Nat) (method : UInt8) : Memory :=
  if anyoneCanPay method.toUInt32 then m else storeLE 8 m (sp + 16) (word (104 * j))

/-- The retained mask decides the path after loading the original input vector. -/
theorem modeHead {method : UInt8} {tx : Word} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (arg : r 15 = tx) (mask : readLE m (sp + 64) 4 = payMask method)
    (localRead : UserSpan p.readable (sp + 64) 4) (header : UserSpan p.readable tx 8) :
    CheckedArrives p ⟨base + 324, r, f, m, fs⟩ (fun t =>
      t.pc = base + idSite method ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 0 = readLE m tx 8 ∧
      t.regs 4 = sp ∧ t.regs 15 = tx ∧ t.regs 14 = r 14 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 13) := by
  by_cases acp : anyoneCanPay method.toUInt32
  · simp only [idSite, payMask, ite_eq_left acp] at mask ⊢
    exact isolatedHead code ex top arg mask localRead header
  simp only [idSite, payMask, ite_eq_right acp] at mask ⊢
  exact loopHead code ex top arg mask localRead header

/-- The same vector base and the checked offset select the original input,
even when ANYONECANPAY uses one record at a nonzero original index. -/
theorem modeId {method : UInt8} {i j : Nat} {vec : Word}
    (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (vecPtr : r 0 = vec) (index : r 14 = word j)
    (saved : anyoneCanPay method.toUInt32 → readLE m (sp + 72) 8 = word (104 * i))
    (localRead : UserSpan p.readable (sp + 72) 8)
    (slot : UserSpan p.writable (sp + 16) 8) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 98272).toNat < 2 ^ 47) :
    let offset := word (104 * inputSource i j method.toUInt32)
    CheckedArrives p ⟨base + idSite method, r, f, m, fs⟩ (fun t =>
      t.pc = base + 98272 ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 (idSlot m sp j method) (sp - 8) (base + idReturn method) ∧
      t.regs 4 = sp - 8 ∧ t.regs 15 = r 15 ∧ t.regs 14 = word j ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 13 ∧ t.regs 7 = r 13 ∧ t.regs 5 = vec + offset ∧
      t.regs 6 = vec + offset ∧ t.regs 2 = 32 ∧
      (anyoneCanPay method.toUInt32 → t.regs 12 = offset)) := by
  by_cases acp : anyoneCanPay method.toUInt32
  · simp only [idSite, idSlot, inputSource, idReturn, ite_eq_left acp]
    obtain ⟨a, b, path, pc, fs, mem, sp, tx, pos, bx, off, ctx, obj, row, src, len⟩ :=
      isolatedId (f := f) (fs := fs) code ex top vecPtr index (saved acp) localRead link user
    exact ⟨a, b, path, pc, fs, mem, sp, tx, pos, bx, ctx, obj, row, src, len, fun _ => off⟩
  simp only [idSite, idSlot, inputSource, idReturn, ite_eq_right acp]
  obtain ⟨a, b, path, pc, fs, mem, sp, tx, pos, bx, ctx, obj, row, src, len⟩ :=
    txidCall (f := f) (fs := fs) code ex top vecPtr index slot link user
  exact ⟨a, b, path, pc, fs, mem, sp, tx, pos, bx, ctx, obj, row, src, len,
    fun one => (acp one).elim⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
