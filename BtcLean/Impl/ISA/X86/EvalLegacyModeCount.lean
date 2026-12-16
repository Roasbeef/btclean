import BtcLean.Impl.ISA.X86.EvalLegacyIsolatedStart
import BtcLean.Impl.ISA.Core.LegacyInputModes

/-!
  # Both x86-64 input count calls

  The current high bit selects either a literal one or the count read
  from the caller's vector. Each instruction path pushes its own link.

  Checked claims:
  * Both paths pass the independent effective input count to the writer.
  * The memory effect and RBP identify the branch-specific return.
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

/-- SignatureHash resumes at the store of one or at the count test. -/
def countResume (method : UInt8) : Word :=
  if Script.Sighash.anyoneCanPay method.toUInt32 then 283 else 2130

/-- RBP retains the mask on the isolated branch and the count otherwise. -/
def countBP (method : UInt8) (n : Nat) : Word :=
  if Script.Sighash.anyoneCanPay method.toUInt32 then 128 else word n

/-- Only the full vector path stores the count before the helper call. -/
def countLocal (m : Memory) (sp : Word) (method : UInt8) (n : Nat) : Memory :=
  if Script.Sighash.anyoneCanPay method.toUInt32 then m else storeLE 4 m (sp + 28) (word n)

/-- The actual flag in RBP selects the count and determines the return site. -/
theorem modeCount {tx : Word} {method : UInt8} {body : TxBody}
    (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (arg : r 15 = tx) (top : r 4 = sp) (mask : r 5 = payMask method)
    (header : UserSpan p.readable tx 16) (write : UserSpan p.writable (sp + 28) 4)
    (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + -6447504).toNat < 2 ^ 47)
    (gap : (readLE m (tx + 8) 8).toNat = (readLE m tx 8).toNat + 104 * body.inputs.val.length)
    (small : body.inputs.val.length ≤ 2 ^ 15) :
    let n := Legacy.inputCount body method.toUInt32
    CheckedArrives p ⟨base + 262, r, f, m, fs⟩ (fun t =>
      t.pc = base + -6447504 ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 (countLocal m sp method n) (sp - 8) (base + countResume method) ∧
      t.regs 4 = sp - 8 ∧ t.regs 15 = tx ∧ t.regs 14 = r 14 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 13 ∧ t.regs 7 = r 13 ∧ t.regs 5 = countBP method n ∧
      t.regs 6 = word n) := by
  by_cases acp : Script.Sighash.anyoneCanPay method.toUInt32
  · simp only [Legacy.inputCount, countLocal, countResume, countBP, payMask,
      ite_eq_left acp] at mask ⊢
    exact isolatedCount code ex arg top mask link user
  simp only [Legacy.inputCount, countLocal, countResume, countBP, payMask,
    ite_eq_right acp] at mask ⊢
  exact allCount code ex arg top mask header write link user gap small

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
