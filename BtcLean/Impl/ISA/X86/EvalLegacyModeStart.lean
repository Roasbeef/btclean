import BtcLean.Impl.ISA.X86.EvalLegacyModeCount

/-!
  # Joining both regular input count paths

  Checked claims:
  * The isolated arm writes one after the return.
  * The two arms rejoin with index zero and the original selected offset.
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

/-- The isolated input writer stores one before entering the common setup. -/
def countReady (m : Memory) (sp : Word) (method : UInt8) : Memory :=
  if Script.Sighash.anyoneCanPay method.toUInt32 then storeLE 4 m (sp + 28) 1 else m

/-- Each checked return site leads to the same loop with its own count,
the original selected byte offset and the first effective index zero. -/
theorem modeStart {method : UInt8} {body : TxBody} {i : Nat}
    (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (selected : r 14 = word i)
    (bp : r 5 = countBP method (Legacy.inputCount body method.toUInt32))
    (valid : i < body.inputs.val.length) (small : body.inputs.val.length ≤ 2 ^ 15)
    (write : UserSpan p.writable sp 792) :
    CheckedArrives p ⟨base + countResume method, r, f, m, fs⟩ (fun t =>
      t.pc = base + 324 ∧ t.fsBase = fs ∧ t.mem = loopFrame (countReady m sp method) sp i ∧
      t.regs 4 = sp ∧ t.regs 15 = r 15 ∧ t.regs 14 = 0 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 13) := by
  by_cases acp : Script.Sighash.anyoneCanPay method.toUInt32
  · simp only [countReady, countResume, ite_eq_left acp]
    exact isolatedStart code ex top selected write
  simp only [countReady, countResume, countBP, Legacy.inputCount, ite_eq_right acp] at bp ⊢
  exact loopStart code ex top selected bp valid small write

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
