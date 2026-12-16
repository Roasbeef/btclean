import BtcLean.Impl.ISA.X86.EvalPubKeyLaxHeaders
import BtcLean.Impl.ISA.X86.EvalPubKeyDerLeave

/-!
  # Returning an x86-64 lax DER syntax failure

  All malformed header paths clear the return word and join the
  stack guard at +416, irrespective of the earlier initializer.

  Checked claims:
  * A malformed signature restores the caller via the checked
    return link with a zero result.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (natOfBytes)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data : Word} {first : Bool} {a b body : List UInt8}
  {off total z : Nat}

variable {sp : Word}

/-- The shared failure epilogue checks the saved guard, reloads the
original callee saves and pops the measured return word. -/
theorem leaveFailed (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (top : r 4 = sp) (zero : r 0 = 0) (read : UserSpan p.readable sp 128)
    (tls : UserSpan p.readable (fs + 40) 8)
    (same : readLE m (sp + 72) 8 = readLE m (fs + 40) 8)
    (valid : (readLE m (sp + 120) 8).toNat < 2 ^ 47) :
    Returns p ⟨base + 416, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (sp + 120) 8 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = sp + 128 ∧
      t.regs 0 = 0 ∧ t.regs 3 = readLE m (sp + 88) 8 ∧
      t.regs 5 = readLE m (sp + 96) 8 ∧ t.regs 12 = readLE m (sp + 104) 8 ∧
      t.regs 13 = readLE m (sp + 112) 8 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  change RunToRet (some p) _ _
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
  rw [same, ite_eq_right (by simp)]
  x86_block code
  simp only [top, BitVec.reduceAdd]
  iterate 5 refine ⟨Spend.xSlot read (by decide), ?_⟩
  simp only [zero]
  exact ⟨valid, by repeat' constructor⟩


end BtcLean.Impl.ISA.X86.Eval.PubKey
