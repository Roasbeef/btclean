import BtcLean.Impl.ISA.X86.EngineWitnessEqual
import BtcLean.Impl.ISA.X86.ExecuteEqualFrame

/-!
  # The x86-64 comparison operands after dispatch

  Checked claims:
  * Both script slices and the computed digest survive the next
    read, operation charge and direct call to OP_EQUALVERIFY.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

variable {heap next : Memory}

/-- Preserving the four headers, the two scripts and the digest
allocation preserves the complete stack and the exact equality test. -/
theorem HashOperands.transfer (items : HashOperands heap sig h signature key)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (before : Core.Heap.Preserved live old 296 m heap)
    (after : Core.Heap.Preserved live old 296 m next)
    (prior : ∀ off n : Nat, off + n ≤ 96 →
      readLE next (window 2 + word off) n = readLE heap (window 2 + word off) n)
    (digest : ∀ j : Nat, j < 20 → next (window 4 + word j) = heap (window 4 + word j))
    (size : h.length = 20) :
    HashOperands next sig h signature key := by
  have prev := items.1.transfer src before after (fun off n fits => prior off n (by omega)) digest
  have fits : 3 + 20 ≤ (Script.payToPubKeyHashScript h).length := by
    rw [keyHashLength size]
    decide
  have backing := ctx.backing.field 3 20 fits
  have clear := ctx.outside.1.field 3 20 fits
  have read : ∀ j (hj : j < h.length), next (0x9003 + word j) = h[j].toBitVec := by
    intro j hj
    have bound : j < 20 := hj.trans_le size.le
    exact (after.byte backing clear bound).trans
      ((before.byte backing clear bound).symm.trans (items.2.2.1 j hj))
  exact ⟨prev, ⟨(prior 72 8 (by decide)).trans items.2.1.1,
    (prior 80 8 (by decide)).trans items.2.1.2.1,
    (prior 88 8 (by decide)).trans items.2.1.2.2⟩, read,
    DigestEqual.agrees size prev.digest read⟩

/-- The actual checked path preserves the separately allocated
digest even though its address was fresh at the HASH160 call. -/
theorem retainedDigest (run : EqualPath permissions live m old 0 (window 0) (window 2)
    0x7318 0x5000 0x6000 0x9000 1 (Script.payToPubKeyHashScript h) 23 25 4 2 3 v out)
    (j : Nat) (hj : j < 20) : out.mem (window 4 + word j) = v.mem (window 4 + word j) := by
  have miss (a : Word) (n : Nat) (bound : a.toNat + n ≤ (window 4).toNat) :
      DisjointRead a n (window 4 + word j) 1 :=
    (show DisjointRead a n (window 4) 20 from
      separate (bound.trans (by decide)) (by decide) (.inl bound)).field j 1 hj
  have eq := run.keeps (miss _ _ (by decide)) (miss _ _ (by decide))
    (miss _ _ (by decide)) (miss _ _ (by decide))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
