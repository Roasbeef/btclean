import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSecondReply

/-!
  # The RV64 driver link survives one-shot SHA

  Checked claims:
  * The service effect excludes the caller link between scratch and output.
  * Both caller frames and actual text remain in place.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- All reads outside the private stack and the adjacent output and
argument area are unchanged. This includes the saved link between them. -/
theorem SecondGrant.read (grant : SecondGrant baseMem scratch prior u v) {p : Word} {k : Nat}
    (lower : DisjointRead 0x7000 (driverSP.toNat - 0x7000) p k)
    (upper : DisjointRead (driverSP + 8) 56 p k) :
    readLE v.mem p k = readLE u.mem p k := by
  rw [← grant.call.caller.1] at lower upper
  have args := upper.storeField 32 24 (by decide)
  rw [BitVec.add_assoc] at args
  have output := upper.storeField 0 32 (by decide)
  rw [BitVec.add_zero] at output
  rw [grant.mem, streamPrivate_frame _ _ _ _ _ lower]
  erw [shaArgs_framed _ _ _ args]
  exact ShaReply.framed _ _ _ _ _ _ output

/-- Every protected read is disjoint from both permitted regions. -/
theorem SecondGrant.kept (grant : SecondGrant baseMem scratch prior u v) :
    Core.Heap.Preserved live old 296 u.mem v.mem :=
  fun _ _ access safe => grant.read (outside (by decide) (by decide) access safe)
    (outside (by decide) (by decide) access safe)

/-- Neither the first output byte nor any spill reaches the link
at SP. The enclosing signing link and result pointer also survive. -/
theorem SecondGrant.held (grant : SecondGrant baseMem scratch prior u v) : DriverHeld
    baseMem v.mem := by
  have held := grant.call.held
  have low {p : Word} (lo : p.toNat + 8 ≤ 0x7000 ∨ driverSP.toNat ≤ p.toNat)
      (mid : (driverSP + 8).toNat + 56 ≤ p.toNat ∨ p.toNat + 8 ≤ (driverSP + 8).toNat)
      (hi : p.toNat + 8 ≤ 2 ^ 64) : readLE v.mem p 8 = readLE u.mem p 8 := by
    apply grant.read _ (separate (by decide) hi mid)
    apply separate (by decide) hi
    rcases lo with lt | gt
    · exact .inr lt
    · exact .inl (le_trans (by decide) gt)
  refine ⟨held.code.after grant.kept,
    (low (by decide) (by decide) (by decide)).trans held.guard,
    (low (by decide) (by decide) (by decide)).trans held.driver,
    (low (by decide) (by decide) (by decide)).trans held.signer,
    (low (by decide) (by decide) (by decide)).trans held.result, held.outer.after grant.kept ?_⟩
  intro a k lo hi
  exact grant.read (separate (by decide) (hi.trans (by decide)) (.inl (le_trans (by decide) lo)))
    (separate (by decide) (hi.trans (by decide)) (.inl (le_trans (by decide) lo)))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
