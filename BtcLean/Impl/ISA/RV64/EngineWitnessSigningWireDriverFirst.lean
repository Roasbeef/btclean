import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSecondBytes
import BtcLean.Impl.ISA.RV64.ExecuteWireDigestCopy

/-!
  # The RV64 first digest result transfer

  Checked claims:
  * The first checked loop moves the measured 32-byte one-shot result to SP+64.
  * The preserved return slots retain both linked callers and the destination.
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

/-- A write to either 32-byte transfer destination cannot overlap
the saved links, original result slice pointer or loaded driver. -/
theorem DriverHeld.transfer (held : DriverHeld baseMem m)
    (effect : Framed m heap dst 32)
    (which : dst = driverSP + 64 ∨ dst = driverSP + 112) :
    DriverHeld baseMem heap := by
  have small : driverSP.toNat + 64 ≤ dst.toNat ∧
      dst.toNat + 32 ≤ driverSP.toNat + 144 := by
    rcases which with rfl | rfl <;> decide
  have keep : Core.Heap.Preserved live old 296 m heap :=
    fun a n active clean => effect a n (outside
      (le_trans (by decide) small.1) (le_trans small.2 (by decide)) active clean)
  have outer := held.outer.after keep (fun a k lo hi => effect a k
    (separate (small.2.trans (by decide)) (hi.trans (by decide))
      (.inl (small.2.trans (le_trans (by decide) lo)))))
  refine ⟨held.code.after keep, ?_, ?_, ?_, ?_, outer⟩ <;>
    rcases which with rfl | rfl <;>
    rw [effect _ _ (separate (by decide) (by decide) (by decide))]
  all_goals first | exact held.guard | exact held.driver | exact held.signer | exact held.result

/-- The actual first driver copy starts at the one-shot output
and writes all 32 bytes into the temporary before reaching +274. -/
theorem SecondGrant.first (grant : SecondGrant baseMem scratch prior u v) :
    ∃ t, CheckedTrace permissions v t ∧ t.pc = btcdRV64DoubleHashRawBase + 274 ∧
      (t.regs 2 = driverSP ∧ t.regs 27 = 0x6000) ∧ DriverHeld baseMem t.mem ∧
      Core.Copy.Prefix v.mem t.mem (driverSP + 8) (driverSP + 64) 32 32 := by
  have held := grant.held
  obtain ⟨s, start, pc, sp, gor, src, dst, stop, mem⟩ :=
    driverFirst (r := v.regs) held.code.1 held.code.2.1
  rw [← grant.pc] at start
  rw [grant.caller.1] at sp src dst stop
  have loaded := held.code
  rw [← mem] at loaded
  obtain ⟨t, path, endPC, top, thread, copied⟩ := driverCopy
    (s := s) (dst := driverSP + 64) (src := driverSP + 8) loaded.1 loaded.2.1
    (separate (by decide) (by decide +kernel) (by decide +kernel)) 202 (.inl rfl)
    (readable (by decide)) (writable (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) pc stop src dst
  rw [mem] at copied
  exact ⟨t, start.trans path, endPC,
    ⟨top.trans sp, thread.trans (gor.trans grant.caller.2)⟩,
    held.transfer copied.1 (.inl rfl), copied⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
