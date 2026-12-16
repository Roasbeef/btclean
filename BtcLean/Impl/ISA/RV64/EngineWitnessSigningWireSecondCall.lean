import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireLiveSum

/-!
  # The RV64 second digest request

  Checked claims:
  * The actual digest slice reaches the linked one-shot SHA through its trampoline.
  * Both caller links and result permissions are established from the previous response.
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

/-- The one-shot routine receives the actual finalized 32-byte slice. -/
structure SecondCall (baseMem : Memory) (prior : List UInt8) (u : State) : Prop where
  /-- The actual caller stack and code remain live. -/
  held : DriverHeld baseMem u.mem
  /-- The selected code is the one-shot SHA-256 function. -/
  pc : u.pc = btcdRV64Sha256Base
  /-- The trampoline preserves the measured driver link. -/
  link : u.regs 1 = btcdRV64DoubleHashRawBase + 192
  /-- The goroutine and stack belong to the original driver. -/
  caller : u.regs 2 = driverSP ∧ u.regs 27 = 0x6000
  /-- This target has the original loaded bytes and execute permission. -/
  image : Loaded live old u.mem btcdRV64Sha256Base btcdRV64Sha256
    (TextAccess permissions btcdRV64Sha256Base btcdRV64Sha256.size)
  /-- The actual returned slice is the input. -/
  slice : u.regs 10 = sumPtr ∧ u.regs 11 = 32 ∧ u.regs 12 = 32
  /-- The actual input slice is readable. -/
  input : Span permissions.readable (u.regs 10) (u.regs 11).toNat
  /-- All 32 input bytes agree with the first finalized digest. -/
  argument : ShaReply.argument u.mem (u.regs 10) (u.regs 11) = Sha256.sha256 prior
  /-- The caller supplies the private stack below the saved link. -/
  scratch : Span permissions.writable 0x7000 ((u.regs 2).toNat - 0x7000)
  /-- The 32-byte result and three eight-byte arguments fit the caller. -/
  output : Span permissions.writable (u.regs 2 + 8) 56 ∧ (u.regs 2).toNat % 8 = 0
  /-- Neither the result nor any spill can affect the measured input. -/
  apart : DisjointRead 0x7000 ((u.regs 2).toNat - 0x7000 + 64)
    (u.regs 10) (u.regs 11).toNat

/-- The reached driver executes the second call. Its measured slice,
without any further write, supplies exactly the first digest. -/
theorem WireSumGrant.send (grant : WireSumGrant baseMem scratch prior s t) :
    ∃ u, CheckedTrace permissions t u ∧ SecondCall baseMem prior u ∧ u.mem = t.mem := by
  have held := grant.held
  have jump := grant.req.ready.pool.sha256Jump.after grant.kept
  obtain ⟨u, trace, pc, link, top, gor, dst, len, cap, mem⟩ :=
    wireSecond (r := t.regs) held.code.1 held.code.2.1 jump.1 jump.2.1
  rw [← grant.pc] at trace
  have sp := top.trans grant.caller.1
  have slice := grant.slice
  refine ⟨u, trace, ⟨mem.symm ▸ held, pc, link, ⟨sp, gor.trans grant.caller.2⟩,
    ?_, ⟨dst.trans slice.1, len.trans slice.2.1, cap.trans slice.2.2⟩,
    ?_, ?_, ?_, ?_, ?_⟩, mem⟩
  · rw [mem]; exact grant.req.ready.pool.sha256.after grant.kept
  · rw [dst, len, slice.1, slice.2.1]; exact readable (by decide)
  · rw [mem, dst, len]; exact grant.argument
  · rw [sp]; exact writable (by decide) (by decide)
  · rw [sp]; exact ⟨writable (by decide) (by decide), by decide⟩
  rw [sp, dst, len, slice.1, slice.2.1]
  exact separate (by decide) (by decide) (by decide)

/-- A second SHA-256 of the measured argument equals the independent
legacy digest for this input and method. -/
theorem SecondCall.digest {tag : UInt32} (valid : i < tx.body.inputs.val.length)
    (regular : ¬(isSingle tag ∧ tx.body.outputs.val.length ≤ i))
    (call : SecondCall baseMem (legacyPreimage code tx.body i tag) u) :
    Sha256.sha256 (ShaReply.argument u.mem (u.regs 10) (u.regs 11)) =
      (legacy code tx i tag).val := by
  rw [call.argument, legacy_eq_digest _ _ valid
    (fun single => Nat.lt_of_not_ge fun h => regular ⟨single, h⟩)]
  rfl

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
