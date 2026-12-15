import BtcLean.Impl.ISA.RV64.EngineWitnessSigningImages
import BtcLean.Impl.ISA.RV64.ExecuteLegacyDigestCall

/-!
  # The RV64 legacy digest call after signature removal

  Checked claims:
  * The method reloads the input index and parsed hash type and
    passes the computed slice and the selected transaction header.
  * All arguments, both tables and the protected code refer to the
    transaction installed at the original engine constructor.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {j s t u : State}

/-- The digest request reads the returned script, the actual engine's
transaction and index, and the saved verifier's method. -/
structure LegacyHashAt (m : Memory) (body : TxBody) (i : Nat) (h bytes : List UInt8)
    (method : UInt8) (j t u : State) : Prop where
  /-- Only checked instructions follow the removal return. -/
  trace : CheckedTrace permissions t u
  /-- The linked digest method is next. -/
  pc : u.pc = btcdRV64CalcSignatureHashBase
  /-- The base verifier is the caller at the measured link. -/
  link : u.regs 1 = btcdRV64BaseSigVerifierVerifyBase + 76
  /-- The caller stack and goroutine are unchanged. -/
  caller : u.regs 2 = removalSP ∧ u.regs 27 = 0x6000
  /-- The pointer, length and capacity of the removal result reach the callee. -/
  script : u.regs 10 = t.regs 10 ∧ u.regs 11 = t.regs 11 ∧ u.regs 12 = t.regs 12
  /-- The remaining three arguments belong to the selected input. -/
  args : u.regs 13 = method.toBitVec.zeroExtend 64 ∧
    u.regs 14 = window 0 + 8 ∧ u.regs 15 = word i
  /-- No intervening store changes memory. -/
  mem : u.mem = t.mem
  /-- The callee sees the exact original stripped transaction. -/
  tx : TxFixture.BodyAt u.mem (u.regs 14) i body
  /-- The output count is the one in the selected transaction header. -/
  outputs : readLE u.mem (u.regs 14 + 40) 8 = word body.outputs.val.length
  /-- The measured script is the independent removal result. -/
  program : ShaReply.argument u.mem (u.regs 10) (u.regs 11) = keyHashCode h bytes
  /-- Both possible backing addresses have the same capacity. -/
  extent : u.regs 10 = (if bytes = h then deletionPtr else 0x9000) ∧
    u.regs 11 = word (keyHashCode h bytes).length ∧ u.regs 12 = 25
  /-- The goroutine still supplies its original bound. -/
  guard : readLE u.mem (0x6000 + 16) 8 = 0x7000
  /-- All protected caller words survive. -/
  upper : RemovalUpper j.mem u.mem
  /-- The external objects remain live. -/
  kept : Core.Heap.Preserved live old 296 m u.mem
  /-- The actual digest method is executable. -/
  code : Loaded live old u.mem btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash
    (TextAccess permissions btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
  /-- Both branch targets and the allocation descriptor are mapped. -/
  helpers : SigningImages u.mem
  /-- The runtime trampoline and byte descriptor remain available. -/
  runtime : EqualCode u.mem

/-- All eight transaction words and both pointed-to record tables
survive in the original engine across the helper calls. -/
theorem LegacySite.bodyAt
    (site : LegacySite (verifierMemory body i input sig h) i method j)
    (upper : RemovalUpper j.mem heap) (kept : Core.Heap.Preserved live old 296 j.mem heap)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig) (unlock : PushSequence sig [signature, key])
    (size : h.length = 20) : TxFixture.BodyAt heap (window 0 + 8) i body := by
  have hold := transactionKept (site.kept.trans kept)
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  apply tx.moved
  intro k hk
  refine Eq.trans ?_ ((site.words k hk).trans ?_)
  · apply upper
    · interval_cases k <;> decide
    · interval_cases k <;> decide
    interval_cases k <;> exact separate (by decide) (by decide) (by decide)
  symm
  apply hold.read
  intro n hn
  left
  interval_cases k <;> norm_num [word] <;> omega

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
