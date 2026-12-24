import BtcLean.Impl.ISA.Spend.SignatureCapacity
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPayloadCapacity

/-!
  # The actual RV64 signature storage choice

  The one-byte direct header contributes to the inline limit. Longer
  headers never reach this branch with room for their payloads.

  Checked claims:
  * The measured size is the length of the entire independent encoding.
  * All signatures up to 27 bytes stay inline and all others enter growth.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

variable [room : StackRoom (BitVec 64)]

/-- The RV64 builder state immediately after the capacity test.
The original header and operands remain in the previous memory. -/
structure AtCapacity (signature : List UInt8) (ptr : Word) (b u v : State) : Prop where
  /-- The capacity test is reached from the completed header by checked steps. -/
  trace : CheckedTrace permissions u v
  /-- The branch compares the entire push size including its header. -/
  pc : v.pc = capacityPC (Spend.signatureHeader signature).length signature.length
  /-- The start, length and end still refer to the supplied signature. -/
  regs : PayloadRegs b.regs ptr signature.length v.regs
  /-- The current size and upcoming move length reflect the append at the end. -/
  args : v.regs 8 = word (Spend.signatureHeader signature).length ∧ v.regs 12 = 0 ∧
    v.regs 15 = word (Script.pushEncoding signature).length ∧
    v.regs 20 = word (Spend.signatureHeader signature).length
  /-- No memory changed during these loads. -/
  mem : v.mem = u.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The real capacity branch uses the independent push length computed
from the signature vector still owned by the interpreter. -/
theorem AtHeader.capacity {ctx : LoopFrame}
    (h : AtHeader script signature array b y u)
    (built : AtBuilder script signature key ptr address array t b ctx)
    (size : script.length ≤ 10000) (bound : signature.length ≤ 520) :
    ∃ v, AtCapacity signature ptr b u v := by
  have width := (headerWidth bound).2
  have loaded := h.image.mapped size (imageIndex coreRV64BuildSignatureScriptBase)
    rfl (by decide +kernel)
  have ex := executable .buildSignature (by decide +kernel)
  obtain ⟨a, start, pc, held, cap, old, untouched⟩ :=
    loadPayload loaded ex h.regs h.inlineBytes.1 (signatureHeader (h.reads.store built.store))
      bound width
  rw [← h.pc] at start
  obtain ⟨v, test, branch, regs, cursor, zero, total, initial, mem⟩ :=
    payloadCapacity (start.mapped loaded ex.2) ex held cap old bound width
  rw [← pc] at test
  rw [← List.length_append, ← Spend.signaturePush bound] at total
  exact ⟨v, start.trans test, branch, regs, ⟨cursor, zero, total, initial⟩,
    mem.trans untouched⟩

omit supplied room in
/-- Core keeps the signature inline if it has at most 27 bytes.
At exactly 28 bytes the direct header already forces growth. -/
theorem AtCapacity.branch (h : AtCapacity signature ptr b u v)
    (bound : signature.length ≤ 520) :
    v.pc = if signature.length ≤ 27 then coreRV64BuildSignatureScriptBase + 122
      else coreRV64BuildSignatureScriptBase + 474 := by
  have total : (Spend.signatureHeader signature).length + signature.length =
      (Script.pushEncoding signature).length := by
    rw [Spend.signaturePush bound, List.length_append]
  simp only [h.pc, capacityPC, total, Spend.signatureGrowth bound]
  split_ifs <;> first | rfl | omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
