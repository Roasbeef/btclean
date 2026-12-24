import BtcLean.Impl.ISA.RV64.WitnessHashPrimed
import BtcLean.Impl.ISA.RV64.WitnessHashEntry

/-!
  # A version-zero witness call of RV64 SignatureHash

  The request collects the registers and the caller's objects at the
  linked entry. All caller ranges lie outside the stack block that the
  routine uses. The two multipliers and the guard's address come from
  the linked image.

  Checked claims:
  * The prologue leads to the BIP143 block with every argument in its
    callee-saved register.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash
open BtcLean.Serialize
open ShaReply (argument)
open CoreSha (Service library saved)

set_option maxRecDepth 65536



variable {p : Permissions} {sp cell tx row script data amt dst cache : Word} {x : UInt32}
  {i : Nat} {body : TxBody} {input : TxIn} {code : List UInt8} {amount : UInt64} {s : State}

/-- A call of SignatureHash for a version-zero witness signature. The
stack pointer at entry is `sp + 832`. -/
structure Request (p : Permissions) (sp cell : Word) (s : State)
    (tx row script data amt dst cache : Word) (i : Nat) (body : TxBody) (input : TxIn)
    (code : List UInt8) (amount : UInt64) (hashType : UInt32) : Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = here
  /-- The caller's stack pointer. -/
  top : s.regs 2 = sp + 832#64
  /-- The code is mapped and the stack block may be used. -/
  env : Env p sp s.mem
  /-- RA is an even return address. -/
  link : s.regs 1 &&& ~~~1 = s.regs 1
  /-- A0 is the result pointer. -/
  destArg : s.regs 10 = dst
  /-- A1 is the script object. -/
  scriptArg : s.regs 11 = script
  /-- A2 is the transaction. -/
  txArg : s.regs 12 = tx
  /-- The low half of A3 is the input index. -/
  indexArg : (s.regs 13).truncate 32 = BitVec.ofNat 32 i
  /-- The low half of A4 is the hash type. -/
  typeArg : (s.regs 14).truncate 32 = hashType.toBitVec
  /-- A5 is the amount pointer. -/
  amountArg : s.regs 15 = amt
  /-- The signature version in A6 is WITNESS_V0. -/
  version : s.regs 16 = 1
  /-- A7 is the cache. -/
  cacheArg : s.regs 17 = cache
  /-- The cache holds the hashes over this transaction. -/
  cached : Cached p sp s.mem cache body
  /-- The caller's values. -/
  operands : Operands p sp s.mem tx row script data amt i body input code amount
  /-- The four objects are aligned. -/
  aligned : Aligned tx row script amt
  /-- The input vector has one 104-byte record for each input. -/
  inputGap : (readLE s.mem (tx + 8#64) 8).toNat =
    (readLE s.mem tx 8).toNat + 104 * body.inputs.val.length
  /-- The input count is in the supported range. -/
  inputCount : body.inputs.val.length ≤ 2 ^ 15
  /-- The output vector has one 40-byte record for each output. -/
  outputGap : (readLE s.mem (tx + 32#64) 8).toNat =
    (readLE s.mem (tx + 24#64) 8).toNat + 40 * body.outputs.val.length
  /-- The output count is in the supported range. -/
  outputCount : body.outputs.val.length ≤ 2 ^ 17
  /-- For SINGLE the output at the index has an aligned record. -/
  output : Signed p sp s.mem tx i body hashType
  /-- The linked multiplier for the input count is a caller range. -/
  thirteen : Foreign p sp coreRV64InverseThirteenBase 8
  /-- It is the inverse of thirteen. -/
  inputInverse : readLE s.mem coreRV64InverseThirteenBase 8 = 5675921253449092805
  /-- The linked multiplier for the output count is a caller range. -/
  five : Foreign p sp coreRV64InverseFiveBase 8
  /-- It is the inverse of five. -/
  outputInverse : readLE s.mem coreRV64InverseFiveBase 8 = 14757395258967641293
  /-- The global offset table entry of the guard is a caller range. -/
  got : Foreign p sp 0xd04a98 8
  /-- The entry holds the guard's address. -/
  gotEntry : readLE s.mem 0xd04a98 8 = cell
  /-- The stack guard is a caller range. -/
  guard : Foreign p sp cell 8
  /-- It is aligned. -/
  round : cell.toNat % 8 = 0
  /-- The result buffer is writable. -/
  write : Span p.writable dst 32
  /-- It lies outside the stack block. -/
  dest : Foreign p sp dst 32
  /-- It overlaps neither the guard nor its table entry. -/
  apart : DisjointRead dst 32 0xd04a98 8 ∧ DisjointRead dst 32 cell 8

/-- The input index is a 32-bit value of an existing input. -/
theorem Request.valid
    (r : Request p sp cell s tx row script data amt dst cache i body input code amount x) :
    i < body.inputs.val.length ∧ i < 2 ^ 32 := by
  obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.mp r.operands.signed
  have := r.inputCount
  exact ⟨lt, by omega⟩

/-- The shared prologue and the two tests lead to the BIP143 block. -/
theorem Request.enter
    (r : Request p sp cell s tx row script data amt dst cache i body input code amount x) :
    CheckedArrives p s (fun u => u.pc = here + 942#64 ∧ u.regs 2 = sp ∧
      u.mem = framed s.mem sp (readLE s.mem cell 8) s.regs ∧ u.regs 8 = script ∧
      u.regs 9 = word i ∧ u.regs 19 = amt ∧ u.regs 21 = tx ∧ u.regs 3 = s.regs 3 ∧
      u.regs 4 = s.regs 4 ∧ u.regs 17 = cache) := by
  have run := WitnessHash.enter r.env r.top r.txArg r.indexArg r.version
    (r.operands.header.head 8 (by decide)) (r.operands.header.field 8 8 (by decide)) r.aligned.tx
    r.inputGap r.inputCount r.valid.1 r.thirteen r.inputInverse r.got r.gotEntry r.guard r.round
  obtain ⟨u, path, pc, top, mem, a8, a9, a19, a21, a3, a4, a17⟩ := run
  obtain ⟨pc0, regs, heap⟩ := s
  obtain rfl : pc0 = here := r.pc
  exact ⟨u, path, pc, top, mem, a8.trans r.scriptArg, a9, a19.trans r.amountArg, a21, a3, a4,
    a17.trans r.cacheArg⟩

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
