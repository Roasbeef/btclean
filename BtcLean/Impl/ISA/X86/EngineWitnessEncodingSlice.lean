import BtcLean.Impl.ISA.X86.EngineWitnessVerifierParser
import BtcLean.Impl.ISA.X86.ExecuteValueRequest

/-!
  # The x86-64 CHECKSIG input and its final byte

  Checked claims:
  * The nonempty signature supplies a readable hash type and a
    possibly empty prefix. Both argument slices lie in the scriptSig.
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

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

/-- This stack area includes the parser and the checkSignatureEncoding frame. -/
def valueFrame : Word := parserFrame - 136

variable {a n : Word} {bytes : List UInt8}

/-- The signature length excluding the final byte equals the prefix length. -/
theorem ParserSlice.prefix (slice : ParserSlice m a n bytes) :
    n + (-1) = word bytes.dropLast.length := by
  obtain ⟨length, _, _, pos, _⟩ := slice
  rw [length, List.length_dropLast, ← BitVec.sub_eq_add_neg, word, word]
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [hj, Nat.succ_sub_one, Nat.succ_eq_add_one, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

/-- The actual last byte is readable and gives the selected hash type. -/
theorem ParserSlice.last (slice : ParserSlice m a n bytes)
    (gap : DisjointRead valueFrame 200 a bytes.length) :
    0 < n.toNat ∧ UserSpan permissions.readable (a + (n + (-1))) 1 ∧
    DisjointRead valueFrame 200 (a + (n + (-1))) 1 ∧
    ∃ method, bytes.getLast? = some method ∧
      readLE m (a + (n + (-1))) 1 = method.toBitVec.zeroExtend 64 := by
  rw [slice.prefix, List.length_dropLast]
  obtain ⟨length, access, input, pos, bound⟩ := slice
  have endAt : bytes.length - 1 < bytes.length := by omega
  refine ⟨?_, access.field _ 1 endAt, gap.field _ 1 endAt, bytes[bytes.length - 1], ?_, ?_⟩
  · rw [length, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact pos
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem endAt]
  rw [Btcd.RiscV.readByte, input _ endAt]

/-- Any memory range disjoint from the unlocking script storage
is also disjoint from the two selected arguments. -/
theorem ParserEntry.separatedAt {atAddr : Word} {count : Nat}
    (entry : ParserEntry m body i sig h signature key s v out)
    (unlock : PushSequence sig [signature, key])
    (free : DisjointRead atAddr count 0xc000 1050) :
    DisjointRead atAddr count (out.regs 0) key.data.length ∧
    DisjointRead atAddr count (out.regs 7) signature.data.length := by
  obtain ⟨_, _, _, _, _, pk, _, _, sb, _⟩ := entry.path.2.1
  obtain ⟨_, popped, _⟩ := entry.context.call.path
  obtain ⟨k, _, _, p, _⟩ := entry.context.call.words
  have frame : DisjointRead atAddr count 0xc000 sig.length := by
    simpa using free.field 0 sig.length (by simpa using unlock.pairLength)
  obtain ⟨ki, addr, fit⟩ := popped.second.source entry.keyBytes.2.2.2.1
  obtain ⟨si, ptr, bound⟩ := popped.first.source entry.sigBytes.2.2.2.1
  rw [pk, sb, k, p, addr, ptr]
  exact ⟨frame.field ki _ fit, frame.field si _ bound⟩

/-- Each input is independent of the actual stack spills, including
when the parser advances over only a hash-type byte. -/
theorem ParserEntry.separated
    (entry : ParserEntry m body i sig h signature key s v out)
    (unlock : PushSequence sig [signature, key]) :
    DisjointRead valueFrame 200 (out.regs 0) key.data.length ∧
    DisjointRead valueFrame 200 (out.regs 7) signature.data.length :=
  entry.separatedAt unlock (separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
