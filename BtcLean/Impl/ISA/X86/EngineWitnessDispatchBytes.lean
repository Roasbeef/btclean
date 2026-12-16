import BtcLean.Impl.ISA.X86.EngineWitnessDispatchWords

/-!
  # Immutable arguments of the signature checker

  Checked claims:
  * The upper frame preserves the bytes of a slice bounded
    by the unlocking program.
  * The pushed checker link leaves the 32-byte digest unchanged.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


private theorem heldArgument {off : Nat} {src len : Word} {bytes : List UInt8}
    (upper : CheckUpper m heap) (ptr : src = 0xc000 + word off)
    (size : len = word bytes.length) (fit : off + bytes.length ≤ 1050) :
    ShaReply.argument heap src len = ShaReply.argument m src len := by
  unfold ShaReply.argument
  congr 1
  funext idx
  have lt := idx.isLt
  have lim : len.toNat = bytes.length := by
    rw [size, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have base : src.toNat = 0xc000 + off := by
    rw [ptr, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    change (0xc000 + off % 2 ^ 64) % 2 ^ 64 = _
    omega
  have addr : (src + word idx.val).toNat = 0xc000 + off + idx.val := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have data := upper (src + word idx.val) 1
    (le_trans (by decide : (removalSP + 160).toNat ≤ 0xc000) (by omega))
    (le_trans (by omega) (by decide : 0xc000 + 1050 ≤ patternPtr.toNat))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at data
  have same : heap (src + word idx.val) = m (src + word idx.val) := by
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) data
  rw [same]

/-- The measured fourth slice reads the same 32 bytes as the
digest at the verifier's return registers. -/
theorem DispatchCall.digestSlice (call : DispatchCall y d)
    (slice : y.regs 0 = singlePtr ∧ y.regs 3 = 32 ∧ y.regs 1 = 32) :
    TxRead.slice d.mem (packetPtr + 80) = ShaReply.argument y.mem (y.regs 0) (y.regs 3) := by
  obtain ⟨_, _, _, _, hp, hl⟩ := call.words
  rw [TxRead.slice, show packetPtr + 80 + 8 = packetPtr + 88 by decide, hp, hl]
  rw [slice.1, slice.2.1]
  unfold ShaReply.argument
  congr 1
  funext idx
  have gap : DisjointRead removalSP 160 singlePtr 32 :=
    separate (by decide) (by decide) (by decide)
  have data := call.frame _ _ (gap.field idx.val 1 idx.isLt)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at data
  have same : d.mem (singlePtr + word idx.val) = y.mem (singlePtr + word idx.val) := by
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) data
  rw [same]

/-- The local fourth slice still reads the 32 bytes returned by the hash method. -/
theorem DispatchCall.digest (call : DispatchCall y d) (returned : SingleReturned g y) :
    TxRead.slice d.mem (packetPtr + 80) = Script.Sighash.one.bytes :=
  (call.digestSlice returned.slice).trans returned.bytes

variable {h : List UInt8}

/-- The two offsets lie in the original input script even when
the signature prefix omits its last byte. -/
theorem ParserEntry.held (entry : ParserEntry m body i sig h signature key s v out)
    (unlock : PushSequence sig [signature, key]) (upper : CheckUpper j.mem d.mem) :
    ShaReply.argument d.mem (out.regs 0) (out.regs 3) =
      ShaReply.argument j.mem (out.regs 0) (out.regs 3) ∧
    ShaReply.argument d.mem (out.regs 7) (out.regs 6 + -1) =
      ShaReply.argument j.mem (out.regs 7) (out.regs 6 + -1) := by
  obtain ⟨_, _, _, _, _, pk, _, _, sb, _⟩ := entry.path.2.1
  obtain ⟨_, popped, _⟩ := entry.context.call.path
  obtain ⟨k, _, _, p, _⟩ := entry.context.call.words
  obtain ⟨ki, addr, fit⟩ := popped.second.source entry.keyBytes.2.2.2.1
  obtain ⟨si, ptr, bound⟩ := popped.first.source entry.sigBytes.2.2.2.1
  have limit : sig.length ≤ 1050 := by simpa using unlock.pairLength
  exact ⟨heldArgument upper (pk.trans (k.trans addr)) entry.keyBytes.1 (fit.trans limit),
    heldArgument upper (sb.trans (p.trans ptr)) entry.sigBytes.prefix
      (by rw [List.length_dropLast]; omega)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
