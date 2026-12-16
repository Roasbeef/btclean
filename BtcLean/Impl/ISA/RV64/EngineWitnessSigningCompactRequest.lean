import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCompactSend

/-!
  # Measured RV64 buffer arguments at the SHA method

  Checked claims:
  * A live receiver and a disjoint measured slice supply a writer request.
  * Each bounded CompactSize marker arm supplies exactly its independent encoding.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {sp link : Word} {n : Nat}

/-- This writer request needs only the actual register slice, a readable
source above the stack and space in the receiver byte count. -/
theorem WireWriter.request {accesses : Permissions} (ready : WireWriter s.mem prior)
    (pc : s.pc = btcdRV64ShaWriteBase) (ret : s.regs 1 = link)
    (top : s.regs 2 = sp) (thread : s.regs 27 = 0x6000)
    (align : sp.toNat % 8 = 0) (lo : 0x7000 + 88 ≤ sp.toNat)
    (hi : sp.toNat + 40 ≤ 0x9000)
    (obj : s.regs 10 = hashPtr)
    (read : Span accesses.readable (s.regs 11) (s.regs 12).toNat)
    (cap : (s.regs 12).toNat ≤ (s.regs 13).toNat)
    (above : 0x9000 ≤ (s.regs 11).toNat)
    (apart : DisjointRead hashPtr 120 (s.regs 11) (s.regs 12).toNat)
    (bytes : ShaReply.argument s.mem (s.regs 11) (s.regs 12) = payload)
    (fits : prior.length + payload.length < 2 ^ 64) :
    ShaWriteRequest link prior payload s accesses := by
  have atEight : (sp + 8).toNat = sp.toNat + 8 :=
    BitVec.toNat_add_of_lt (by change sp.toNat + 8 < 2 ^ 64; omega)
  have source := read.1
  refine ⟨pc, ready.methods.shaWrite, ret, top.symm ▸ align, thread, ?_, ?_,
    top.symm ▸ lo, top.symm ▸ hi, ?_, ?_, obj,
    bufferSpace (by decide) (by decide) (by decide) (by decide), read, cap, apart,
    ?_, ?_, obj.symm ▸ ready.stream, bytes, fits⟩
  · rw [thread]; exact ready.guard
  · rw [thread]; exact ⟨by decide, readable (by decide)⟩
  · rw [top]; exact writable (by decide) (by change 0x7000 + _ ≤ _; omega)
  · rw [top]; exact writable (by omega) (by omega)
  · rw [top]
    exact separate (by change 0x7000 + _ ≤ _; omega) source
      (.inl (by change 0x7000 + _ ≤ _; omega))
  rw [top]
  exact separate (by omega) source (.inl (by omega))

/-- The two linked calls use the checked encoding of the count as
the entire next update. Nothing is inferred from spare capacity. -/
theorem CompactSend.request (sent : CompactSend sp link n s t)
    (entry : CompactEntry sp link n s) (ready : WireWriter t.mem prior)
    (fits : prior.length + 3 < 2 ^ 64) :
    ShaWriteRequest (compactLink (word n)) prior (CompactSize.encode (UInt64.ofNat n)) t := by
  obtain ⟨lo, hi, align⟩ := entry.room
  have high := hi.trans (by decide : serializerSP.toNat ≤ 0x9000)
  obtain ⟨receiver, addr, len, cap⟩ := sent.args
  have width := (compactLength_bound (word n)).2
  have small := entry.count.2.2
  refine ready.request sent.pc.1 sent.ret sent.caller.1 sent.caller.2 align lo
    (by omega) receiver ?_ ?_ ?_ ?_ ?_ ?_
  · rw [addr, len]
    exact readable ((Nat.add_le_add_left width _).trans (by decide))
  · rw [len, cap]; exact width.trans (by decide)
  · rw [addr]; decide
  · rw [addr, len]
    exact separate (by decide) ((Nat.add_le_add_left width _).trans (by decide))
      (.inl (by decide))
  · rw [sent.mem, addr, len]; exact compactArgument _ _ small
  exact lt_of_le_of_lt (Nat.add_le_add_left (compactArgument_length small) _) fits

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
