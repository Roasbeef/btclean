import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireBuffer

/-!
  # A measured four-byte RV64 writer argument

  Checked claims:
  * The active register slice reads the supplied unsigned word from scratch.
  * Its bytes and length determine the next SHA request.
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

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- A serializer word call supplies the entire low half of the scratch
allocation, an eight-byte capacity and the digest receiver. -/
structure WireWordCall (sp link : Word) (value : UInt32) (u : State) : Prop where
  /-- The actual interface dispatch reaches the SHA writer. -/
  pc : u.pc = btcdRV64ShaWriteBase
  /-- The return link is from the checked indirect call. -/
  ret : u.regs 1 = link
  /-- The frame and thread are unchanged. -/
  caller : u.regs 2 = sp ∧ u.regs 27 = 0x6000
  /-- The interface supplies these four arguments. -/
  args : u.regs 10 = hashPtr ∧ u.regs 11 = buffer ∧ u.regs 12 = 4 ∧ u.regs 13 = 8
  /-- The four bytes at the actual slice encode this value. -/
  bytes : ShaReply.argument u.mem (u.regs 11) (u.regs 12) = Codec.encode value

/-- Every reached word call in the reserved stack area with room
for its payload admits a request on those same bytes. -/
theorem WireWordCall.request {value : UInt32} (call : WireWordCall sp link value u)
    (ready : WireWriter u.mem prior)
    (align : sp.toNat % 8 = 0) (lo : 0x7000 + 88 ≤ sp.toNat)
    (hi : sp.toNat + 40 ≤ 0x9000) (fits : prior.length + 4 < 2 ^ 64) :
    ShaWriteRequest link prior (Codec.encode value) u := by
  obtain ⟨obj, addr, len, cap⟩ := call.args
  refine ready.request call.pc call.ret call.caller.1 call.caller.2 align lo hi obj
    ?_ ?_ ?_ ?_ call.bytes ?_
  · rw [addr, len]; exact readable (by decide)
  · rw [len, cap]; decide
  · rw [addr]; decide
  · rw [addr, len]; exact separate (by decide) (by decide) (by decide)
  change prior.length + (encodeBitVecLE 4 value.toBitVec).length < 2 ^ 64
  rw [encodeBitVecLE_length]
  exact fits

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
