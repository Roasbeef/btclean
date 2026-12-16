import BtcLean.Impl.ISA.RV64.EngineWitnessSigningAssertion

/-!
  # The digest writer table in caller memory

  Checked claims:
  * The actual selected driver consumes a no-publication response.
  * The table is fresh and both spill addresses are writable.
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

/-- The writer's runtime table follows the digest, before the four tx arrays. -/
def writerPtr : Word := window 6 + 1408

/-- The request determines the returned interface table and the actual
method to install. Only the lower frame contents remain a parameter. -/
def tableReply (scratch : Memory) (d : State) : Option State :=
  (writerReply scratch d writerPtr).map (resume d writerPtr)

/-- The guarded no-publication service resumes the reached caller with
a separate 32-byte writer table. The two upper spills are explicit. -/
structure TableGrant (scratch : Memory) (d e : State) : Prop where
  /-- The actual response function produces this state. -/
  reply : tableReply scratch d = some e
  /-- The restored PC is the caller's saved link. -/
  pc : e.pc = btcdRV64DoubleHashRawBase + 158
  /-- The runtime restores the original stack and goroutine. -/
  caller : e.regs 2 = driverSP ∧ e.regs 27 = 0x6000
  /-- The first return register names the fresh table. -/
  ptr : e.regs 10 = writerPtr
  /-- No cache update or other memory effect occurs. -/
  mem : e.mem = writerMemory scratch d writerPtr
  /-- The table follows the last live digest byte. -/
  extent : hashPtr.toNat + 120 ≤ writerPtr.toNat ∧ writerPtr.toNat + 32 ≤ 0x4070000
  /-- The fresh aligned extent is readable and writable. -/
  fresh : Allocated permissions (bufferLive driverSP writerPtr) driverSP writerPtr 32
  /-- The private runtime frame is writable. -/
  stack : Span permissions.writable 0x7000 (driverSP.toNat - 0x7000)
  /-- The two saved input words are aligned and writable. -/
  spills : DataAccess permissions.writable (driverSP + 8) 8 ∧
    DataAccess permissions.writable (driverSP + 16) 8

/-- The retained guard and actual type words admit this explicit reply
for every choice of private runtime stack. -/
theorem HashState.tableGrant (state : HashState x d) (req : WriterRequest permissions z d)
    (scratch : Memory) : ∃ e, TableGrant scratch d e := by
  have space : Allocated permissions (bufferLive driverSP writerPtr) driverSP writerPtr 32 :=
    bufferSpace (by decide) (by decide) (by decide) (by decide)
  have response := req.reply state.methods.writer
    (by rw [state.caller.1, state.caller.2, state.guard]; decide)
    state.methods.cache.1 state.methods.cache.2.1 scratch writerPtr
  refine ⟨resume d writerPtr (writerMemory scratch d writerPtr), ?_, req.link, state.caller,
    rfl, rfl, by decide, space, writable (by decide) (by decide),
    ⟨⟨by decide, writable (by decide) (by decide)⟩,
      ⟨by decide, writable (by decide) (by decide)⟩⟩⟩
  rw [tableReply, response]
  rfl

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
