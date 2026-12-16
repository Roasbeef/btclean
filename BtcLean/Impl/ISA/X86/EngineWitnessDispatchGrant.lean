import BtcLean.Impl.ISA.X86.EngineWitnessDispatchReply

/-!
  # The verification service returns on the actual link

  Checked claims:
  * Every private scratch choice admits a response. Its
    result, preserved frame and link follow the received call.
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


/-- The successful primitive response is tied to this request,
its actual input values and its protected caller. -/
structure CryptoGrant (scratch : Memory) (f s : State) : Prop where
  /-- This is the scoped service answer. -/
  reply : cryptoReply scratch f = some s
  /-- The checked return link supplies the next instruction. -/
  pc : s.pc = btcdAMD64VerifySigCheckBase + 113
  /-- The only value returned is the measured ECDSA result. -/
  value : s.regs 0 = parseBit (ScriptCrypto.verify f.mem (f.regs 0) (f.regs 3)
    (f.regs 7) (f.regs 6) (f.regs 9) (f.regs 10))
  /-- The service pops its link and retains the Go caller state. -/
  caller : s.regs 4 = ecdsaSP + 8 ∧ s.regs 5 = f.regs 5 ∧ s.regs 14 = f.regs 14 ∧
    s.fsBase = f.fsBase ∧ s.regs 46 = f.regs 46 ∧ s.regs 47 = f.regs 47
  /-- The link itself is still present. -/
  link : readLE s.mem ecdsaSP 8 = btcdAMD64VerifySigCheckBase + 113
  /-- All private memory effects fit below the selector's saved BP. -/
  frame : Framed f.mem s.mem 0x7000 (shaScratch ecdsaSP + 80)

private theorem resumedMem (f : State) (val : Word) (m : Memory) : (resume f val m).mem = m := rfl

/-- A concrete response always exists for the measured request
under any choice of lower stack scratch. -/
theorem CryptoRequest.grant (request : CryptoRequest f) (scratch : Memory) :
    ∃ s, CryptoGrant scratch f s := by
  obtain ⟨_, top, _, ret, _⟩ := request.ready
  refine ⟨resume f (parseBit (ScriptCrypto.verify f.mem (f.regs 0) (f.regs 3)
    (f.regs 7) (f.regs 6) (f.regs 9) (f.regs 10))) (cryptoEffect scratch f),
    ?_, ret, rfl, ⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · exact ite_eq_left request.ready
  · exact congrArg (· + 8) top
  · rw [top] at ret
    rw [resumedMem]
    exact (cryptoEffect_link scratch top).trans ret
  rw [resumedMem]
  exact cryptoEffect_frame scratch top

/-- Every location outside the two calls and their bounded
service storage agrees with the original checker memory. -/
theorem CryptoGrant.frameAll (grant : CryptoGrant scratch f s) (call : CryptoAt d e f)
    (route : SelectorAt d e) :
    Framed d.mem s.mem 0x7000 (shaScratch ecdsaSP + 120) := by
  intro x n gap
  exact (grant.frame _ _ (gap.storeField 0 _ (by decide))).trans
    (call.frame route _ _ (gap.storeField (shaScratch ecdsaSP) 120 le_rfl))

/-- The checked callers' text and external memory remain available. -/
theorem CryptoGrant.kept (grant : CryptoGrant scratch f s) (call : CryptoAt d e f)
    (route : SelectorAt d e) : Core.Heap.Preserved live old 296 d.mem s.mem :=
  fun _ _ held gap => grant.frameAll call route _ _ (outside (by decide) (by decide) held gap)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
