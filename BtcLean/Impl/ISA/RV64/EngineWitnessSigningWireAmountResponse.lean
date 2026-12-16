import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireAmountRequest

/-!
  # The RV64 caller after a streamed amount

  Checked claims:
  * The caller link and output frame survive the SHA update.
  * The earlier effective arrays still support every indexed read.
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

/-- When the service spills end before the body link, every live cursor
word and the working transaction survive the update. -/
theorem OutputHeld.written (held : OutputHeld baseMem tx i h sig method ptr n s.mem)
    (reply : ShaWriteGrant scratch link prior payload s t)
    (top : s.regs 2 = sp) (obj : s.regs 10 = hashPtr)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + 40 ≤ bodySP.toNat) :
    OutputHeld baseMem tx i h sig method ptr n t.mem := by
  have bound := hi.trans (by decide : bodySP.toNat ≤ serializerSP.toNat)
  have upper : WireAbove s.mem t.mem (sp.toNat + 40) := reply.above top obj lo bound
  refine held.after (reply.driver top obj lo bound).kept ?_ (upper hi (by decide)) ?_
  · intro a k start endAt
    exact upper (hi.trans ((by decide : bodySP.toNat ≤ (bodySP + 80).toNat).trans start)) endAt
  apply held.ctx.data.afterWriter held.ctx.space.bounds held.ctx.source
  intro a k stack region
  exact reply.driver top obj lo bound a k stack (region.storeField 0 _ (by decide))

/-- The SHA reply appends exactly the transmitted bytes and retains
the saved links to the serializer body and its own caller. -/
theorem OutputLive.written (live : OutputLive baseMem tx i h sig method ptr n prior s.mem)
    (reply : ShaWriteGrant scratch link prior payload s t)
    (top : s.regs 2 = wireOutputSP) (obj : s.regs 10 = hashPtr) :
    OutputLive baseMem tx i h sig method ptr n (prior ++ payload) t.mem := by
  have above : WireAbove s.mem t.mem (wireOutputSP.toNat + 40) :=
    reply.above top obj (by decide) (by decide)
  have saved := reply.savedLink top obj (by decide) (by decide)
  refine ⟨live.held.written reply top obj (by decide) (by decide),
    live.ready.afterWrite reply top obj (by decide) (by decide), ?_⟩
  unfold OutputSlots
  simp (disch := decide) only [show wireOutputSP + 0 = wireOutputSP from BitVec.add_zero _,
    saved, above.read]
  exact live.slots

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
