import BtcLean.Impl.ISA.RV64.EngineWitnessProofStep

/-!
  # The result allocation stays outside all previously used objects

  Checked claims:
  * The prior HASH160 buffer ends at byte 20 of its window.
  * All earlier regions and all higher buffers survive the grant and byte write.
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

/-- The constructor through the full 20-byte HASH160 object, plus every
later window, remain occupied. Only the gap after that object is available. -/
def occupied (x : Word) : Prop :=
  x.toNat < (window 4).toNat + 20 ∨ (window 5).toNat ≤ x.toNat

/-- The granted byte is fresh even when every later window remains live.
No condition on its earlier contents is needed. -/
theorem TrueGrant.exclusive (grant : TrueGrant scratch u v) :
    Allocated permissions occupied checkSigSP acceptedPtr 1 := by
  refine ⟨⟨grant.fresh.1.1, grant.fresh.1.2.1, ?_⟩, grant.fresh.2⟩
  exact interval (by decide) (fun _ lo hi alive => by
    rcases alive with low | high
    · exact (Nat.not_lt_of_ge (grant.apart.1.trans lo)) low
    exact (Nat.not_lt_of_ge (grant.apart.2.trans high)) hi)

/-- All occupied bytes outside the allocator's private stack survive
both the modeled clear and the handler's checked write. -/
theorem TrueReady.heldWith {bits : Word}
    (ready : TrueReady a v t bits) (grant : TrueGrant scratch u v)
    (request : TrueRequest signature y u) :
    Keeps (fun x => occupied x ∧ issueScratch ≤ (x - 0x7000).toNat) y.mem t.mem := by
  rintro x ⟨alive, high⟩
  have holds : Span occupied x 1 := by
    refine ⟨x.isLt, ?_⟩
    intro j lt
    obtain rfl : j = 0 := by omega
    simpa [word] using alive
  have safe : 1 ≤ (x - acceptedPtr).toNat := by
    simpa [word] using grant.exclusive.apart holds 0 (by decide)
  have reply := grant.reply
  unfold acceptedReply at reply
  dsimp only at reply
  rw [request.call.2.2.2.2.1, request.typed.size] at reply
  split at reply
  · cases reply
    rw [ready.mem, ← request.mem]
    change checkSigSP.toNat - 0x7000 ≤ _ at high
    have exactByte : (1 : Word).toNat ≤ (x - acceptedPtr).toNat := safe
    simp only [storeLE, resume, bufferHeap, LegacyBuffer.clear, LegacyBuffer.replace,
      ite_eq_right (Nat.not_lt.mpr safe), ite_eq_right (Nat.not_lt.mpr exactByte),
      ite_eq_right (Nat.not_lt.mpr high)]
  cases reply

/-- With clear flags the allocation also preserves every occupied byte outside scratch. -/
theorem TrueReady.held (ready : TrueReady a v t) (grant : TrueGrant scratch u v)
    (request : TrueRequest signature y u) :
    Keeps (fun x => occupied x ∧ issueScratch ≤ (x - 0x7000).toNat) y.mem t.mem :=
  ready.heldWith grant request

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
