import BtcLean.Impl.ISA.RV64.EngineWitnessProofTrue

/-!
  # Fresh RV64 storage for the signed Boolean

  Checked claims:
  * The new byte follows the digest object and precedes the conversion buffer.
  * A guarded one-byte allocation permits independent lower-stack contents.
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

/-- A fresh aligned address beyond the previous 20-byte HASH160 object.
It is below the separate conversion window used by the final DropN. -/
def acceptedPtr : Word := window 4 + 128

/-- The exact byte is readable, writable and disjoint from the active caller. -/
theorem acceptedSpace :
    Allocated permissions (bufferLive checkSigSP acceptedPtr) checkSigSP acceptedPtr 1 := by
  refine ⟨⟨by decide, readable (by decide), ?_⟩,
    (equalWindow 4 (by decide) 129 (by decide)).2.1.field 128 1 (by decide),
    by decide, separate (by decide) (by decide) (by decide)⟩
  exact interval (by decide) (fun _ lo _ alive => Nat.not_lt_of_le lo alive.1)

/-- The guarded service clears one byte for the one-element array.
The private stack is independent of the preceding ECDSA scratch. -/
def acceptedReply (scratch : Memory) (u : State) : Option State :=
  let n := readLE u.mem (u.regs 10) 8
  if u.pc = btcdRV64NewObjectBase ∧ u.regs 1 = btcdRV64OpcodeCheckSigBase + 2184 ∧
      u.regs 2 = checkSigSP ∧ u.regs 27 = 0x6000 ∧
      (readLE u.mem (u.regs 27 + 16) 8).toNat < (u.regs 2).toNat ∧
      u.regs 10 = btcdRV64TrueTypeBase ∧ n = 1 ∧ readLE u.mem (u.regs 10 + 8) 8 = 0 then
    some (resume u acceptedPtr (bufferHeap checkSigSP acceptedPtr n scratch u.mem))
  else none

/-- The reached request receives its measured one-byte allocation. -/
structure TrueGrant (scratch : Memory) (u v : State) : Prop where
  /-- This is a response to the linked primitive. -/
  reply : acceptedReply scratch u = some v
  /-- The caller's original objects and stack survive. -/
  caller : Next.Resumes (bufferLive checkSigSP acceptedPtr) u v
  /-- The returned pointer names the new byte. -/
  ptr : v.regs 10 = acceptedPtr
  /-- The allocation occupies previously unused space. -/
  fresh : Allocated permissions (bufferLive checkSigSP acceptedPtr) checkSigSP acceptedPtr 1
  /-- The preceding and following objects occupy separate regions. -/
  apart : (window 4).toNat + 20 ≤ acceptedPtr.toNat ∧ acceptedPtr.toNat + 1 ≤ (window 5).toNat
  /-- The private stack can be written by the service. -/
  stack : Span permissions.writable 0x7000 issueScratch
  /-- The cleared byte is zero before the handler writes one. -/
  clear : v.mem acceptedPtr = 0

/-- Each choice of private stack yields the same fresh result. -/
theorem TrueRequest.grant (request : TrueRequest signature y u) (scratch : Memory) :
    ∃ v, TrueGrant scratch u v := by
  refine ⟨resume u acceptedPtr (bufferHeap checkSigSP acceptedPtr 1 scratch u.mem), ?_,
    ⟨rfl, rfl, rfl, bufferKeeps 1 acceptedSpace⟩, rfl, acceptedSpace, by decide,
    writable (by decide) (by decide), ?_⟩
  · obtain ⟨pc, link, sp, thread, arg, _⟩ := request.call
    unfold acceptedReply
    dsimp only
    rw [arg, request.typed.size]
    exact ite_eq_left ⟨pc, link, sp, thread, by rw [sp, thread, request.guard]; decide,
      rfl, rfl, request.typed.ptrs⟩
  rfl

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
