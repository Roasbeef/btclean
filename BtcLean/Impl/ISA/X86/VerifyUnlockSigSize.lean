import BtcLean.Impl.ISA.X86.VerifyUnlockSigPrepare

/-!
  # Checked payload calls for every legal signature

  The first callee is either the zero-count shift or the linked
  growth helper. No reply from either callee is needed to prove the
  actual arguments, link or the preserved input range.

  Checked claims:
  * The larger request uses the exact half-growth capacity.
  * Each matching input reaches its selected callee with a readable link.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Encoded pushes larger than the inline object call the capacity
helper on that same object with the exact half-growth request. -/
theorem AtCapacity.grow
    (h : AtCapacity signature ptr y x)
    (header : SignatureHeader hash signature key array ptr address v u entry s t z out y)
    (large : 27 < signature.length) (limit : signature.length ≤ 520) :
    ∃ stub, PayloadCall signature ptr x stub := by
  have pc := h.pc
  rw [ite_eq_right (by omega)] at pc
  have code := header.image
  rw [← h.mem] at code
  obtain ⟨_, stub, steps, target, fs, saved, top, dst, width, lo, old, len, hi, obj, cap⟩ :=
    growCall (f := x.flags) (fs := x.fsBase) code header.marker.start.start.exec
      h.top h.dst h.total ((Spend.signatureGrowth limit).2 large)
      (Spend.signatureTotal limit) (writable (by decide) (by decide))
  rw [← pc] at steps
  refine ⟨stub, steps, ?_, top, fs.trans h.tls, dst, ⟨lo.trans h.source.1,
    len.trans h.source.2.1, hi.trans h.source.2.2⟩, ?_⟩
  · rw [saved, bodyLink, ite_eq_right (by omega)]
  dsimp only
  rw [ite_eq_right (by omega)]
  exact ⟨target, width.trans h.width.1, old.trans h.width.2, obj, cap⟩

/-- The checked call on either path preserves a clear direction flag
and installs its exact readable link in the builder's stack frame. -/
theorem PayloadCall.savedLink
    (h : PayloadCall signature ptr x stub)
    (header : SignatureHeader hash signature key array ptr address v u entry s t z out y)
    (cap : AtCapacity signature ptr y x) :
    stub.directionFlag = false ∧ (stub.regs 4).toNat % 16 = 8 ∧
      UserSpan permissions.readable (stub.regs 4) 8 ∧
      readLE stub.mem (stub.regs 4) 8 = bodyLink signature := by
  rw [h.top, h.mem, Scan.read_eight]
  exact ⟨h.trace.direction.trans (cap.trace.direction.trans header.ready.direction),
    by decide, readable (by decide), rfl⟩

/-- Under all preceding service choices the matching spend reaches
the direct memmove stub or the prevector helper at its measured size. -/
theorem reachSignatureCapacity {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ entry s t z out y x stub,
        SignatureHeader hash signature.data key.data array ptr address target u
          entry s t z out y ∧
        AtCapacity signature.data ptr y x ∧ PayloadCall signature.data ptr x stub) := by
  apply (reachSignatureHeader seq pk size same).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨entry, s, t, z, out, y, header⟩
  have bound := (seq.bounds signature (by simp)).2
  obtain ⟨x, cap⟩ := header.capacity bound
  have reached : ∃ stub, PayloadCall signature.data ptr x stub := by
    by_cases direct : signature.data.length ≤ 27
    · exact cap.direct header direct
    exact cap.grow header (by omega) bound
  obtain ⟨stub, body⟩ := reached
  exact ⟨entry, s, t, z, out, y, x, stub, header, cap, body⟩

/-- A matching pair admits a concrete path to that selected call. -/
theorem existsSignatureCapacity {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ∃ array ptr address target u entry s t z out y x stub,
      SignatureHeader hash signature.data key.data array ptr address target u
        entry s t z out y ∧
      AtCapacity signature.data ptr y x ∧ PayloadCall signature.data ptr x stub := by
  obtain ⟨array, ptr, address, _, target, u, call⟩ :=
    (reachSignatureCapacity seq pk size same).witness
  exact ⟨array, ptr, address, target, u, call⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
