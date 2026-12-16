import BtcLean.Impl.ISA.X86.VerifyUnlockSigExternalFill

/-!
  # Returning a signature push backed by the heap

    Resume the same builder in the externally stored case. The
  successful capacity call determines the allocation, and the
  original signature and public key remain live inputs to the caller.

  Checked claims:
  * The shift, payload loop and epilogue compose on the reached states.
  * The caller regains its two scripts, vectors and saved registers.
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

open Core.SequencePool (signatureBuffer Earlier headers reader)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A long signature reaches the same linked return as an inline push,
with the actual allocated capacity, full encoding and intact inputs. -/
theorem GrownPath.returned
    (growth : GrownPath array ptr address signature key y x back)
    (h : SignatureHeader hash signature key array ptr address v u entry s t z out y)
    (earlier : Earlier live [(ptr, signature), (address, key)]) (slots : array = headers 4)
    (size : hash.length = 20) (large : 27 < signature.length) (limit : signature.length ≤ 520) :
    ∃ stub after done last, ExternalMove signature ptr back stub after ∧
      AtPayloadEnd signature signatureBuffer after done ∧
      readLE last.mem (pushObject + 8) 4 =
        word (Spend.signatureCapacity (Script.pushEncoding signature).length) ∧
      AtPush hash signature key ptr address array signatureBuffer s t done last := by
  obtain ⟨_, _, _, _, req, alloc, g⟩ := growth
  have fresh := alloc.capacity req large limit
  obtain ⟨stub, after, moved⟩ := g.move h fresh size large limit
  obtain ⟨done, point, frame, cap⟩ := moved.fill g h earlier fresh large limit
  have ex := h.marker.start.start.exec
  have code := Eval.preserve moved.trace g.image ex
  rw [← moved.shift.mem] at code
  obtain ⟨last, ret⟩ := point.finish h frame (Eval.preserve point.path code ex)
  have reads : BodyReads y.mem last.mem := ret.mem.symm ▸ frame
  obtain ⟨source, caller⟩ := reads.inputs h.source
  obtain ⟨saved, guard, mode, link, initial⟩ := h.marker.start.start.retained ret.reads
  exact ⟨stub, after, done, last, moved, point, ret.mem.symm ▸ cap,
    ret, source, caller h.caller, reads.stack earlier slots h.stack, reads.locking h size,
    saved, guard, mode, link, initial⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
