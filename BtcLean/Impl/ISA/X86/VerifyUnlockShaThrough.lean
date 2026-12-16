import BtcLean.Impl.ISA.X86.VerifyUnlockRipemdAt

/-!
  # The Core SHA-256 result at RIPEMD entry on x86-64

  Write and Finalize are explicit modeled calls at their linked
  addresses. The caller's checked instructions connect them and
  pass a separate object to the RIPEMD constructor.

  Checked claims:
  * R14 selects SHA-256 of the actual second unlocking push.
  * The stack, script suffix and pending result vector survive.
  * The claim holds for independent scratch contents at both returns.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

/-- At the next constructor, the caller owns the three stack items
and zero-filled result vector. The RIPEMD constants are loaded. -/
structure RipemdLive (hash signature key : List UInt8) (array ptr address fresh : Word)
    (m : Memory) : Prop where
  /-- All six hash images survive both SHA responses. -/
  text : HashText m
  /-- The interpreter's linked bytes are present. -/
  code : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript m
  /-- The constructor can read its aligned initial vector. -/
  constants : Mapped coreAMD64Ripemd160IVBase coreAMD64Ripemd160IV m
  /-- The stack holds the signature, key and independent copy. -/
  stack : MainStack permissions live m sp array 4
    [(ptr, signature), (address, key), (fresh, key)]
  /-- The result vector still owns its twenty bytes. -/
  space : StackCopy.DataAllocation (Core.StackItems.withRegion
    (withItems live [(ptr, signature), (address, key), (fresh, key)]) array 96)
    permissions (reader 20) 20
  /-- The result vector retains all three pointers. -/
  result : Core.Output.Header m (sp + 960#64) (reader 20) (reader 20 + 20)
    (reader 20 + 20)
  /-- SHA-256 has left the final digest destination alone. -/
  bytes : ∀ i : Nat, i < 20 → m (reader 20 + word i) = 0
  /-- The script still has its 23-byte suffix. -/
  rest : Core.ScriptRange m (data + 2) (data + 25) (20 :: (hash ++ [136, 172]))
  /-- The remaining heap and loader state survive both services. -/
  supply : Supply m 3

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The caller's data, code and RIPEMD constants remain intact
outside the stack scratch, receiver and digest. -/
theorem Writing.liveAt
    (h : Writing sig hash signature key array ptr address fresh last ctor back call)
    (size : hash.length = 20) (fx : ShaEffects call.mem m) :
    RipemdLive hash signature key array ptr address fresh m := by
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, space, _⟩ := h.prior.prior
  refine ⟨fx.images h.text,
    fx.keeps.mapped (ex.mono fun _ h => permissions.protectedCode _ h.2) h.code, ?_,
    fx.stack h.stack, space, fx.result h.result, ?_, h.rest.after ?_, h.supply.frame fx.keeps⟩
  · intro i hi
    exact (fx.byte (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) hi).trans (h.constants i hi)
  · intro i hi
    exact (fx.byte (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) hi).trans (h.bytes i hi)
  intro i hi
  have bound : i < 23 := by simpa [size] using hi
  exact fx.byte (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) bound

/-- The checked P2PKH caller reaches both modeled SHA services and
continues to the next method with the same stack and script. -/
def ShaThrough (sig hash signature key : List UInt8)
    (next : Word → Word → Word → Word → State → State → Prop) : Prop :=
  ∃ array ptr address fresh last ctor back call,
    Writing sig hash signature key array ptr address fresh last ctor back call ∧
    ∀ first, ∃ out fin, AfterWrite key first call out ∧ Finalizing key call out fin ∧
      ∀ second, ∃ done ripemd, Finalized key second call fin done ∧
        RipemdAt key call done ripemd ∧
        RipemdLive hash signature key array ptr address fresh ripemd.mem ∧
        next array ptr address fresh call ripemd

/-- A proof at the reached constructor can extend the exact same
pair of service calls for every choice of scratch. -/
theorem ShaThrough.continueWith
    {P Q : Word → Word → Word → Word → State → State → Prop}
    (run : ShaThrough sig hash signature key P)
    (step : ∀ array ptr address fresh call done ripemd,
      RipemdAt key call done ripemd →
      RipemdLive hash signature key array ptr address fresh ripemd.mem →
      P array ptr address fresh call ripemd → Q array ptr address fresh call ripemd) :
    ShaThrough sig hash signature key Q := by
  obtain ⟨array, ptr, address, fresh, last, ctor, back, call, h, responses⟩ := run
  refine ⟨array, ptr, address, fresh, last, ctor, back, call, h, ?_⟩
  intro first
  obtain ⟨out, fin, reply, next, more⟩ := responses first
  refine ⟨out, fin, reply, next, ?_⟩
  intro second
  obtain ⟨done, ripemd, final, here, kept, prior⟩ := more second
  exact ⟨done, ripemd, final, here, kept, step _ _ _ _ _ _ _ here kept prior⟩

/-- For any two parsed unlocking pushes and exact P2PKH commitment,
the caller enters the RIPEMD constructor with the SHA-256 digest of
the second push, independently of each service's private scratch. -/
theorem callRipemd {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ShaThrough input.scriptSig.code.val hash signature.data key.data (fun _ _ _ _ _ _ => True) := by
  obtain ⟨array, ptr, address, fresh, last, ctor, back, call, written⟩ := writeSha seq pk size
  refine ⟨array, ptr, address, fresh, last, ctor, back, call, written, ?_⟩
  intro first
  obtain ⟨out, returned⟩ := written.returned first
  obtain ⟨fin, step⟩ := written.finalizing returned
  refine ⟨out, fin, returned, step, ?_⟩
  intro second
  obtain ⟨done, final⟩ := step.returned second
  obtain ⟨ripemd, here⟩ := written.ripemdAt final
  exact ⟨done, ripemd, final, here, written.liveAt size here.effects, trivial⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
