import BtcLean.Impl.ISA.RV64.VerifyKeyHashInlineReturn
import BtcLean.Impl.ISA.RV64.VerifyKeyHashExternalReturn

/-!
  # The returned RV64 signature push for any script code

  The push builder reads only the signature vector and writes only its
  own object and buffer. The script code of the caller is unaffected.

  Checked claims:
  * ScriptPush covers the inline and external results of one helper call.
  * SigCall.push reaches the builder return for every signature of
    1 to 520 bytes and every script code of 1 to 10,000 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable [supplied : Core.CallerMemory (BitVec 64)]

variable [room : StackRoom (BitVec 64)]

/-- The two storage choices share an actual builder call, the three
header encodings and the return with a canonical push. -/
structure ScriptPush (script signature key : List UInt8) (ptr address array data : Word)
    (t b out : State) (ctx : LoopFrame := plainLoop) : Prop where
  /-- The helper supplied the original signature and an empty object. -/
  built : AtBuilder script signature key ptr address array t b ctx
  /-- The checked header and storage decision lead to the chosen return. -/
  path : ∃ z y u v, AtInsert signature array b z ∧
    AtMarker script signature key ptr address array b z y ∧
    AtHeader script signature array b y u ∧ AtCapacity signature ptr b u v ∧
    ((signature.length ≤ 27 ∧ data = pushObject ∧
        InlinePayload b.regs ptr signature.length v out) ∨
      (27 < signature.length ∧ data = signatureBuffer ∧
        readLE out.mem (pushObject + 8) 4 =
          word (Spend.signatureCapacity (Script.pushEncoding signature).length) ∧
        ∃ w back, AtGrowth signature key ptr address array b v w ∧
          ExternalPayload b.regs ptr (Spend.signatureHeader signature).length
            signature.length w back out))
  /-- The helper receives the canonical bytes, length and both original inputs. -/
  pushed : AtPush script signature key ptr address array data t b out

/-- The helper returns from the inline or the external builder path with
both original vectors still in the caller's stack. -/
theorem SigCall.push {ctx : LoopFrame}
    (h : SigCall script signature key ptr address array ctx.flags t)
    (bound : signature.length ≤ 520) (space : BeforeBuffer ptr address array signature key) :
    ∃ data b out, ScriptPush script signature key ptr address array data t b out ctx := by
  have size := h.size.2
  obtain ⟨b, built⟩ := h.builder
  obtain ⟨a, inserted⟩ := built.insert size bound
  obtain ⟨p, marked⟩ := inserted.marker built size
  obtain ⟨u, head⟩ := marked.header inserted size bound
  obtain ⟨v, branch⟩ := head.capacity built size bound
  by_cases short : signature.length ≤ 27
  · obtain ⟨last, path, pushed⟩ := branch.inlineReturn built inserted head size short
    exact ⟨pushObject, b, last, built, ⟨a, p, u, v, inserted, marked, head, branch,
      Or.inl ⟨short, rfl, path⟩⟩, pushed⟩
  have long := Nat.lt_of_not_ge short
  obtain ⟨g, grown⟩ := branch.grown space inserted head size long bound
  obtain ⟨back, last, path⟩ := grown.write built inserted head branch size long bound
  obtain ⟨pushed, capacity⟩ := path.returned built head branch grown long bound
  exact ⟨signatureBuffer, b, last, built, ⟨a, p, u, v, inserted, marked, head, branch,
    Or.inr ⟨long, rfl, capacity, g, back, grown, path⟩⟩, pushed⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
