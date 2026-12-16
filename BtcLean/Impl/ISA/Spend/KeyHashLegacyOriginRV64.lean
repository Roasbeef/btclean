import BtcLean.Impl.ISA.Spend.KeyHashLegacySignerRV64
import BtcLean.Impl.ISA.Spend.KeyHashLegacyPublicRV64

/-!
  # The RV64 caller at the actual ordinary signing entry

  Checked claims:
  * The selected method, engine, CHECKSIG words and full digest rule come from one parser call.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.RV64.NewEngine

variable {method : UInt8} {verdict : Bool}

/-- The original CHECKSIG and parser inputs identify a single verifier,
signature removal and digest call with their actual saved arguments. -/
def RVSignerOrigin (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) (j u : State) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig hash
  signature.data.getLast? = some method ∧
    ∃ before a z r t x s1 t1,
      CheckSigCall m i sig hash signature key before a ∧ CheckSigCode a.mem ∧
      Routed z r ∧ SigVerifierCall z r ∧ LegacyMethod r x ∧
      RemovalCall m hash signature t x j ∧ ProofOrigin m i signature key method a t j ∧
      RemovalResult hash signature.data j s1 t1 ∧
      LegacyHashAt m tx.body i hash signature.data method j t1 u ∧
      (readLE z.mem (checkSigSP + 1096) 8 = window 0 ∧
        readLE z.mem (checkSigSP + 360) 8 = word signature.data.length) ∧
      LegacyVerifier.At x.mem (x.regs 10 - 8) tx.body i hash signature.data key.data method ∧
      LegacyVerifier.digest x.mem (x.regs 10 - 8) =
        Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32 ∧
      verdict = Ecdsa.verifyEncoded false (TxRead.slice x.mem (x.regs 10 + 56))
        (TxRead.slice x.mem (x.regs 10 + 32)) (LegacyVerifier.digest x.mem (x.regs 10 - 8)).bytes

/-- Each pair of allocation responses retains the measured input
and checker from the same public invocation. -/
theorem RVHashThrough.linked {P Q : UInt8 → State → Prop}
    (path : RVHashThrough tx i input hash signature key verdict P)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (more : ∀ {j method u}, RVSignerOrigin tx i input hash signature key method verdict j u →
      P method u → Q method u) :
    RVHashThrough tx i input hash signature key verdict Q := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ := path
  refine ⟨first, flags, pk, len, cap, bytes, ?_⟩
  apply CheckSigThroughIn.continueWith trace
  rintro before a caller linked ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, code, digest, reached, deletion, value, k, l, start, ask, go⟩
  have origin := reached.origin step route copy built back choice done entry.encoding.parser
    ok caller unlock
  have saved := (copy.links built back choice done entry.encoding.parser).2
  refine ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, code, digest, reached, deletion, value, k, l, start, ask, ?_⟩
  intro scratch
  obtain ⟨u1, v1, w1, y1, z1, f, g, grant, fill, move, copied, result, find, read, req, again⟩ :=
    go scratch
  refine ⟨u1, v1, w1, y1, z1, f, g, grant, fill, move, copied, result, find, read, req, ?_⟩
  intro privateStack
  obtain ⟨b1, s1, alloc, trace, mem, scan, t1, removal, kind, a1, raw, hashCall, rest⟩ :=
    again privateStack
  have same := Option.some.inj (raw.symm.trans now.last)
  subst kind
  refine ⟨b1, s1, alloc, trace, mem, scan, t1, removal, method, a1, raw, hashCall,
    more (j := j) ?_ rest⟩
  exact ⟨raw, before, a, z, r, t, x, s1, t1, caller, linked, route, call, step, reached, origin,
    removal, hashCall, saved, now, digest, value⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
