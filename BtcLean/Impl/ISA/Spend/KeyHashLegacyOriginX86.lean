import BtcLean.Impl.ISA.Spend.KeyHashLegacyDriverX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSignerReturn
import BtcLean.Impl.ISA.Spend.KeyHashLegacyExecuteX86

/-!
  # The x86-64 verifier at entry to ordinary signing

  Checked claims:
  * Each selected invocation keeps its own parser, verifier, cache and caller.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

variable {method : UInt8}

open BtcLean.Serialize

/-- These are the reached CHECKSIG and parser states for the selected
call. The removal and signing calls retained the same earlier memory. -/
def SignerOrigin (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (j u : X86.State) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig hash
  u.fsBase = j.fsBase ∧ Core.Heap.Preserved RV64.EngineWitness.live old 296 j.mem u.mem ∧
    ∃ orig a v out w y b d z r x p, CheckSigCall m sig hash signature key orig a ∧
      CheckSigCode a.mem ∧ FromConstructor m i sig hash a.mem ∧
      ParserEntry m tx.body i sig hash signature key a v out ∧
      ParseReturned out p w method signature key ∧ VerifierSelected out w y ∧
      VerifierRecord out y b ∧ Constructed b d ∧ Copied signature d z ∧
      Routed z r ∧ z.regs 7 = 0 ∧ SigVerifierCall z r ∧ LegacyMethod r x ∧
      RemovalEntry r x j ∧
      LegacyVerifier.At j.mem (r.regs 0) tx.body i hash signature.data key.data method

/-- Every pair of allocator replies supplies the original invocation
together with the actual selected signing method and transaction. -/
theorem XHashThrough.linked {verdict : Bool} {P Q : UInt8 → X86.State → Prop}
    (path : XHashThrough tx i input hash signature key verdict P)
    (more : ∀ {j t method u}, signature.data.getLast? = some method →
      SignerOrigin tx i input hash signature key method j u →
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j t u → P method u → Q method u) :
    XHashThrough tx i input hash signature key verdict Q := by
  obtain ⟨first, flags, pk, len, cap, source, trace⟩ := path
  refine ⟨first, flags, pk, len, cap, source, ?_⟩
  apply CheckSigThroughIn.continueWith trace
  rintro orig a caller mapped fixed ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro p ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call,
    arg, step, now, invoke, reads, deletion, view, code, digest, result,
    l, k, start, request, saved, images, earlier⟩
  refine ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call,
    arg, step, now, invoke, reads, deletion, view, code, digest, result,
    l, k, start, request, saved, images, ?_⟩
  intro scratch
  obtain ⟨g, o, dest, z1, z2, z3, req, grant, header, move, payload, pattern,
    find, inputs, ask, later⟩ := earlier scratch
  refine ⟨g, o, dest, z1, z2, z3, req, grant, header, move, payload, pattern,
    find, inputs, ask, ?_⟩
  intro privateStack
  obtain ⟨buf, scan, answer, steps, mem, initial, exit, removal, actual, h, last, site, rest⟩ :=
    later privateStack
  have same := Option.some.inj (last.symm.trans view.last)
  subst actual
  refine ⟨buf, scan, answer, steps, mem, initial, exit, removal, method, h, last, site,
    more last ?_ site rest⟩
  refine ⟨?_, removal.kept.trans site.call.kept,
    orig, a, s, t, w, y, b, d, z, r, x, p, caller, mapped, fixed, entry.encoding.parser,
    done, choice, back, built, copy, route, ok, call, step, invoke, view⟩
  rw [site.call.trace.fsBase, removal.removed.fsBase, steps.fsBase, answer.caller.2.2.2.2.1,
    ask.caller.2.2.2.1, find.caller.2.2.2.1]

end BtcLean.Impl.ISA.Spend.KeyHashFixture
