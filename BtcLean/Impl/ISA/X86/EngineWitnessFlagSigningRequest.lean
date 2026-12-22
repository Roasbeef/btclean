import BtcLean.Impl.ISA.X86.EngineWitnessFlagSigningDispatch
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchInputs
import BtcLean.Impl.ISA.Spend.ScriptCrypto

/-!
  # The flagged x86-64 exceptional signing request

  The method byte selects missing-output SINGLE. The linked
  ECDSA call consumes the original key, the signature without that
  final byte, and the 32-byte digest measured at the signing return.

  Checked claims:
  * Both signing paths pass their complete returned digest to the verifier.
  * The real caller satisfies the scoped verifier's request checks.
  * Reading the three actual arguments yields the independent P2PKH
    signature result for the selected transaction.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside high)
open RV64.NewEngine (txCopy tokenizer tokenFields stackStores assigned)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m left right : Memory} {s z a t p u w y b d : State} {flags : Script.Flags}
  {q r j : State} {sig hash : List UInt8}

variable {tx : Tx} {input : TxIn} {l n v g c : State} {scratch : Memory}

private theorem pushedBytes {heap : Memory}
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (seq : PushSequence sig [signature, key])
    (kept : Core.Heap.Preserved live old 296 m heap) :
    ShaReply.argument heap (p.regs 0) (p.regs 3) = key.data ∧
      ShaReply.argument heap (p.regs 7) (p.regs 6 + -1) = signature.data.dropLast := by
  obtain ⟨_, _, _, _, _, pk, _, _, sb, _⟩ := parser.path.2.1
  obtain ⟨_, popped, _⟩ := verifier.path
  obtain ⟨k, _, _, pub, _⟩ := verifier.words
  obtain ⟨ki, addr, fit⟩ := popped.second.source parser.keyBytes.2.2.2.1
  obtain ⟨si, ptr, bound⟩ := popped.first.source parser.sigBytes.2.2.2.1
  have liveBytes : RV64.Span live 0xc000 sig.length :=
    high (by decide) (by have := seq.pairLength; change 49152 + sig.length ≤ 67108864; omega)
  have keys : RV64.Span live (p.regs 0) key.data.length := by
    rw [pk, k, addr]
    exact liveBytes.field ki _ fit
  have sigs : RV64.Span live (p.regs 7) signature.data.length := by
    rw [sb, pub, ptr]
    exact liveBytes.field si _ bound
  obtain ⟨kg, sg⟩ := parser.separatedAt (atAddr := old) (count := 296) verifier seq
    (separate (by decide) (by decide) (by decide))
  constructor
  · apply ShaReply.reads parser.keyBytes.1 (parser.keyBytes.2.2.2.2.trans_lt (by decide))
    intro idx hi
    rw [kept.byte keys kg hi, ← parser.kept.byte keys kg hi]
    exact parser.keyBytes.2.2.1 idx hi
  apply ShaReply.reads parser.sigBytes.prefix
  · rw [List.length_dropLast]
    have := parser.sigBytes.2.2.2.2
    omega
  intro idx hi
  have lt : idx < signature.data.length := by rw [List.length_dropLast] at hi; omega
  rw [kept.byte sigs sg lt, ← parser.kept.byte sigs sg lt, List.getElem_dropLast]
  exact parser.sigBytes.2.2.1 idx lt

/-- The dispatcher reads both original pushes and the complete digest
slice returned by the signer. Each argument is readable at the call. -/
theorem RemovalReached.digestInputs {h e f : State} {digest : List UInt8}
    (reached : RemovalReached m flags i hash signature p r j)
    (route : HandlerRoute m flags i signature key method p d q r)
    (back : VerifierResult m flags i signature key method p y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (seq : PushSequence sig [signature, key]) (ok : q.regs 7 = 0)
    (slice : c.regs 0 = singlePtr ∧ c.regs 3 = 32 ∧ c.regs 1 = 32)
    (bytes : ShaReply.argument c.mem (c.regs 0) (c.regs 3) = digest)
    (state : DispatchAt j c h) (select : SelectorAt h e) (crypto : CryptoAt h e f)
    (kept : Core.Heap.Preserved live old 296 m f.mem) :
    CryptoAccess f ∧
      ShaReply.argument f.mem (f.regs 0) (f.regs 3) = key.data ∧
      ShaReply.argument f.mem (f.regs 7) (f.regs 6) = signature.data.dropLast ∧
      ShaReply.argument f.mem (f.regs 9) (f.regs 10) = digest := by
  obtain ⟨_, step, invoke⟩ := reached.path
  obtain ⟨kp, kl, kc, dp, dl, dc, hp, hl, hc⟩ :=
    state.inputs crypto invoke step route.route route.copy back.built back.record choice
      result.run ok
  obtain ⟨_, _, _, _, _, _, _, kcap, _, _, scap⟩ := parser.path.2.1
  obtain ⟨_, _, limit, _, _, space⟩ := verifier.words
  obtain ⟨addr, len, room⟩ := slice
  constructor
  · unfold CryptoAccess
    rw [kp, kl, kc, dp, dl, dc, hp, hl, hc, addr, len, room]
    refine ⟨?_, ?_, rfl, rfl, ?_, ?_, readable (by decide)⟩
    · rw [parser.keyBytes.1, kcap, limit]
      exact seq.keySpace
    · rw [parser.sigBytes.prefix, scap, space]
      exact seq.signaturePrefix
    · have := parser.keyBytes.2.2.2.2
      rw [parser.keyBytes.1, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact parser.keyBytes.2.1
    have := parser.sigBytes.2.2.2.2
    rw [parser.sigBytes.prefix, word, BitVec.toNat_ofNat, List.length_dropLast,
      Nat.mod_eq_of_lt (by omega)]
    simpa using parser.sigBytes.2.1.field 0 (signature.data.length - 1) (by omega)
  obtain ⟨pub, der⟩ := pushedBytes parser verifier seq kept
  rw [kp, kl, dp, dl, hp, hl]
  refine ⟨pub, der, Eq.trans ?_ bytes⟩
  rw [addr, len]
  unfold ShaReply.argument
  apply congrArg List.ofFn
  funext idx
  rw [(crypto.frame select).byte (separate (by decide) (by decide) (by decide)) idx.isLt,
    state.call.frame.byte (separate (by decide) (by decide) (by decide)) idx.isLt]

private theorem dispatchInputs {h e f : State}
    (reached : RemovalReached m flags i hash signature p r j)
    (route : HandlerRoute m flags i signature key method p d q r)
    (back : VerifierResult m flags i signature key method p y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (seq : PushSequence sig [signature, key]) (ok : q.regs 7 = 0)
    (returned : SingleReturned g c)
    (state : DispatchAt j c h) (select : SelectorAt h e) (crypto : CryptoAt h e f)
    (kept : Core.Heap.Preserved live old 296 m f.mem) :
    CryptoAccess f ∧ CryptoInputs signature key f := by
  exact reached.digestInputs route back choice result parser verifier seq ok
    returned.slice returned.bytes state select crypto kept

/-- The actual ECDSA request uses the original public key and signature
prefix. Its memory-based verifier computes the independent selected
signature check on the missing-output SINGLE path. -/
theorem RemovalReached.request
    (reached : RemovalReached m flags i hash signature p r j)
    (route : HandlerRoute m flags i signature key method p d q r)
    (back : VerifierResult m flags i signature key method p y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m sig hash signature key s z left right a)
    (run : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (caller : ConstructorCaller m tx.body i input sig (Script.payToPubKeyHashScript hash) segments)
    (seq : PushSequence sig [signature, key]) (ok : q.regs 7 = 0)
    (entry : LegacyHashAt m tx.body i hash signature.data method j n v)
    {cutState requestState : State} (cut : SigningCut v cutState 75)
    (request : SingleRequest cutState requestState) (grant : SingleGrant scratch requestState g)
    (size : hash.length = 20) (last : signature.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32 = true)
    (missing : tx.body.outputs.val.length ≤ i)
    (returned : SingleReturned g c) (fields : ConstructorView m c.mem flags i) :
    ∃ h e f, DispatchAt j c h ∧ SelectorAt h e ∧ CryptoAt h e f ∧
      CryptoAccess f ∧ CryptoInputs signature key f ∧ CryptoRequest f ∧
      ScriptCrypto.verify f.mem (f.regs 0) (f.regs 3) (f.regs 7) (f.regs 6) (f.regs 9) (f.regs 10) =
        keyHashSignature tx i hash signature.data key.data ∧
      ConstructorView m f.mem flags i ∧ TxFixture.BodyAt f.mem (window 0 + 8) i tx.body ∧
      Core.Heap.Preserved live old 296 m f.mem := by
  obtain ⟨h, e, f, state, select, crypto, seen, embedded, kept⟩ :=
    reached.dispatch route back choice result parser verifier check run caller ok
      entry cut request grant returned fields
  obtain ⟨access, args⟩ := dispatchInputs reached route back choice result parser verifier seq ok
    returned state select crypto kept
  have measured := args.request seq state select crypto access
  refine ⟨h, e, f, state, select, crypto, access, args, measured, ?_, seen, embedded, kept⟩
  rw [keyHashSignature_code size last, Script.Sighash.legacy_single_bug _ _ single missing]
  exact ScriptCrypto.verify_reads args.1 args.2.1 args.2.2

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
