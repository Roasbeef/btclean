import BtcLean.Impl.ISA.RV64.EngineWitnessProofInvoke
import BtcLean.Impl.ISA.RV64.EngineWitnessSigOrigin
import BtcLean.Impl.ISA.Spend.KeySpace

/-!
  # RV64 verification operands before the digest

  Checked claims:
  * The selected caller has no signature cache.
  * The parser supplies the key and the shortened DER header with both capacities.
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

variable {r out step : State}

/-- The active verifier before digest computation is the same one
that supplied the script, both signature headers and checked parser. -/
structure ProofOrigin (m : Memory) (i : Nat) (signature key : Script.Token) (method : UInt8)
    (a t j : State) (bits : Word := 0) : Prop where
  /-- The removal caller keeps its transaction header and loaded code. -/
  site : LegacySite m i method j
  /-- The original dispatcher and the empty stack are still live. -/
  outer : SigOrigin a j bits
  /-- The original engine has no signature cache. -/
  cache : readLE j.mem (window 0 + 88) 8 = 0
  /-- These are the two slices selected by the value parser. -/
  fields : ActiveVerifier j.mem (checkSigSP + 432) t method
  /-- The parser's key is physically backed in the initial script. -/
  pub : ParserSlice m t.mem (t.regs 10) (t.regs 11) key.data
  /-- The complete signature including the method remains physically backed. -/
  sig : ParserSlice m t.mem (t.regs 13) (t.regs 14) signature.data
  /-- Each selected slice has enough space for the primitive. -/
  room : (t.regs 11).toNat ≤ (t.regs 12).toNat ∧ (t.regs 14 + -1).toNat ≤ (t.regs 15).toNat

/-- Both actual calls preserve every field of the active verifier. -/
theorem RemovalCall.active (rem : RemovalCall m h signature t x j) (base : LegacyMethod r x)
    (arg : ActiveVerifier r.mem (r.regs 10) t method) (ptr : r.regs 10 = checkSigSP + 432) :
    ActiveVerifier j.mem (checkSigSP + 432) t method := by
  rw [ptr] at arg
  have first := base.frame
  have second := rem.frame
  unfold Framed at first second
  unfold ActiveVerifier SliceAt at arg ⊢
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [second, first]
  exact arg

/-- The constructor, parser, helper and receiver all use the original
selected inputs. The constructor's nil cache survives each frame. -/
theorem RemovalCall.origin (rem : RemovalCall m h signature t x j) (base : LegacyMethod r x)
    (route : Routed z r) (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t v w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t)
    (ok : z.regs 13 = 0) (call : CheckSigCall m i sig h signature key step a)
    (unlock : PushSequence sig [signature, key]) : ProofOrigin m i signature key method a t j := by
  obtain ⟨start, arg⟩ := route.receiver copy built back run ok
  have fixed := copy.fixed built back choice run entry
  rw [← start.2.2.2.2.2] at fixed
  have held : SigRetained z.mem j.mem := by
    rw [← start.2.2.2.2.2]
    exact ((SigLocals.frame base.frame (by decide) (by decide)).trans
      (.frame rem.frame (by decide) (by decide))).retained
  refine ⟨rem.site base route copy built back choice run entry ok,
    copy.origin built back choice run entry call held, ?_,
    rem.active base arg start.2.2.2.2.1, entry.keyBytes, entry.sigBytes, ?_, ?_⟩
  · rw [rem.frame _ _ (separate (by decide) (by decide) (by decide)),
      base.frame _ _ (separate (by decide) (by decide) (by decide))]
    exact fixed.caches.1
  · rw [entry.keyBytes.1, entry.path.args.2.2.2.2.1, entry.receiver.context.call.publicKey.2.2]
    exact unlock.keySpace
  rw [entry.sigBytes.lastOffset.1, entry.path.args.2.2.2.2.2.2.2,
    entry.receiver.context.call.signatureWords.2.2]
  exact unlock.signaturePrefix

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
