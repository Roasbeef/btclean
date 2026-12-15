import BtcLean.Impl.ISA.X86.EngineWitnessRemovalResult
import BtcLean.Impl.ISA.X86.ExecuteLegacyDigestCall

/-!
  # Retained x86-64 signing inputs at removal entry

  Checked claims:
  * The actual verifier receiver supplies its engine, selected index
    and original method. All eight transaction words match the caller.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

/-- The removal call keeps the exact fields the base verifier will
reload to compute the legacy digest. -/
structure LegacySite (m : Memory) (i : Nat) (method : UInt8) (j : State) : Prop where
  /-- The original external objects remain live. -/
  kept : Core.Heap.Preserved live old 296 m j.mem
  /-- The caller saved the actual embedded verifier pointer. -/
  pointer : readLE j.mem (removalSP + 176) 8 = resultSP + 432
  /-- The first word of that verifier is the active VM pointer. -/
  engine : readLE j.mem (resultSP + 432) 8 = window 0
  /-- The low four method bytes correspond to the parsed final byte. -/
  hashType : (readLE j.mem (resultSP + 432 + 104) 4).truncate 32 = method.toBitVec.zeroExtend 32
  /-- The original engine holds the selected input index. -/
  index : readLE j.mem (window 0 + 72) 8 = word i
  /-- All eight transaction words came from the selected caller. -/
  words : ∀ k, k < 8 → readLE j.mem (window 0 + 8 + word (8 * k)) 8 =
    readLE m (0x2000 + word (8 * k)) 8
  /-- The base method's executable image is still live. -/
  code : Loaded live old j.mem btcdAMD64BaseSigVerifierVerifyBase
    btcdAMD64BaseSigVerifierVerify (UserSpan permissions.executable
      btcdAMD64BaseSigVerifierVerifyBase btcdAMD64BaseSigVerifierVerify.size)

/-- The original constructor, parser and checked calls supply every
source of the base verifier's post-removal loads. -/
theorem RemovalEntry.site (invoke : RemovalEntry r x j) (step : LegacyMethod r x)
    (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b) (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (ok : q.regs 7 = 0)
    (arg : LegacyVerifier.At j.mem (r.regs 0) body i h signature.data key.data method) :
    LegacySite m i method j := by
  obtain ⟨call, _, _, fields⟩ := route.receiver copy built back choice run ok
  have kept := entry.kept.trans ((((built.kept back choice run).trans copy.kept).trans
    route.kept).trans (invoke.kept step))
  have code : Core.Heap.Preserved live old 296 x.mem j.mem :=
    fun _ _ held gap => invoke.call.frame _ _ (outside (by decide) (by decide) held gap)
  have frame := invoke.frame step
  have fixed := route.fixed copy built back choice run entry
  have next := fixed.after (heap := j.mem) (fun _ _ read => frame _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))))
  have ptr : r.regs 0 + 8 = resultSP + 432 := by rw [call.2.1]; decide
  refine ⟨kept, invoke.arg.trans ptr, ?_, ?_, next.transaction.1, next.transaction.2,
    step.code.after code⟩
  · have engine := fields.1
    rw [ptr, entry.engine] at engine
    exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans engine
  have read := arg.hashType
  rw [call.2.1] at read
  exact read

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
