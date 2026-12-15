import BtcLean.Impl.ISA.Spend.LegacyMatch
import BtcLean.Impl.ISA.RV64.EngineWitnessFindFrame

/-!
  # The two stable operands of the RV64 deletion loop

  Checked claims:
  * The full locking script and the complete encoded signature
    remain available at every cursor.
  * The observed comparison is the independent Script match at
    each opcode boundary, including the final cursor.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

/-- The loop keeps its actual code, operands, guard and return words.
The output is separate and can grow as scanning proceeds. -/
structure FindView (h bytes : List UInt8) (m : Memory) : Prop where
  /-- The P2PKH commitment is exactly twenty bytes. -/
  size : h.length = 20
  /-- The selected signature payload satisfies the push limit. -/
  limit : bytes.length ≤ 520
  /-- The full original script occupies the first argument range. -/
  script : ∀ i (hi : i < (Script.payToPubKeyHashScript h).length),
    m (0x9000 + word i) = (Script.payToPubKeyHashScript h)[i].toBitVec
  /-- The computed push occupies the second argument range. -/
  push : ∀ i (hi : i < (Script.pushEncoding bytes).length),
    m (patternPtr + word i) = (Script.pushEncoding bytes)[i].toBitVec
  /-- The measured links and argument words are in memory. -/
  slots : FindSlots (Script.pushEncoding bytes).length m
  /-- The goroutine still provides its original stack bound. -/
  guard : readLE m (0x6000 + 16) 8 = 0x7000
  /-- The short comparison helper and runtime descriptor are mapped. -/
  equal : EqualCode m
  /-- The original helper images remain loaded and executable. -/
  code : ∀ {a : Word} {image : Array (BitVec 8)} (k : Nat),
    legacyImages[k]? = some (.image a image) →
    Loaded live old m a image (TextAccess permissions a image.size)

/-- The permitted loop writes preserve both operands and all code. -/
theorem FindView.after (view : FindView h bytes m) (frame : FindFrame m heap) :
    FindView h bytes heap := by
  have keep := frame.kept
  exact ⟨view.size, view.limit,
    fun i hi => (keep.byte (high (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (hi.trans_eq (keyHashLength view.size))).trans (view.script i hi),
    fun i hi => (frame.pattern i (hi.trans_le (signatureTotal view.limit))).trans
      (view.push i hi), frame.slots view.slots,
    (keep _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans view.guard,
    view.equal.after keep, fun k hk => (view.code k hk).after keep⟩

/-- The allocator leaves both the actual script and encoded signature
in their original ranges, for every choice of private stack bytes. -/
theorem FindAllocation.view (grant : FindAllocation scratch g u) (ask : FindRequest f g)
    (find : PatternFind h signature.data z f) (result : PatternOutput j signature.data y z)
    (call : RemovalCall m h signature t x j) (equal : EqualCode j.mem) (size : h.length = 20) :
    FindView h signature.data u.mem := by
  have kept := ask.kept.trans grant.kept
  have origin := result.kept
  rw [← find.mem] at origin
  have full := origin.trans kept
  have length := call.input.2.2.2.2
  refine ⟨size, length, ?_, ?_, grant.slots ask find result,
    (grant.kept _ _ (low (by decide))
      (separate (by decide) (by decide) (by decide))).trans ask.guard,
    equal.after full, fun k hk => (call.code k hk).after full⟩
  · intro i hi
    have oldByte := find.script i hi
    rw [find.program.1] at oldByte
    exact (kept.byte (high (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (hi.trans_eq (keyHashLength size))).trans oldByte
  · intro i hi
    have oldByte := find.push i hi
    rw [find.pattern.1] at oldByte
    have span : Span (bufferLive findSP deletionPtr) patternPtr 523 :=
      bufferCaller (by decide) (by decide) (by decide)
    have bound := hi.trans_le (signatureTotal length)
    exact (grant.caller.2.2.2 _ (span.2 i bound)).trans
      ((ask.frame.byte (separate (by decide) (by decide) (by decide)) bound).trans oldByte)

/-- The comparison can agree only at the twenty-byte push, exactly
when its payload equals the full signature. -/
theorem FindView.matchesAt (view : FindView h bytes m) (cursor : idx ∈ [0, 1, 2, 23, 24, 25]) :
    PatternAt m 0x9000 patternPtr idx (Script.pushEncoding bytes).length 25 ↔
      idx = 2 ∧ bytes = h :=
  keyHashPatternAt view.size view.limit cursor view.script view.push

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
