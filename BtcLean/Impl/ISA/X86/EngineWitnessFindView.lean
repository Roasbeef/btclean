import BtcLean.Impl.ISA.X86.EngineWitnessFindFrame
import BtcLean.Impl.ISA.X86.ExecuteSmallEqual

import BtcLean.Impl.ISA.Spend.LegacyMatch

/-!
  # The x86-64 deletion loop inputs

  Checked claims:
  * The initial allocation and every permitted loop write preserve the
    two byte strings, code images, goroutine bound and caller slots.
  * The actual pattern can match only the push at byte two.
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

open BtcLean.Impl.ISA.RV64.EngineWitness (high)

/-- Both operands remain live across the independent output allocation. -/
structure FindView (h bytes : List UInt8) (m : Memory) : Prop where
  /-- The locking script commits to twenty bytes. -/
  size : h.length = 20
  /-- The full signature fits one stack element. -/
  limit : bytes.length ≤ 520
  /-- The original script includes exactly the selected commitment. -/
  script : ∀ i (hi : i < (Script.payToPubKeyHashScript h).length),
    m (0x9000 + word i) = (Script.payToPubKeyHashScript h)[i].toBitVec
  /-- The pattern is the canonical encoding of the full signature. -/
  push : ∀ i (hi : i < (Script.pushEncoding bytes).length),
    m (patternPtr + word i) = (Script.pushEncoding bytes)[i].toBitVec
  /-- The two earlier links and five saved arguments remain readable. -/
  slots : FindSlots (Script.pushEncoding bytes).length m
  /-- The goroutine retains the measured stack bound. -/
  guard : readLE m (0x6000 + 16) 8 = 0x7000
  /-- The short comparator remains executable. -/
  equal : EqualCode m
  /-- The script helpers and byte descriptor remain available. -/
  code : PatternCode m

/-- Every allowed loop write preserves all scan inputs. -/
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
    view.equal.after keep, view.code.after keep⟩

/-- Every permitted allocator reply preserves the original script and
the signature push computed by the first helper. -/
theorem FindRequest.view (ask : FindRequest z3 a)
    (answer : BufferGrant findSP deletedPtr (btcdAMD64FindAndDeleteBase + 101) scratch a b)
    (find : PatternFind j h bytes z2 z3) (out : PatternOutput j bytes z1 z2)
    (equal : EqualCode j.mem) (size : h.length = 20) (limit : bytes.length ≤ 520) :
    FindView h bytes b.mem := by
  have keep := ask.kept.trans (bufferExternal (by decide) (by decide) (by decide) answer.keeps)
  refine ⟨size, limit, ?_, ?_, ask.slots answer find out,
    (keep _ _ (low (by decide))
      (separate (by decide) (by decide) (by decide))).trans find.guard,
    equal.after (find.kept.trans keep), find.code.after keep⟩
  · intro i hi
    have data := find.script i hi
    rw [find.program.1] at data
    exact (keep.byte (high (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (hi.trans_eq (keyHashLength size))).trans data
  · intro i hi
    have data := find.push i hi
    rw [find.pattern.1] at data
    have span : Span (bufferKeep findSP deletedPtr) patternPtr 523 :=
      bufferCaller (by decide) (by decide) (by decide)
    have bound := hi.trans_le (signatureTotal limit)
    exact (answer.keeps _ (span.2 i bound)).trans
      ((ask.frame.byte (separate (by decide) (by decide) (by decide)) bound).trans data)

/-- A full pattern match is possible exactly at the hash push when
the signature equals the commitment. -/
theorem FindView.matchesAt (view : FindView h bytes m) (cursor : idx ∈ [0, 1, 2, 23, 24, 25]) :
    PatternAt m 0x9000 patternPtr idx (Script.pushEncoding bytes).length 25 ↔
      idx = 2 ∧ bytes = h :=
  keyHashPatternAt view.size view.limit cursor view.script view.push

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
