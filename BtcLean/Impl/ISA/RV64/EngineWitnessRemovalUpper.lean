import BtcLean.Impl.ISA.RV64.EngineWitnessRemoved

/-!
  # Caller storage above the RV64 signature-removal frame

  The callee uses four argument words above the caller's link. The
  link itself and all higher storage before the new allocations stay
  live through the two independent stack choices.

  Checked claims:
  * The pattern construction preserves caller reads outside those words.
  * The deletion allocation and the complete scan preserve the same reads.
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

variable {output : List UInt8} {changed : Bool}

variable {cut : Nat} {link : Word}

/-- A read from the base method's link through the preceding client
objects survives unless it overlaps a callee argument slot. -/
def RemovalUpper (m heap : Memory) : Prop :=
  ∀ a k, removalSP.toNat ≤ a.toNat → a.toNat + k ≤ patternPtr.toNat →
    DisjointRead (removalSP + 8) 32 a k → readLE heap a k = readLE m a k

/-- Two calls preserving the same upper reads compose. -/
theorem RemovalUpper.trans {final : Memory} (left : RemovalUpper m heap)
    (right : RemovalUpper heap final) : RemovalUpper m final :=
  fun _ _ lo hi gap => (right _ _ lo hi gap).trans (left _ _ lo hi gap)

/-- Every bounded caller read is below the new arrays and above
the private stack of either allocation. -/
theorem RemovalUpper.buffer (keep : Keeps (bufferLive sp buf) m heap)
    (floor : 0x7000 ≤ sp.toNat) (before : sp.toNat ≤ removalSP.toNat)
    (after : patternPtr.toNat ≤ buf.toNat) : RemovalUpper m heap :=
  fun _ _ lo hi _ => keep.read (bufferCaller floor (before.trans lo) (hi.trans after))

/-- The removal prologue touches precisely four argument words
above the base method's saved return link. -/
theorem PatternCall.upper (start : PatternCall j k) : RemovalUpper j.mem k.mem := by
  intro a n lo hi gap
  have sep : DisjointRead patternEntrySP 8 a n :=
    separate (by decide) (hi.trans (by decide)) (.inl (le_trans (by decide) lo))
  rw [start.mem, removeSaved, show patternEntrySP + 0 = patternEntrySP by decide,
    show patternEntrySP + 64 = removalSP + 8 + 0 by decide,
    show patternEntrySP + 72 = removalSP + 8 + 8 by decide,
    show patternEntrySP + 80 = removalSP + 8 + 16 by decide,
    show patternEntrySP + 88 = removalSP + 8 + 24 by decide]
  rw [DisjointRead.read_store, DisjointRead.read_store, DisjointRead.read_store,
    DisjointRead.read_store, sep.read_store]
  · exact gap.storeField 24 8 (by decide)
  · exact gap.storeField 16 8 (by decide)
  · exact gap.storeField 8 8 (by decide)
  exact gap.storeField 0 8 (by decide)

/-- From the encoder's guard to the complete pattern, all other
upper caller storage stays intact for every allocation response. -/
theorem PatternOutput.upper (result : PatternOutput j bytes y z)
    (start : PatternCall j k) (request : PatternRequest bytes k l)
    (grant : PatternAllocation scratch bytes l u) (fill : PatternFilled j bytes u v)
    (move : PatternMove j bytes v w) (copy : PatternCopy bytes w y) :
    RemovalUpper j.mem z.mem := by
  have first : Framed k.mem l.mem patternSP 112 := by
    rw [request.mem]
    exact patternMemory_frame
  have header : Framed u.mem v.mem patternPtr 3 := by
    rw [fill.mem]
    exact patternHeader_bound fill.limit
  have saved : Framed v.mem w.mem patternSP 88 := by
    rw [move.mem]
    exact patternResult_frame
  have alloc := RemovalUpper.buffer grant.caller.2.2.2 (by decide) (by decide) (by decide)
  intro a n lo hi gap
  have small := hi.trans (by decide : patternPtr.toNat ≤ 2 ^ 64)
  rw [result.mem,
    copy.bounded move fill.limit _ _ (separate (by decide) small (.inr hi)),
    saved _ _ (separate (by decide) small (.inl (le_trans (by decide) lo))),
    header _ _ (separate (by decide) small (.inr hi)), alloc _ _ lo hi gap,
    first _ _ (separate (by decide) small (.inl (le_trans (by decide) lo))),
    start.upper _ _ lo hi gap]

/-- The scanner and its final output leave the original argument
area, all links and the rest of the upper caller intact. -/
theorem Removed.upper (result : Removed h bytes s t)
    (grant : FindAllocation scratch g u) (ask : FindRequest f g)
    (find : PatternFind h bytes z f) (same : s.mem = u.mem) :
    RemovalUpper z.mem t.mem := by
  have alloc := RemovalUpper.buffer grant.caller.2.2.2 (by decide) (by decide) (by decide)
  intro a n lo hi gap
  have small := hi.trans (by decide : patternPtr.toNat ≤ 2 ^ 64)
  rw [result.frame _ _
    (separate (by decide) small (.inl (le_trans (by decide) lo)))
    (separate (by decide) small (.inl (le_trans (by decide) lo)))
    (separate (by decide) small (.inr (hi.trans (by decide)))),
    same, alloc _ _ lo hi gap, ask.frame _ _
      (separate (by decide) small (.inl (le_trans (by decide) lo))), find.mem]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
