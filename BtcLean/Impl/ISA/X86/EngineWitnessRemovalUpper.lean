import BtcLean.Impl.ISA.X86.EngineWitnessRemoved

/-!
  # The x86-64 base verifier's retained caller words

  Checked claims:
  * The encoder and scanner leave all upper caller storage intact
    above the four argument slots, up to the first fresh allocation.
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

/-- Every caller read above the four argument slots and below the
first new backing array remains unchanged. -/
def RemovalUpper (m heap : Memory) : Prop :=
  ∀ (a : Word) (n : Nat), (removalSP + 40).toNat ≤ a.toNat → a.toNat + n ≤ patternPtr.toNat →
    readLE heap a n = readLE m a n

/-- The encoder's stores, arbitrary allocator scratch and measured
move all stay outside the caller's active upper interval. -/
theorem PatternOutput.upper (result : PatternOutput j signature.data z1 z2)
    (start : PatternEntry j l) (request : PatternAllocation signature l k)
    (grant : BufferGrant patternAllocSP patternPtr
      (patternLink signature.data.length) scratch k g)
    (header : PatternHeader signature g o) (move : PatternMove signature j o dest)
    (copy : PatternCopy signature.data dest z1)
    (limit : signature.data.length ≤ 520) : RemovalUpper j.mem z2.mem := by
  intro addr n lo hi
  have bound := hi.trans (by decide : patternPtr.toNat ≤ 2 ^ 64)
  have headerGap : DisjointRead patternPtr 523 addr n := separate (by decide) bound (.inr hi)
  have width := signatureTotal limit
  rw [signaturePush limit, List.length_append] at width
  have safe : DisjointRead patternPtr (signatureHeader signature.data).length addr n :=
    fun i hi => le_trans (by omega) (headerGap i hi)
  have alloc : readLE g.mem addr n = readLE k.mem addr n :=
    grant.keeps.read (bufferCaller (by decide) (le_trans (by decide) lo) hi)
  rw [result.mem, copy.bounded move limit _ _ headerGap,
    move.frame _ _ (separate (by decide) bound (.inl (le_trans (by decide) lo))),
    header.frame _ _ safe, alloc,
    request.both start _ _ (separate (by decide) bound (.inl (le_trans (by decide) lo)))]

/-- The second link, allocation and entire scan leave the same upper
caller interval available after both checked returns. -/
theorem Removed.upper (result : Removed h bytes s t) (first : RemovalUpper j.mem z2.mem)
    (find : PatternFind j h bytes z2 z3) (ask : FindRequest z3 a)
    (answer : BufferGrant findSP deletedPtr (btcdAMD64FindAndDeleteBase + 101) temp a b)
    (same : s.mem = b.mem) : RemovalUpper j.mem t.mem := by
  intro addr n lo hi
  have bound := hi.trans (by decide : patternPtr.toNat ≤ 2 ^ 64)
  have alloc : readLE b.mem addr n = readLE a.mem addr n :=
    answer.keeps.read (bufferCaller (by decide) (le_trans (by decide) lo)
      (hi.trans (by decide)))
  rw [result.frame _ _ (separate (by decide) bound (.inl (le_trans (by decide) lo)))
      (separate (by decide) bound (.inr (hi.trans (by decide)))),
    same, alloc, ask.frame _ _ (separate (by decide) bound (.inl (le_trans (by decide) lo))),
    find.mem, DisjointRead.read_store (separate (by decide) bound (.inl (le_trans (by decide) lo))),
    first _ _ lo hi]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
