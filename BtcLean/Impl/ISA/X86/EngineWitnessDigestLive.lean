import BtcLean.Impl.ISA.X86.EngineWitnessDigestInvoke

/-!
  # Live payloads at the x86-64 hash entry

  Checked claims:
  * All live reads outside the frame survive the allocation and CALL.
  * The engine retains both stack entries and the pointers into the
    original scriptSig still read both selected payloads.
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

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)
open BtcLean.Impl.ISA.Scan (Framed)
variable {t : State}

/-- The only writes beyond the new digest are the link and saved pointer. -/
theorem DigestCall.writes (call : DigestCall sig signature key out t) :
    Framed (zeroDigest out.mem) t.mem hashFrame 448 := by
  rw [call.memory, hashInvoke]
  iterate 2
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The frame and digest are disjoint from every protected read. -/
theorem DigestCall.keep (call : DigestCall sig signature key out t)
    {a : Word} {n : Nat} (held : RV64.Span (prior 4) a n)
    (gap : DisjointRead hashFrame 448 a n) :
    readLE t.mem a n = readLE out.mem a n := by
  have lower : Keeps (prior 4) out.mem (zeroDigest out.mem) :=
    (digestResumes out).2.2.2.2.2.2.2
  exact (call.writes _ _ gap).trans (lower.read held)

/-- The allocation and CALL leave earlier protected reads unchanged. -/
theorem DigestCall.preserved (call : DigestCall sig signature key out t)
    (before : Core.Heap.Preserved live old 296 m out.mem) :
    Core.Heap.Preserved live old 296 m t.mem := by
  intro x n held gap
  have lower : RV64.Span (prior 4) x n :=
    held.mono fun _ h => lt_of_lt_of_le h.1 (by decide : 0x4000000 ≤ (window 4).toNat)
  exact (call.keep lower (outside (by decide) (by decide) held gap)).trans (before x n held gap)

/-- The engine's live fields, including the main stack header, are untouched. -/
theorem DigestCall.engine (call : DigestCall sig signature key out t)
    (off n : Nat) (fits : off + n ≤ 440) :
    readLE t.mem (window 0 + word off) n = readLE out.mem (window 0 + word off) n :=
  call.keep ((priorSpan (a := window 0) (n := 440) (by decide)).field off n fits)
    (frameApart.field off n fits)

/-- Both retained slices still point at their exact scriptSig payloads. -/
theorem DigestCall.item {j pos : Nat} {token : Script.Token}
    (call : DigestCall sig signature key out t)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (small : sig.length ≤ 10000)
    (before : Core.Heap.Preserved live old 296 m out.mem)
    (item : PushItem permissions out.mem (window 2) 0xc000 sig.length pos sig.length j token)
    (bound : j < 2) :
    PushItem permissions t.mem (window 2) 0xc000 sig.length pos sig.length j token := by
  have raw : (word sig.length).toNat = sig.length := by
    simp [word]
    omega
  have saved : ∀ off n : Nat, off + n ≤ 24 * (j + 1) →
      readLE t.mem (window 2 + word off) n = readLE out.mem (window 2 + word off) n := by
    intro off n fits
    have stack : DisjointRead hashFrame 448 (window 2) 48 :=
      separate (by decide) (by decide) (by decide)
    have all : RV64.Span (prior 4) (window 2) 48 := priorSpan (by decide)
    exact call.keep (all.field off n (by omega)) (stack.field off n (by omega))
  have extend := fun h => PushItem.keep (token := token) (pos := pos)
    (d := j) h src before (call.preserved before) saved
  rw [raw] at extend
  exact extend item

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
