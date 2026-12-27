import BtcLean.Impl.ISA.RV64.DoubleHash
import BtcLean.Impl.ISA.RV64.DoubleHashParts
import BtcLean.Impl.ISA.RV64.LegacyEnv

/-!
  # The double hash of a signing copy on RV64

  calcSignatureHash calls DoubleHashRaw with a closure. The closure writes the
  edited transaction and the hash type to a SHA-256 digest. This joins the
  proofs of the two routines and shows that they meet the interface that the
  signature hash relies on.

  Checked claims:
  * The machine code of DoubleHashRaw, of the closure and of the transaction
    serializer returns the double SHA-256 of the signing preimage. Only the
    runtime calls and the SHA-256 methods remain library calls.
-/

namespace BtcLean.Impl.ISA.RV64.Digest

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Service} {c : Call} {e fee : Nat}
  {hashType : UInt32} {s : State}

/-- The frame that DoubleHashRaw opens below its caller. -/
private theorem Entry.frame (entry : Entry p H S c hashType s) (deep : 104 ≤ S.depth) :
    GoFrame p H ⟨c.sp - word 104, S.depth - 104, 152⟩ c.thread (Input p H S c s.mem) s.mem
      s.mem := by
  have own : GoFrame p H ⟨c.sp, S.depth, 48⟩ c.thread (Input p H S c s.mem) s.mem s.mem := {
    held := ⟨entry.deep, entry.write, entry.read, entry.records⟩
    aligned := entry.aligned
    used := ⟨entry.area, entry.whole⟩
    guard := ⟨entry.guard.1, entry.guard.2.mono fun _ h => h.read, entry.guard.2⟩
    bound := entry.bound
    mark := entry.mark
    off := fun _ h => h.away
    same := fun _ _ => rfl
    safe := fun _ h => h.safe }
  exact own.callee (k := 104) (d := S.depth - 104) (top := 152) (by dsimp only; omega)
    le_rfl (by decide)

/-- DoubleHashRaw and the signing closure compute the hash that the signature
hash relies on. -/
theorem hashes_run (covers : Covers p H S e fee)
    (cached : ∀ m, 0 < H.room m → writerAssert.Cached p H m) (makes : GoType.Makes p lib H e)
    (calls : ShaWrites p lib H e fee) (pool : Wire.Pool p lib H e) : Hashes p lib H S := by
  intro c hashType s entry
  have deep := covers.deep
  have cost := covers.fee
  have room := entry.room
  have low := entry.deep
  have frame := entry.frame (by omega)
  have base : (c.sp - word 104).toNat = c.sp.toNat - 104 := StackArea.below_nat (by omega)
  have back : c.sp = c.sp - word 104 + 104 := (BitVec.sub_add_cancel _ _).symm
  have image {b : Word} {n : Nat} (span : Span S.image b n) :
      Span (Input p H S c s.mem) b n := span.mono fun x mem => (entry.image x mem).1
  have loaded {t : Word × Array (BitVec 8)} (span : Span S.image t.1 t.2.size)
      (mapped : Btcd.RiscV.Text.Mapped t.1 t.2 S.bytes) :
      Btcd.RiscV.Text.Mapped t.1 t.2 s.mem :=
    fun i hi => (entry.image _ (span.2 i hi)).2.trans (mapped i hi)
  have code : ∀ t ∈ codeParts, Linked p (Input p H S c s.mem) s.mem t := fun t mem => by
    obtain ⟨ex, span, mapped⟩ := covers.code t mem
    exact ⟨ex, image span, loaded span mapped⟩
  have consts : ∀ t ∈ constantParts, Constant p (Input p H S c s.mem) s.mem t := fun t mem => by
    obtain ⟨span, mapped⟩ := covers.constants t mem
    exact ⟨(image span).mono fun _ h => h.read, image span, loaded span mapped⟩
  have cell := image covers.cell
  obtain ⟨func, work, type⟩ := entry.captured
  have short := entry.short
  have serial := Wire.closure_serializes (depth := S.depth - 104) (hashType := hashType) calls pool
    (by omega) (fun t mem => code t (List.mem_append_right _ mem))
    (fun t mem => consts t (List.mem_append_right _ mem))
    ⟨cell.mono fun _ h => h.read, cell⟩ (Legacy.spans_mono (fun _ h => ⟨h.read, h⟩) entry.tx)
    entry.lined entry.full short
    ⟨entry.closure.1, entry.closure.2.mono fun _ h => h.read, entry.closure.2⟩
    ⟨work, by rw [type]; simp⟩
  rw [← entry.arg] at serial
  have size : (Codec.encode hashType).length = 4 := rfl
  refine (HashDriver.run (fun t mem => code t (List.mem_append_left _ mem))
    (fun t mem => consts t (List.mem_append_left _ mem)) frame entry.pc
    (entry.stack.trans back) entry.thread (by rw [← back, base]; omega)
    (by rw [entry.back]; exact entry.even) (cached _ (by have := covers.some; omega)) makes
    calls.toShaCalls (by omega)
    (by
      rw [entry.arg]
      have span := entry.closure.2.field 0 8 (by decide)
      rw [show c.closure + BitVec.ofNat 64 0 = c.closure from BitVec.add_zero _] at span
      exact ⟨entry.closure.1, span.mono fun _ h => h.read, span⟩)
    (by rw [entry.arg]; exact func) (by decide) serial
    (by rw [List.length_append, size]; omega) (by omega)).mono
    fun u ⟨upc, usp, ug, value, effect⟩ => ?_
  have slot : c.sp - word 104 + 112 = c.sp + 8 := by
    rw [show c.sp + 8 = c.sp - word 104 + 104 + 8 by rw [← back], BitVec.add_assoc]
    rfl
  refine {
    pc := upc.trans entry.back
    stack := usp.trans entry.stack
    thread := ug
    digest := by rw [← slot]; exact value
    grown := ⟨effect.grown.live, by have := effect.grown.room; omega⟩
    kept := fun x safe off => effect.kept x (safe.deeper (by rw [base]; omega)) ?_ }
  intro r mem
  simp only [HashDriver.area, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · have place := x.isLt
    have bound := c.sp.isLt
    dsimp only
    rw [BitVec.toNat_sub, base]
    rcases safe.high with small | big <;> omega
  rw [slot]
  exact off

end BtcLean.Impl.ISA.RV64.Digest
