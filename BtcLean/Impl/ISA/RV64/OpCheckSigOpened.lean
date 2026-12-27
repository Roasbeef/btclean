import BtcLean.Impl.ISA.GoReads
import BtcLean.Impl.ISA.RV64.ExecuteCheckFields
import BtcLean.Impl.ISA.RV64.OpCheckSigImages
import BtcLean.Impl.ISA.RV64.OpCheckSigShared
import BtcLean.Impl.ISA.Spend.BodyMoved
import BtcLean.Impl.ISA.StackSparedRead

/-!
  # The inputs of the RV64 CHECKSIG opcode inside the engine

  Checked claims:
  * The linked data, the transaction and the arguments of NewEngine give the
    opcode all its inputs.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word LiveTables)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Execute (CheckFields)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Spend.TxRead

variable {p : Permissions} {H : GoHeap} {S V E : Service} {a : StackArea} {c : Call}
  {live : Word → Prop} {old pair main b : Word} {m heap : Memory} {r : Nat → Word} {n : Nat}
  {flags : Script.Flags} {script sig key : List UInt8}

/-- A far range is live and outside the frame of the wrapper. -/
theorem far_span (span : Span (Far p live old) b n) :
    Span live b n ∧ DisjointRead old 296 b n :=
  ⟨span.mono fun _ h => h.live, fun i hi => (span.2 i hi).away⟩

/-- The engine keeps every far byte. -/
theorem Far.byte {x : Word} (far : Far p live old x) (kept : Preserved live old 296 m heap) :
    heap x = m x := by
  have span : Span (Far p live old) x 1 := ⟨by have := x.isLt; omega, fun i hi => by
    obtain rfl : i = 0 := by omega
    simpa using far⟩
  obtain ⟨one, two⟩ := far_span span
  have eq := kept x 1 one two
  rw [readByte, readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- A far range is an input of the opcode. -/
theorem Shared.inputs (h : Shared H a live old c.vm pair main heap)
    (span : Span (Far p live old) b n) : Span (a.Input p H heap) b n := by
  obtain ⟨one, two⟩ := far_span span
  have spared := h.live b n one two
  exact ⟨spared.1, fun i hi => (spared.2 i hi).input (span.2 i hi).read⟩

/-- The opcode has all its inputs when the engine holds the flags and the
transaction, and the cursor describes the running script. -/
theorem Images.env_at {txs sc : Word} (images : Images p H live old S V E a c.thread m)
    (around : Shared H a live old c.vm pair main heap)
    (kept : Preserved live old 296 m heap)
    (flagged : readLE heap (c.vm + 0) 4 = Spend.flagWord flags)
    (copied : ∀ k : Fin 8, readLE heap (c.vm + 8 + BitVec.ofNat 64 (8 * k.val)) 8 =
      readLE m (txs + BitVec.ofNat 64 (8 * k.val)) 8)
    (index : readLE heap (c.vm + 72) 8 = word c.index)
    (cached : readLE heap (c.vm + 88) 8 = sc)
    (cache : SigCache.Allowed p V.allows (Far p live old) m sc)
    (route : Execute.Route c.witness c.vm heap ∧ readLE heap (c.vm + 424) 8 = 0)
    (tables : LiveTables heap btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (read : Span p.readable c.vm 440) (lined : c.vm.toNat % 8 = 0)
    (cursor : c.cur.At p H a c.vm script heap)
    (spans : Spans (Far p live old) m txs) (aligned : Aligned m txs) (sized : Sized m txs)
    (keyAt : SigParse.Bytes p H a heap c.slices.key key)
    (sigAt : SigParse.Bytes p H a heap c.slices.sig sig) :
    Env p H S V E a c flags script sig key heap ∧ body heap (c.vm + 8) = body m txs := by
  have byte (x : Word) (far : Far p live old x) : heap x = m x := far.byte kept
  have input {b : Word} {n : Nat} (span : Span (Far p live old) b n) := around.inputs span
  have single {x : Word} (far : Far p live old x) : a.Input p H heap x := by
    have span := input (b := x) (n := 1) ⟨by have := x.isLt; omega, fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using far⟩
    simpa using span.2 0 (by decide)
  have engine : Span (a.Input p H heap) c.vm 440 :=
    ⟨around.engine.1, fun i hi => (around.engine.2 i hi).input (read.2 i hi)⟩
  have readFar {b : Word} {n : Nat} (span : Span (Far p live old) b n) :
      readLE heap b n = readLE m b n := kept _ _ (far_span span).1 (far_span span).2
  have service {s : Service} (mem : s ∈ [S, V, E]) (x : Word) (im : s.image x) :
      a.Input p H heap x ∧ heap x = s.bytes x := by
    obtain ⟨far, eq⟩ := images.services s mem x im
    exact ⟨single far, (byte x far).trans eq⟩
  have data {t : Word × Array (BitVec 8)} (mem : t ∈ datas) :
      Span (a.Input p H heap) t.1 t.2.size ∧ Mapped t.1 t.2 heap := by
    obtain ⟨span, mapped⟩ := images.data t mem
    exact ⟨input span, fun i hi => (byte _ (span.2 i hi)).trans (mapped i hi)⟩
  have code {t : Word × Array (BitVec 8)} (mem : t ∈ codes) :
      Span (H.Safe a.sp heap) t.1 t.2.size ∧ Mapped t.1 t.2 heap := by
    have loaded := (images.code t mem).after kept
    exact ⟨(around.live _ _ loaded.2.2.1 loaded.2.2.2).mono fun _ h => h.safe, loaded.1⟩
  have same : SameHeader heap txs (c.vm + 8) := fun k => by
    refine (copied k).trans (readFar ?_).symm
    exact spans.header.field (8 * k.val) 8 (by have := k.isLt; omega)
  have there := spans.kept byte
  refine ⟨?_, same.body.trans (spans.body byte)⟩
  exact {
    used := around.used
    guard := input images.guard.1
    bound := by rw [readFar images.guard.1]; exact images.bound
    mark := by rw [readFar images.guard.1]; exact images.mark
    barrier := ⟨input images.barrier.1, (readFar images.barrier.1).trans images.barrier.2⟩
    flags := ⟨by simpa using engine.field 0 4 (by decide), by simpa using flagged⟩
    data := fun t mem => data (by simp only [datas, List.mem_append]; exact .inr (.inl mem))
    loaded := fun t mem => code (.tail _ (List.mem_append_right _ mem))
    image := service (by simp)
    keyAt := keyAt
    sigAt := sigAt
    cursor := cursor
    engine := engine
    route := route
    cache := cached.symm ▸ cache.now (fun _ => single) byte
    index := index
    tx := same.spans (there.mono fun _ => single) (engine.field 8 64 (by decide))
    lined := same.aligned (Legacy.aligned_after byte spans aligned) (by
      rw [BitVec.toNat_add]
      have := around.engine.1
      change (c.vm.toNat + 8) % _ % 8 = 0
      omega)
    sized := same.sized (sized.kept byte spans)
    slot := input images.slot
    records := input images.records
    hits := input images.hits
    tables := tables
    scalar := ⟨single images.scalar.1, (byte _ images.scalar.1).trans images.scalar.2⟩
    types := fun t mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact data (.head _)
      exact data (by simp only [datas, List.mem_append]; exact .inr (.inr mem))
    code := fun t mem => code (.tail _ (List.mem_append_left _ mem))
    images := ⟨service (by simp), service (by simp)⟩ }

/-- The opcode has all its inputs at every point where the engine still holds
the arguments of NewEngine. -/
theorem Images.env (images : Images p H live old S V E a c.thread m)
    (plain : c.witness = false) (around : Shared H a live old c.vm pair main heap)
    (kept : Preserved live old 296 m heap) (opened : CheckFields c.vm pair r m heap)
    (tables : LiveTables heap btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (read : Span p.readable c.vm 440 ∧ Span p.readable pair 48) (lined : c.vm.toNat % 8 = 0)
    (word_ : (r 15).truncate 32 = Spend.btcdFlagWord flags)
    (cache : SigCache.Allowed p V.allows (Far p live old) m (r 16))
    (at_ : r 14 = word c.index)
    (cursor : c.cur = ⟨pair, 2, 1, r 10, (r 12).toNat, 0⟩) (size : r 11 = word script.length)
    (spans : Spans (Far p live old) m (r 13)) (aligned : Aligned m (r 13))
    (sized : Sized m (r 13)) (scriptAt : SigParse.Bytes p H a heap (r 10) script)
    (keyAt : SigParse.Bytes p H a heap c.slices.key key)
    (sigAt : SigParse.Bytes p H a heap c.slices.sig sig) :
    Env p H S V E a c flags script sig key heap ∧ body heap (c.vm + 8) = body m (r 13) := by
  have engine : Span (a.Input p H heap) c.vm 440 :=
    ⟨around.engine.1, fun i hi => (around.engine.2 i hi).input (read.1.2 i hi)⟩
  have headers : Span (a.Input p H heap) pair 48 :=
    ⟨around.pair.1, fun i hi => (around.pair.2 i hi).input (read.2.2 i hi)⟩
  have record : pair + word 1 * 24 = pair + 24 := by rw [word]; simp
  refine images.env_at around kept (opened.flags.trans (by rw [word_]; rfl)) opened.tx
    (opened.index.trans at_) opened.cache cache
    ⟨plain ▸ opened.legacy.1, opened.legacy.2⟩ tables read.1 lined ?_ spans
    aligned sized keyAt sigAt
  rw [cursor]
  have locking := opened.locking
  simp only [NewEngine.SliceAt, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat]
    at locking
  refine ⟨engine.field 128 48 (by decide), opened.scripts, opened.place, ?_, ?_, scriptAt⟩
  · rw [SigParse.Cursor.record, record]
    exact headers.field 24 24 (by decide)
  · rw [SigParse.Cursor.record, record]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact ⟨locking.1, locking.2.1.trans size, locking.2.2.trans (by simp [word])⟩

end BtcLean.Impl.ISA.RV64.OpCheckSig
