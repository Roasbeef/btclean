import BtcLean.Impl.ISA.RV64.LegacyMemory

/-!
  # The surroundings of one RV64 calcSignatureHash call

  The routine makes four calls. Between them its inputs stay the same. This
  module names the addresses of one call and all memory facts that every step
  relies on, and shows that they survive each step.

  Checked claims:
  * The facts depend only on bytes that belong to the caller or the runtime
    leaves alone.
  * They give the entry condition of the separator filter.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned)

/-- What a step of the call may do to the memory. -/
structure Calm (H : GoHeap) (S : Digest.Service) (c : Call) (spent : Nat) (m heap : Memory) :
    Prop where
  /-- It may take from the heap. -/
  grown : H.Grown spent m heap
  /-- Safe bytes outside the stack area stay the same. -/
  kept : ∀ x, H.Safe c.sp m x → c.Off S x → heap x = m x
  /-- The slot above the frame, where the caller keeps its own link, stays the
  same too. -/
  link : ∀ i < 8, heap (c.sp + word (240 + i)) = m (c.sp + word (240 + i))

variable {p : Permissions} {H : GoHeap} {S : Digest.Service} {c : Call} {code : List UInt8}
  {m heap out : Memory} {x a : Word} {n spent more size : Nat}

/-- Two steps in a row. -/
theorem Calm.trans (h : Calm H S c spent m heap) (k : Calm H S c more heap out) :
    Calm H S c (spent + more) m out where
  grown := h.grown.trans k.grown
  kept x safe off := (k.kept x (safe.grown h.grown) off).trans (h.kept x safe off)
  link i hi := (k.link i hi).trans (h.link i hi)

/-- A step that writes only the stack area. -/
theorem Calm.stack (records : ∀ x, H.records x → c.Off S x)
    (same : ∀ x, c.Off S x → heap x = m x)
    (link : ∀ i < 8, heap (c.sp + word (240 + i)) = m (c.sp + word (240 + i))) :
    Calm H S c 0 m heap where
  grown := .plain fun x mine => same x (records x mine)
  kept x _ off := same x off
  link := link

/-- An input stays an input. -/
theorem Input.after (h : Input p H S c m x) (step : Calm H S c spent m heap) :
    Input p H S c heap x := ⟨h.read, h.away, h.safe.grown step.grown⟩

/-- An input byte keeps its value. -/
theorem Calm.byte (step : Calm H S c spent m heap) (h : Input p H S c m x) : heap x = m x :=
  step.kept x h.safe h.away

/-- A read of inputs keeps its value. -/
theorem Calm.read (step : Calm H S c spent m heap) (h : Span (Input p H S c m) a n) :
    readLE heap a n = readLE m a n := read_kept (fun _ => step.byte) h

/-- No executable byte lies in the stack area. -/
theorem Frame.text (frame : Frame p H S c size) {t : Word × Array (BitVec 8)} (mem : t ∈ texts) :
    Span (c.Off S) t.1 t.2.size :=
  ⟨(frame.code t mem).2.1, Deletion.codeApart frame.write (frame.code t mem).2⟩

private theorem mapped_after {t : Word × Array (BitVec 8)} {K : Word → Prop}
    (same : ∀ x, K x → heap x = m x) (span : Span K t.1 t.2.size) (image : Mapped t.1 t.2 m) :
    Mapped t.1 t.2 heap := fun i hi => (same _ (span.2 i hi)).trans (image i hi)

/-- The alignment of the transaction depends only on its bytes. -/
theorem aligned_after {P : Word → Prop} {base : Word} (same : ∀ x, P x → heap x = m x)
    (span : Spans P m base) (lined : Aligned m base) : Aligned heap base := by
  have field (off : Nat) (fits : off + 8 ≤ 64) :=
    Spend.TxRead.Spans.keep same (span.header.field off 8 fits)
  have ip : readLE heap (base + 8) 8 = readLE m (base + 8) 8 := field 8 (by decide)
  have op : readLE heap (base + 32) 8 = readLE m (base + 32) 8 := field 32 (by decide)
  have ic : Spend.TxRead.count heap (base + 8) = Spend.TxRead.count m (base + 8) := by
    rw [Spend.TxRead.count, Spend.TxRead.count, BitVec.add_assoc]
    exact congrArg BitVec.toNat (field 16 (by decide))
  have oc : Spend.TxRead.count heap (base + 32) = Spend.TxRead.count m (base + 32) := by
    rw [Spend.TxRead.count, Spend.TxRead.count, BitVec.add_assoc]
    exact congrArg BitVec.toNat (field 40 (by decide))
  refine ⟨lined.header, by rw [ip]; exact lined.ins, by rw [op]; exact lined.outs, ?_, ?_⟩
  · intro j hj
    rw [ic] at hj
    rw [Spend.TxRead.entry, ip,
      Spend.TxRead.Spans.keep same (span.ins.field (8 * j) 8 (by omega))]
    exact lined.input j hj
  intro j hj
  rw [oc] at hj
  rw [Spend.TxRead.entry, op, Spend.TxRead.Spans.keep same (span.outs.field (8 * j) 8 (by omega))]
  exact lined.output j hj

/-- The ranges of the transaction keep a property that a step preserves. -/
theorem spans_mono {P Q : Word → Prop} {base : Word} (h : ∀ x, P x → Q x)
    (span : Spans P m base) : Spans Q m base :=
  ⟨span.header.mono h, span.ins.mono h, span.outs.mono h, fun j hj => (span.input j hj).mono h,
    fun j hj => (span.output j hj).mono h, fun j hj => (span.unlock j hj).mono h,
    fun j hj => (span.lock j hj).mono h⟩

/-- Every step keeps the facts of the call. -/
theorem Env.after (env : Env p H S c code m) (frame : Frame p H S c code.length)
    (step : Calm H S c spent m heap) : Env p H S c code heap := by
  have wide {b : Word} {k : Nat} (h : Span (Input p H S c m) b k) :
      Span (Input p H S c heap) b k := h.mono fun _ h => h.after step
  exact {
    area := env.area.mono fun _ safe => safe.grown step.grown
    whole := fun x low high => step.grown.live x (env.whole x low high)
    guard := wide env.guard
    bound := by rw [step.read env.guard]; exact env.bound
    mark := by rw [step.read env.guard]; exact env.mark
    script := wide env.script
    bytes := fun i hi => (step.byte (env.script.2 i hi)).trans (env.bytes i hi)
    slot := wide env.slot
    records := wide env.records
    hits := wide env.hits
    tables := Separators.tables_kept (fun _ => step.byte) env.slot env.records env.hits env.tables
    barrier := ⟨wide env.barrier.1, (step.read env.barrier.1).trans env.barrier.2⟩
    types := fun t mem => ⟨wide (env.types t mem).1,
      mapped_after (fun _ => step.byte) (env.types t mem).1 (env.types t mem).2⟩
    loaded := fun t mem => by
      obtain ⟨span, image⟩ := env.loaded t mem
      refine ⟨span.mono fun _ safe => safe.grown step.grown, fun i hi => ?_⟩
      exact (step.kept _ (span.2 i hi) ((frame.text mem).2 i hi)).trans (image i hi)
    image := fun x mem => ⟨(env.image x mem).1.after step,
      (step.byte (env.image x mem).1).trans (env.image x mem).2⟩
    tx := spans_mono (fun _ h => h.after step) (env.tx.kept fun _ => step.byte)
    lined := aligned_after (fun _ => step.byte) env.tx env.lined
    sized := env.sized.kept (fun _ => step.byte) env.tx }

/-- The decoded transaction stays the same. -/
theorem Env.body (env : Env p H S c code m) (step : Calm H S c spent m heap) :
    Spend.TxRead.body heap c.tx = Spend.TxRead.body m c.tx := env.tx.body fun _ => step.byte

end BtcLean.Impl.ISA.RV64.Legacy
