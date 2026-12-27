import BtcLean.Impl.ISA.X86.PayToHashImage
import BtcLean.Impl.ISA.X86.PayToHashStack

/-!
  # What stays the same during a P2SH spend on x86-64

  Checked claims:
  * Two runs in a row keep what both keep.
  * Code and tables that were inputs at the start are still in place, also after
    new objects joined the inputs.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Execute (EngineKept)
open BtcLean.Impl.ISA.Segwit (Fields Holds)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (World Site Since)

variable {p : Permissions} {H : GoHeap} {g x : Word} {a : StackArea} {i j n cost more : Nat}
  {I J K : Word → Prop} {start m heap out : Memory} {k : Site} {v : View}

/-- Between two memories of one run of Execute, the inputs keep their values,
new objects may join them, at most `cost` was taken from the heap, and only the
counters and the tokenizer of the engine may differ. -/
structure Trail (p : Permissions) (H : GoHeap) (vm : Word) (I J : Word → Prop) (cost : Nat)
    (m heap : Memory) : Prop where
  /-- The inputs are still inputs. -/
  more : ∀ x, I x → J x
  /-- They keep their values. -/
  same : ∀ x, I x → heap x = m x
  /-- What was taken from the heap. -/
  grown : H.Grown cost m heap
  /-- The other fields of the engine are unchanged. -/
  engine : EngineKept vm m heap
  /-- The assertion cache of the runtime stays valid. -/
  cached : writerAssert.Cached p H m → writerAssert.Cached p H heap

/-- The start of a run. -/
theorem Trail.refl {vm : Word} : Trail p H vm I I 0 m m :=
  ⟨fun _ h => h, fun _ _ => rfl, .refl, .refl, id⟩

/-- Two parts of a run. -/
theorem Trail.trans {vm : Word} (h : Trail p H vm I J cost m heap)
    (l : Trail p H vm J K more heap out) :
    Trail p H vm I K (cost + more) m out :=
  ⟨fun x mem => l.more x (h.more x mem),
    fun x mem => (l.same x (h.more x mem)).trans (h.same x mem),
    h.grown.trans l.grown, h.engine.trans l.engine, l.cached ∘ h.cached⟩

/-- Steps of the loop. -/
theorem _root_.BtcLean.Impl.ISA.X86.Execute.Since.trail (h : Since p H I k cost n m heap) :
    Trail p H k.vm I I cost m heap :=
  ⟨fun _ mem => mem, h.frame.same, h.grown, h.engine, h.cached⟩

/-- A frame with more inputs is a frame of the first ones. -/
theorem back (f : GoFrame p H a g J start m) (guard : Span I (g + 16) 8) (more : ∀ x, I x → J x)
    (same : ∀ x, I x → start x = out x) : GoFrame p H a g I out m where
  held := f.held
  aligned := f.aligned
  used := f.used
  guard := ⟨f.guard.1, f.guard.2.1, guard⟩
  bound := by
    rw [← Taproot.read_kept (P := fun x => start x = out x) (fun _ h => h) (guard.mono same)]
    exact f.bound
  mark := by
    rw [← Taproot.read_kept (P := fun x => start x = out x) (fun _ h => h) (guard.mono same)]
    exact f.mark
  off x mem := f.off x (more x mem)
  same x mem := (f.same x (more x mem)).trans (same x mem)
  safe x mem := f.safe x (more x mem)

/-- A call that spares more inputs also spares the first ones. -/
theorem enter_back {slots : Nat} {base : Word} {code : Array (BitVec 8)} {s : State}
    (h : GoEnter p H n slots base code J m s) (guard : Span I (s.regs 14 + 16) 8)
    (more : ∀ x, I x → J x) (same : ∀ x, I x → m x = start x) :
    GoEnter p H n slots base code I start s :=
  ⟨h.run, h.loaded, h.canonical, back h.frame guard more same⟩

/-- The code and the tables are still in place. -/
theorem Image.along (h : Image p I start) (f : GoFrame p H a g I start m)
    (more : ∀ x, I x → J x) : Image p J m where
  user := h.user
  code t mem := ⟨(h.code t mem).1, (h.code t mem).2.1.mono more, (h.code t mem).now f⟩
  data t mem := ⟨(h.data t mem).1, (h.data t mem).2.1.mono more, (h.data t mem).now f⟩
  opcodes :=
    { slot := h.opcodes.slot.mono fun _ r => ⟨r.1, more _ r.2⟩
      records := h.opcodes.records.mono fun _ r => ⟨r.1, more _ r.2⟩
      hits := h.opcodes.hits.mono fun _ r => ⟨r.1, more _ r.2⟩
      barrier := h.opcodes.barrier.mono fun _ r => ⟨r.1, more _ r.2⟩
      live := (h.opcodes.now f).1
      off := (h.opcodes.now f).2 }
  named := by
    have row : Span I (Tokenizer.record btcdAMD64OpcodesBase 136) 32 :=
      (h.opcodes.records.field (136 * 32) 32 (by decide)).mono fun _ r => r.2
    exact ⟨(f.read (row.field 8 8 (by decide))).trans h.named.1,
      (f.read (row.field 16 8 (by decide))).trans h.named.2⟩

end BtcLean.Impl.ISA.X86.PayToHash
