import BtcLean.Impl.ISA.RV64.ExecutePositiveDrop

/-!
  # Keeping the positive item across the RV64 DropN return

  The payload allocation misses the whole suspended stack, including
  the future DropN frame. The runtime protects the byte while it
  copies the ignored error. The opcode index update is separate
  from the five saved words and all subsequent engine reads.

  Checked claims:
  * The stack, encoded byte, saved links, engine mode and live
    inputs needed after the drop survive the conversion.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect during : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {buf : Word} {n : Nat} {op : UInt8} {out : Memory} {u : State}

/-- The data needed to resume Step and check the final item.
The script index advances from one to two at script completion. -/
structure PositiveData (p : Permissions) (live : Word → Prop) (m : Memory)
    (old vm main ra buf : Word) (n : Nat) (idx : Word) (out : Memory) : Prop where
  /-- The links and receiver slots still name their original values. -/
  calls : SavedCalls out (base old) vm ra
  /-- The script count, index and ordinary mode fields agree. -/
  plain : Plain out vm idx
  /-- The main stack contains one item. -/
  header : SliceAt out (vm + 288) main 1 1003
  /-- The item is the newly allocated byte slice. -/
  slice : SliceAt out main buf 1 9
  /-- The item encodes the specified positive number. -/
  byte : readLE out buf 1 = BitVec.ofNat 64 n
  /-- The byte is readable by the final stack check. -/
  access : DataAccess p.readable buf 1
  /-- The byte lies outside the active stack frames. -/
  stack : DisjointRead (base old) 296 buf 1
  /-- The byte is outside the engine. -/
  engine : DisjointRead vm 440 buf 1
  /-- The live inputs outside the original caller frame are unchanged. -/
  kept : Preserved live old 296 m out

/-- The dispatcher frame starts 120 bytes below the DropN frame. -/
theorem dropOffset (old : Word) : dispatchBase old + 120 = dropBase old := by
  unfold dispatchBase dropBase
  rw [BitVec.add_assoc]
  rfl

/-- The new byte misses the DropN frame, which is inside the
stack range protected by the preceding allocation. -/
theorem NumberLive.drop (regions : NumberLive live protect old vm main)
    (storage : ByteStorage p protect (numberBase old) buf) :
    DisjointRead (dropBase old) 56 buf 1 := by
  rw [← dropOffset]
  exact (storage.apart regions.stack).flip.storeField 120 56 (by decide)

/-- The end-of-script opcode index write and the DropN return leave
the caller words, engine mode, item header and encoded byte intact. -/
theorem AfterPositive.data
    (req : AfterPositive p live protect m s.mem old vm main ra (r 27) buf op n t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (regions : NumberLive live protect old vm main) (frame : NumberStack p live old vm main)
    (clear : Clear old vm 440) (item : Clear old main 24) (free : StackClear live old)
    (liveDrop : DropLive live during old vm main) (payload : Span during buf 1)
    (drop : Dropped during (storeLE 8 t.mem (vm + 160) 1) (dropBase old) (r 27) u) :
    PositiveData p live m old vm main ra buf n 1 u.mem := by
  have kept := req.kept h
  obtain ⟨_, _, _, _, _, result, header, slice, byte, _⟩ := req
  have stores := drop.2.2.2.2.2.2.2
  have storage := result.1
  have engine := (storage.apart regions.engine).flip
  have sep := (itemEngine h).flip.storeField 160 8 (by decide)
  have stack := (separate clear).1.flip.storeField 160 8 (by decide)
  have calls (off : Word) (fits : off.toNat + 8 ≤ 296) :
      readLE u.mem (base old + off) 8 = readLE t.mem (base old + off) 8 :=
    (drop.stack liveDrop fits).trans
      (DisjointRead.read_store (by simpa using stack.field off.toNat 8 fits) _ _)
  have entry (off : Word) (fits : off.toNat + 8 ≤ 24) :
      readLE u.mem (main + off) 8 = readLE t.mem (main + off) 8 :=
    (drop.item liveDrop item fits).trans
      (DisjointRead.read_store (by simpa using sep.field off.toNat 8 fits) _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_, storage.access.1, (storage.apart regions.step).flip, engine, ?_⟩
  · simp (disch := decide) only [SavedCalls, calls]
    exact result.saved regions clear item
  · simp (disch := decide) only [Plain, drop.engine liveDrop clear, DisjointRead.read_field]
    exact (result.counts regions h clear frame).1
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, drop.engine liveDrop clear,
      DisjointRead.read_field]
    simpa only [SliceAt, BitVec.add_assoc] using header
  · simp (disch := decide) only [SliceAt, entry]
    exact slice
  · exact (stores _ _ payload (regions.drop storage)).trans
      (((engine.storeField 160 8 (by decide)).read_store _ _).trans byte)
  intro a k span outside
  have safe := (free a k span outside).2.1.storeField 72 56 (by decide)
  exact (stores _ _ (span.mono liveDrop.original) safe).trans (kept a k span outside)

end BtcLean.Impl.ISA.RV64.Execute
