import BtcLean.Impl.ISA.RV64.ExecutePushData

/-!
  # The occupied stack across the RV64 alternate-stack drop.

  The ignored error conversion can change the local DropN frame.
  Its live set must cover the occupied stack headers as well as
  the earlier inputs, engine and saved calls.

  Checked claims:
  * The index store and conversion retain the full pushed prefix.
  * Step's final engine stores preserve that prefix and the flags.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

variable {prior tokens : List Script.Token}
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
variable {out : Memory} {pk : List UInt8}

private theorem slotApart {a : Word} {k : Nat} {off : Word}
    (apart : DisjointRead a k main (24 * 1003)) (bound : i < 1003)
    (fits : off.toNat + 8 ≤ 24) :
    DisjointRead a k (StackPush.slot main i + off) 8 := by
  simpa [StackPush.slot, word] using
    (apart.field (24 * i) 24 (by omega)).field off.toNat 8 fits

/-- The index update and linked drop preserve all stack items
when the occupied headers are live across the runtime conversion. -/
theorem PushData.dropped {next : Word}
    (state : PushData p live m old vm main ra data index n tokens heap)
    (req : Dropped protect (storeLE 8 heap (vm + 160) next) (dropBase old) g t)
    (engine : Allocated p live old vm 440) (regions : DropLive live protect old vm main)
    (occupied : Span protect main (24 * tokens.length))
    (clear : Clear old vm 440) (free : StackClear live old)
    (apart : DisjointRead vm 440 main (24 * 1003))
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (bound : tokens.length ≤ 1000) :
    PushData p live m old vm main ra data index n tokens t.mem := by
  have keep : Preserved live old 296 m t.mem := by
    have update : Preserved live old 296 m (storeLE 8 heap (vm + 160) next) :=
      engine.preserved state.kept (Framed.write (by decide) (fun _ _ _ => rfl))
    intro a k alive outside
    have safe := (free a k alive outside).2.1.storeField 72 56 (by decide)
    exact (req.2.2.2.2.2.2.2 a k (alive.mono regions.original) safe).trans
      (update a k alive outside)
  have stack (off : Word) (fits : off.toNat + 8 ≤ 296) :
      readLE t.mem (base old + off) 8 = readLE heap (base old + off) 8 := by
    have sep := (separate clear).1.flip.storeField 160 8 (by decide)
    exact (req.stack regions fits).trans
      (DisjointRead.read_store (by simpa using sep.field off.toNat 8 fits) _ _)
  have drop : DisjointRead (dropBase old) 56 main (24 * 1003) := by
    have addr : dispatchBase old + 120 = dropBase old := by
      rw [dispatchBase, BitVec.add_assoc]
      rfl
    rw [← addr]
    exact array.storeField 120 56 (by decide)
  have slots : PriorSlots main tokens.length heap t.mem := by
    intro i hi off fits
    have alive : Span protect (StackPush.slot main i + off) 8 := by
      simpa [StackPush.slot, word] using
        (occupied.field (24 * i) 24 (by omega)).field off.toNat 8 fits
    exact (req.2.2.2.2.2.2.2 _ _ alive (slotApart drop (by omega) fits)).trans
      ((slotApart (apart.storeField 160 8 (by decide)) (by omega) fits).read_store _ _)
  refine ⟨?_, ?_, ?_, ?_, state.items.keep slots keep, keep⟩
  · simp (disch := decide) only [SavedCalls, stack]
    exact state.calls
  · simp (disch := decide) only [Plain, req.engine regions clear, DisjointRead.read_field]
    exact state.plain
  · simp (disch := decide) only [req.engine regions clear, DisjointRead.read_field]
    exact state.clean
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, req.engine regions clear,
    DisjointRead.read_field]
  simpa only [SliceAt, BitVec.add_assoc] using state.header

/-- The Step counter resets and script index update leave the
pushed stack, caller slots and control flags intact. -/
theorem PushData.finished
    (state : PushData p live m old vm main ra data 1 n tokens heap)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (apart : DisjointRead vm 440 main (24 * 1003)) (bound : tokens.length ≤ 1000) :
    PushData p live m old vm main ra data 2 n tokens (completedStep heap vm) := by
  have stores := completedStep_framed heap vm
  have kept := engine.preserved state.kept stores
  have slots : PriorSlots main tokens.length heap (completedStep heap vm) :=
    fun _ _ _ fits => stores _ _ (slotApart apart (by omega) fits)
  have keep (off : Word) (fits : off.toNat + 8 ≤ 296) :
      readLE (completedStep heap vm) (base old + off) 8 = readLE heap (base old + off) 8 :=
    stores _ _ (by simpa using (separate clear).1.flip.field off.toNat 8 fits)
  refine ⟨?_, state.plain.finished, ?_, ?_, state.items.keep slots kept, kept⟩
  · simp (disch := decide) only [SavedCalls, keep]
    exact state.calls
  · simp (disch := decide) only [completedStep, finishedScript, resetCounters,
      DisjointRead.read_field]
    exact state.clean
  simp (disch := decide) only [SliceAt, completedStep, finishedScript, resetCounters,
    BitVec.add_assoc, DisjointRead.read_field]
  simpa only [SliceAt, BitVec.add_assoc] using state.header

end BtcLean.Impl.ISA.RV64.Execute
