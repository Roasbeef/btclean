import BtcLean.Impl.ISA.RV64.ExecuteNopLoop
import BtcLean.Impl.ISA.RV64.ExecuteOverCount

/-!
  # RV64 btcd caller state on the operation count error

  The failing NOP increments the operation count before the
  dispatcher. Step never updates its opcode index on this path.

  Checked claims:
  * The error stores keep the opcode, Step, loop and wrapper links.
  * The engine has counted 202 operations and parsed 203 bytes.
    Its current index and ordinal are 202 and its depth is one.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra g : Word} {s t start : State} {pk : List UInt8}
  {respond : State → Option State} {k n : Nat}

/-- The conversion protects the original caller inputs, four saved
links and the engine. The local error need only be copied. -/
structure OverLive (live protect : Word → Prop) (old vm : Word) : Prop where
  /-- Live inputs outside the original constructor frame survive. -/
  outside : ∀ a n, Span live a n → DisjointRead old 296 a n → Span protect a n
  /-- The opcode method restores its link to Step. -/
  opcode : Span protect (opcodeBase old) 8
  /-- Step restores its link to the execution loop. -/
  step : Span protect (base old + 0) 8
  /-- The execution loop restores its link to the wrapper. -/
  loop : Span protect (base old + 256) 8
  /-- The wrapper restores its caller's link. -/
  wrapper : Span protect (base old + 280) 8
  /-- The final engine fields survive the external call. -/
  engine : Span protect vm 440

/-- The four links used on the nonnil error path. -/
def OverLinks (m : Memory) (old ra : Word) : Prop :=
  readLE m (opcodeBase old) 8 = btcdRV64EngineStepBase + 214 ∧
  readLE m (base old + 0) 8 = btcdRV64ExecuteLoopBase + 40 ∧
  readLE m (base old + 256) 8 = btcdRV64ExecuteBase + 60 ∧
  readLE m (base old + 280) 8 = ra

/-- The final NOP has been read and counted. The depth remains
one and Step has not advanced past the failing index. -/
def OverFields (m : Memory) (vm : Word) : Prop :=
  readLE m (vm + 376) 8 = 202 ∧ readLE m (vm + 160) 8 = 202 ∧
  signed32 (readLE m (vm + 204) 4) = 203 ∧ (readLE m (vm + 208) 4).truncate 32 = 202 ∧
  readLE m (vm + 296) 8 = 1

/-- The three error stores leave every earlier saved PC intact. -/
theorem overLinks (calls : SavedCalls heap (base old) vm ra) (clear : Clear old vm 440) :
    OverLinks (overStores (nopCountedAt 201 heap old vm) (opcodeBase old)) old ra := by
  have same {off : Word} (used : off = 0 ∨ off = 256 ∨ off = 264 ∨ off = 280 ∨ off = 288) :
      readLE (overStores (nopCountedAt 201 heap old vm) (opcodeBase old)) (base old + off) 8 =
        readLE (stepStores heap (base old) vm) (base old + off) 8 := by
    have away : DisjointRead (opcodeBase old) 72 (base old + off) 8 := by
      unfold opcodeBase base
      rw [BitVec.add_assoc]
      apply DisjointRead.atOffsets
      rcases used with rfl | rfl | rfl | rfl | rfl <;> decide
    exact (overStores_framed _ _ _ _ away).trans (nopCountedAt_slot 201 clear used heap)
  have saved := calls.refreshed
  refine ⟨?_, (same (by decide)).trans saved.1, (same (by decide)).trans saved.2.1,
    (same (by decide)).trans saved.2.2.2.1⟩
  rw [(overStores_fields _ _).1]
  have gap := (clear.2.1.flip.storeField 376 8 (by decide)).field 56 8 (by decide)
  unfold nopCountedAt
  erw [gap.read_store]
  suffices readLE (nopInspectAt 201 heap old vm) (opcodeBase old + 0) 8 =
      btcdRV64EngineStepBase + 214 by simpa [opcodeBase] using this
  simp (disch := decide) only [nopInspectAt, opcodeStores, DisjointRead.read_field, Scan.read_eight]

/-- The final NOP leaves the operand count intact. The tokenizer
publishes the next cursor and ordinal, and the operation count
increases before Step can change its own index. -/
theorem SingletonReady.overFields {buf len capacity : Word}
    (req : SingletonReady live m old vm main ra buf len capacity (r 27) (r 10) pk 201 t)
    (clear : Clear old vm 440)
    (published : OneResult (stepStores t.mem (base old) vm) (nopToken 201 t.mem old vm)
      (vm + 176) (r 10) btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase pk 202 97) :
    OverFields (overStores (nopCountedAt 201 t.mem old vm) (opcodeBase old)) vm := by
  obtain ⟨_, _, _, data, _, idx, _, ord, _⟩ := req
  obtain ⟨_, view, _, ordinal, _⟩ := published
  rw [ord, BitVec.add_assoc] at ordinal
  have same (off : Word) (j : Nat) (fits : off.toNat + j ≤ 440) :
      readLE (overStores (nopCountedAt 201 t.mem old vm) (opcodeBase old)) (vm + off) j =
        readLE (nopCountedAt 201 t.mem old vm) (vm + off) j :=
    overStores_framed _ _ _ _ ((clear.field fits).2.1.storeField 56 72 (by decide))
  have token (off : Word) (fits : off.toNat + 4 ≤ 440)
      (away : ∀ i : Fin 4, 8 ≤ (off + BitVec.ofNat 64 i.val - 376).toNat) :
      readLE (nopCountedAt 201 t.mem old vm) (vm + off) 4 =
        readLE (nopToken 201 t.mem old vm) (vm + off) 4 :=
    ((DisjointRead.atOffsets vm away).read_store _ _).trans
      (opcodeStores_framed _ _ _ _ _ _ ((clear.field fits).2.1.storeField 56 104 (by decide)))
  simp (disch := decide) only [OverFields, same]
  refine ⟨Scan.read_eight .., ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [nopCountedAt, DisjointRead.read_field, nopInspectAt_read 201 clear]
    exact idx
  · rw [token _ (by decide) (by decide)]
    have cursor := view.cursor
    rw [BitVec.add_assoc] at cursor
    exact cursor
  · rw [token _ (by decide) (by decide)]
    exact ordinal
  · simp (disch := decide) only [nopCountedAt, DisjointRead.read_field, nopInspectAt_read 201 clear]
    simpa [BitVec.add_assoc] using data.2.2.1.2.1

/-- A conversion preserving the four links and engine keeps every
read that the return path needs. -/
theorem OverLive.kept {out : Memory} (regions : OverLive live protect old vm)
    (keep : Keeps protect heap out) (links : OverLinks heap old ra) (fields : OverFields heap vm) :
    OverLinks out old ra ∧ OverFields out vm := by
  have read (off : Word) (j : Nat) (fits : off.toNat + j ≤ 440) :
      readLE out (vm + off) j = readLE heap (vm + off) j :=
    keep.read (by simpa using regions.engine.field off.toNat j fits)
  refine ⟨⟨(keep.read regions.opcode).trans links.1, (keep.read regions.step).trans links.2.1,
    (keep.read regions.loop).trans links.2.2.1,
    (keep.read regions.wrapper).trans links.2.2.2⟩, ?_⟩
  simp (disch := decide) only [OverFields, read]
  exact fields

end BtcLean.Impl.ISA.RV64.Execute
