import BtcLean.Impl.ISA.RV64.ExecuteEngineFields

/-!
  # The live RV64 handler frame for a counted width-one opcode

  Checked claims:
  * The dispatch stores preserve the next-byte cursor, active
    stack, saved links, control and caller data. The engine's
    operation count has advanced by one.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}


open BtcLean.Impl.ISA.Core.Heap (Preserved)

/-- The handler receives a charged opcode, the next cursor and
the same live stack as at Step entry. -/
structure HandlerFrame (p : Permissions) (live : Word → Prop) (m : Memory)
    (old vm main ra g data index : Word) (bytes : List UInt8)
    (pos cap d ordinal count : Nat) (step w : State) : Prop where
  /-- The saved links point back to executeOpcode and Step. -/
  links : readLE w.mem (dispatchBase old) 8 = btcdRV64ExecuteOpcodeBase + 690 ∧
    readLE w.mem (dispatchBase old + 104) 8 = btcdRV64EngineStepBase + 214
  /-- The enclosing callers retain their receivers and links. -/
  calls : SavedCalls w.mem (base old) vm ra
  /-- The active script and plain execution context are unchanged. -/
  fields : PushFields w.mem vm index
  /-- The engine's flags and witness information survive this step. -/
  control : PushControl vm step.mem w.mem
  /-- The tokenizer cursor advances by one. -/
  input : Input w.mem (vm + 176) data btcdRV64Slot btcdRV64OpcodesBase
    btcdRV64SuccessBase btcdRV64Barrier bytes (pos + 1) cap
  /-- The tokenizer identifies the current opcode. -/
  current : (readLE w.mem (vm + 208) 4).truncate 32 = BitVec.ofNat 32 ordinal
  /-- The engine index has yet to advance. -/
  opcode : readLE w.mem (vm + 160) 8 = word ordinal
  /-- Execute has charged this operation. -/
  charged : readLE w.mem (vm + 376) 8 = word (count + 1)
  /-- The main stack still has its original depth. -/
  header : SliceAt w.mem (vm + 288) main (word d) 1003
  /-- All slots retain their pointer, size and capacity. -/
  previous : PriorSlots main 1003 step.mem w.mem
  /-- The other fields of the engine are unchanged. -/
  engine : EngineKept vm step.mem w.mem
  /-- Step has saved its pointer to the tokenizer. -/
  saved : readLE w.mem (base old + 248) 8 = vm + 176
  /-- Protected memory agrees with the constructor input. -/
  kept : Preserved live old 296 m w.mem

/-- The token read, opcode charge and dispatch stores establish
the handler's live input on the original checked trace. An opcode that
is not charged stores the old count, so `paid` need not be `count`. -/
theorem ReadPath.handlerFrame {paid : Nat}
    (path : ReadPath p (base old) vm g data bytes pos capacity.toNat ordinal count token
      (bytes.drop (pos + 1)) step t)
    (ready : PushReady live m old vm main ra g data index bytes pos capacity.toNat d
      ordinal count step)
    (one : token.byteSize = 1)
    (mem : w.mem = hashMemory t.mem (dispatchBase old) vm paid)
    (env : Setup p live old m) (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes)
    (layout : ReadLayout p (base old) vm g data bytes)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (free : StackClear live old) (frame : DispatchStack p live old vm main)
    (h : PushStack p (dispatchBase old) vm main d 1003)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003)) :
    HandlerFrame p live m old vm main ra g data index bytes pos capacity.toNat d
      ordinal paid step w := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, post⟩ := id path
  obtain ⟨size, published, _, current, opcode, _, _, _, _, _, effects⟩ := post
  have previous := published.2.2.1
  have view := previous.view
  rw [size] at view
  have field (off : Word) (k : Nat) (fits : off.toNat + k ≤ 440)
      (miss : ∀ j : Fin k, 8 ≤ (off + word j.val - 376).toNat) :
      readLE w.mem (vm + off) k = readLE t.mem (vm + off) k := by
    rw [mem]
    exact hashMemory_read (by simpa using h.clear.field off.toNat k fits)
      (DisjointRead.atOffsets vm miss) _ _
  have kept : Preserved live old 296 m w.mem := by
    rw [mem]
    exact hashMemory_live (effects.refreshLive ready.kept free engine) engine free frame _
  refine ⟨?_, ?_, ?_, (effects.keepControl clear).trans ?_,
    ⟨⟨?_, ?_, ?_, ?_⟩, image.afterTables ctx.outside kept, ?_, ?_, (env.after kept).disabled⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, kept⟩
  · rw [mem]
    exact hashMemory_links h _ _
  · have saved := (separate clear).1
    have calls := effects.refreshCalls ready.calls saved
    rw [← pushTop] at saved calls
    rw [mem, ← pushTop]
    exact hashMemory_saved saved calls _
  · simp (disch := decide) only [PushFields, field]
    exact effects.pushFields ready.fields clear
  · simp (disch := decide) only [PushControl, field, and_self]
  · exact (field 176 8 (by decide) (by decide)).trans view.basePtr
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using view.size
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc, one] using view.cursor
  · exact fun j hj => (kept.byte ctx.backing ctx.outside.1 hj).trans (ctx.contents j hj)
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using previous.capacity
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using previous.clear
  · rw [field _ _ (by decide) (by decide), current]
  · rw [field _ _ (by decide) (by decide), opcode]
  · rw [mem]
    exact hashMemory_count h _ _
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, field]
    simpa [SliceAt, BitVec.add_assoc] using effects.header layout (slots := 1003) ready.header
  · rw [mem]
    intro i hi off fits
    exact (hashMemory_slots h _ paid i hi off fits).trans (effects.keepSlots h array i hi off fits)
  · intro off k fits scan _ count
    obtain ⟨stack, link⟩ := separate (clear.field (off := word off) (j := k) (by
      rw [word, BitVec.toNat_ofNat]
      omega))
    rw [mem]
    exact (hashMemory_read (h.clear.field off k fits)
      (field_apart (at_ := 376) (size := 8) fits (by omega) (by decide)) _ _).trans
        (effects.keep stack link (field_apart (at_ := 176) (size := 88) fits (by omega)
          (by decide)))
  rw [mem]
  refine (hashMemory_read ?_ (((separate clear).1.flip.storeField 376 8 (by decide)).field 248 8
    (by decide)) _ _).trans (effects.slots (separate clear).1).2.2
  rw [← pushTop, BitVec.add_assoc]
  simpa using DisjointRead.atOffsets (dispatchBase old) (dst := 0) (src := 424) (count := 8)
    (by decide)

end BtcLean.Impl.ISA.RV64.Execute
