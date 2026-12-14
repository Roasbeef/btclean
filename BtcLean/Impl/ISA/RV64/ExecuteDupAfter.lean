import BtcLean.Impl.ISA.RV64.ExecuteDupBefore

/-!
  # The RV64 Step state after OP_DUP

  The cursor follows the current script. The original item can point
  into a different script. Its copy has the same backing and capacity.

  Checked claims:
  * OP_DUP retains Step's ordinary caller and tokenizer state,
    advances the charge and leaves two identical slices.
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
variable {raw source : Word} {start room : Nat}

/-- The checked duplicate leaves the tokenizer after the current
token. The old and new tops share the original data and capacity. -/
theorem DupReturned.after
    (done : DupReturned heap (dispatchBase old) vm main g raw count (d + 1)
      (sliceBase source start room next.opcode) (word next.data.length)
      (sliceCapacity start room next.opcode) t)
    (read : ReadPost step.mem heap (base old) vm data bytes pos capacity.toNat ordinal count
      token rest)
    (calls : SavedCalls heap (base old) vm ra) (fields : PushFields heap vm index)
    (head : SliceAt heap (vm + 288) main (word (d + 1)) 1003)
    (item : PushItem p live m old main source d start room next heap)
    (kept : Preserved live old 296 m heap) (free : StackClear live old)
    (env : Setup p live old m) (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (items : Allocated p (roots live vm pair) old main (24 * 1003))
    (frame : DispatchStack p live old vm main)
    (h : PushStack p (dispatchBase old) vm main (d + 1) 1003)
    (deep : DupFrame p (dispatchBase old) vm main 1003)
    (extra : ∀ a k, Span live a k → DisjointRead old 296 a k →
      DisjointRead (dupBase (dispatchBase old)) 156 a k)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003)) :
    PushAfter live m old vm main ra g data index bytes (pos + token.byteSize)
      capacity.toNat (d + 2) ordinal (count + 1) t ∧
    PushItem p live m old main source d start room next t.mem ∧
    PushItem p live m old main source (d + 1) start room next t.mem ∧
    PriorSlots main (d + 1) heap t.mem ∧ PushControl vm heap t.mem := by
  obtain ⟨pc, top, thread, nil, val, mem⟩ := done
  obtain ⟨size, published, _, current, opcode, _⟩ := read
  have previous := published.2.2.1
  have view := previous.view
  rw [size] at view
  have upper : DisjointRead (base old) 296 main (24 * 1003) := by
    rw [← pushTop]
    exact array.storeField 176 296 (by decide)
  have field (off : Word) (k : Nat) (fits : off.toNat + k ≤ 440)
      (safe : ∀ j : Fin k, 8 ≤ (off + word j.val - 296).toNat)
      (miss : ∀ j : Fin k, 8 ≤ (off + word j.val - 376).toNat) :
      readLE t.mem (vm + off) k = readLE heap (vm + off) k := by
    rw [mem]
    exact dupMemory_read (by simpa using h.clear.field off.toNat k fits)
      (by simpa using deep.clear.field off.toNat k fits)
      (DisjointRead.atOffsets vm miss) (DisjointRead.atOffsets vm safe)
      (by simpa using h.slot.2.2.2.1.field off.toNat k fits) _ _ _ _ _ _
  have liveData : Preserved live old 296 m t.mem := by
    rw [mem]
    exact dupKept h kept engine items free frame extra _ _ _ _ _
  have saved := (separate clear).1
  rw [← pushTop] at saved upper calls
  have stored := dupFields h deep (n := 1003) head raw count
    (sliceBase source start room next.opcode) (word next.data.length)
    (sliceCapacity start room next.opcode)
  have prior : PriorSlots main (d + 1) heap t.mem := by
    rw [mem]
    exact dupPrior h deep _ _ _ _ _ _
  have oldTop := item.keep prior (by omega) liveData
  refine ⟨⟨pc, top.trans (pushTop old), thread, nil, val, ?_, ?_, ?_,
    ⟨⟨?_, ?_, ?_, ?_⟩, image.afterTables ctx.outside liveData, ?_, ?_,
      (env.after liveData).disabled⟩,
    ?_, ?_, ?_, liveData⟩, oldTop, ⟨?_, oldTop.2⟩, prior, ?_⟩
  · simp (disch := decide) only [PushFields, field]
    exact fields
  · rw [mem, ← pushTop]
    exact dupSaved h saved upper calls _ _ _ _ _
  · rw [mem]
    exact stored.1
  · exact (field 176 8 (by decide) (by decide) (by decide)).trans view.basePtr
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide) (by decide)]
    simpa [BitVec.add_assoc] using view.size
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide) (by decide)]
    simpa [BitVec.add_assoc] using view.cursor
  · exact fun j hj => (liveData.byte ctx.backing ctx.outside.1 hj).trans (ctx.contents j hj)
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide) (by decide)]
    simpa [BitVec.add_assoc] using previous.capacity
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide) (by decide)]
    simpa [BitVec.add_assoc] using previous.clear
  · rw [field _ _ (by decide) (by decide) (by decide), current]
  · rw [field _ _ (by decide) (by decide) (by decide), opcode]
  · rw [mem]
    exact dupMemory_count h deep _ _ _ _ _ _
  · rw [mem]
    exact stored.2
  simp (disch := decide) only [PushControl, field, and_self]

end BtcLean.Impl.ISA.RV64.Execute
