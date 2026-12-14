import BtcLean.Impl.ISA.RV64.ExecutePushStep

/-!
  # The RV64 Step cursor and counters after a data push

  The token read advances the byte cursor and tokenizer ordinal.
  The two methods that push the payload do not advance the engine
  opcode index or charge the operation counter. The link to the
  loop and both pointers saved by Step remain available.

  Checked claims:
  * The original script still represents the independent next
    cursor and payload header after the push.
  * The three Step slots, tokenizer ordinal, engine opcode index
    and charged count agree with the original read.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp bp vm g data : Word} {r : Nat → Word} {m heap : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)

variable {main : Word} {d slots : Nat}

/-- Before Step checks the stack bound it still sees Next's cursor
and ordinal, the original counts and the actual Step spills. -/
def PushPost (m : Memory) (step vm data : Word) (bytes : List UInt8)
    (pos cap ordinal count : Nat) (token : Script.Token) : Prop :=
  ScriptView m (vm + 176) data bytes (pos + token.byteSize) ∧
  SliceHeader m (vm + 176) data pos cap token ∧
  (readLE m (vm + 208) 4).truncate 32 = BitVec.ofNat 32 ordinal ∧
  readLE m (vm + 160) 8 = word ordinal ∧ readLE m (vm + 376) 8 = word count ∧
  readLE m (step + 0) 8 = btcdRV64ExecuteLoopBase + 40 ∧
  readLE m (step + 264) 8 = vm ∧ readLE m (step + 248) 8 = vm + 176

/-- The combined spills do not overwrite Step's saved link or pointers. -/
private theorem spillSlot (m : Memory) (sp vm ptr off : Word)
    (used : off = 0 ∨ off = 264 ∨ off = 248) :
    readLE (pushSpills m sp vm ptr) (sp + 176 + off) 8 = readLE m (sp + 176 + off) 8 := by
  rcases used with rfl | rfl | rfl <;>
    simp (disch := decide) only [pushSpills, zeroFrame, dispatchStores, opcodeStores,
      BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field]

/-- The returned slice preserves the current script view, tokenizer
position, opcode and count fields and Step's three saved slots. -/
theorem AfterPush.post
    (done : AfterPush heap sp vm main g data d slots pos cap token t)
    (post : ReadPost m heap (sp + 176) vm data bytes pos cap ordinal count token rest)
    (h : PushStack p sp vm main d slots)
    (frame : DisjointRead sp 208 data bytes.length)
    (engine : DisjointRead vm 440 data bytes.length)
    (array : DisjointRead main (24 * slots) data bytes.length)
    (clear : DisjointRead (sp + 176) 296 vm 440)
    (items : DisjointRead (sp + 176) 296 main (24 * slots)) :
    PushPost t.mem (sp + 176) vm data bytes pos cap ordinal count token := by
  obtain ⟨_, _, _, _, _, mem, _⟩ := done
  obtain ⟨size, published, header, ord, idx, charged, _, link, recv, tok, _⟩ := post
  have view := published.2.2.1.view
  rw [size] at view
  let ptr := sliceBase data pos cap token.opcode
  let len := word token.data.length
  let cap' := sliceCapacity pos cap token.opcode
  have keep (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (sep : DisjointRead (vm + 296) 8 (vm + off) n) :
      readLE t.mem (vm + off) n = readLE heap (vm + off) n := by
    rw [mem]
    exact afterPayload_read (by simpa using h.clear.field off.toNat n fits) sep
      (by simpa using h.slot.2.2.2.1.field off.toNat n fits) heap ptr len cap'
  have free : 24 * d + 24 ≤ 24 * slots := by have := h.space; omega
  have saved (off : Word) (used : off = 0 ∨ off = 264 ∨ off = 248) :
      readLE t.mem (sp + 176 + off) 8 = readLE heap (sp + 176 + off) 8 := by
    have fits : off.toNat + 8 ≤ 296 := by rcases used with rfl | rfl | rfl <;> decide
    rw [mem]
    have depth := (clear.flip.storeField 296 8 (by decide)).field off.toNat 8 fits
    exact (StackPush.read (by simpa using depth)
      (by simpa [StackPush.slot, word] using (items.field _ _ free).flip.field off.toNat 8 fits)
      (pushSpills heap sp vm ptr) ptr len cap').trans (spillSlot heap sp vm ptr off used)
  have contents (i : Nat) (hi : i < bytes.length) :
      t.mem (data + word i) = bytes[i].toBitVec := by
    rw [mem, afterPayload_byte frame (engine.storeField 296 8 (by decide))
      (array.storeField _ _ free) heap ptr len cap' i hi]
    exact view.contents i hi
  refine ⟨⟨?_, ?_, ?_, contents⟩, ?_, ?_, ?_, ?_, (saved _ (by decide)).trans link,
    (saved _ (by decide)).trans recv, (saved _ (by decide)).trans tok⟩
  · exact (keep 176 8 (by decide) (DisjointRead.atOffsets _ (by decide))).trans view.basePtr
  · rw [BitVec.add_assoc, keep _ _ (by decide) (DisjointRead.atOffsets _ (by decide))]
    simpa only [BitVec.add_assoc] using view.size
  · rw [BitVec.add_assoc, keep _ _ (by decide) (DisjointRead.atOffsets _ (by decide))]
    simpa only [BitVec.add_assoc] using view.cursor
  · unfold SliceHeader
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    iterate 3 rw [keep _ _ (by decide) (DisjointRead.atOffsets _ (by decide))]
    simpa only [SliceHeader, BitVec.add_assoc] using header
  all_goals rw [keep _ _ (by decide) (DisjointRead.atOffsets _ (by decide))]
  exacts [ord, idx, charged]

end BtcLean.Impl.ISA.RV64.Execute
