import BtcLean.Impl.ISA.X86.ExecuteRepeat
import BtcLean.Impl.ISA.X86.ExecutePostDrop

/-!
  # Preserved state at the second x86-64 tokenizer entry

  The nil push updates the main stack depth and writes the first
  element. The loop then updates the opcode index and reuses the
  Step frame. No write changes the script bytes.

  Checked claims:
  * Repeating Step preserves the caller slots, the script selection
    and the first stack item.
  * After an initial OP_0 the tokenizer represents the original script
    at position one and retains its length and nil error.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32 publishOne advanceCursor)
open BtcLean.Impl.ISA.Tokenizer (word oneMemory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.Execute (Plain)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old fs vm pair script cap main alt bp ra buf len capacity index : Word}
  {s t : State} {pk : List UInt8}

/-- Repeating Step preserves the main stack and its first element
as well as the script selection and protected reads. -/
theorem StepData.repeated (h : StepData live m old vm main bp ra buf len capacity index heap)
    (free : StackClear live old) (clear : Clear old vm 440)
    (item : DisjointRead main 24 (child old) 440) (obj : DisjointRead main 24 vm 440)
    (engine : ∀ a k, RV64.Span live a k → DisjointRead vm 440 a k)
    (ordinal : Word) :
    StepData live m old vm main bp ra buf len capacity index
      (stepStores (repeatCall heap (child old) vm ordinal) (child old) vm) := by
  obtain ⟨saved, plain, header, elem, kept⟩ := h
  have apart := separate clear
  refine ⟨(repeatSlots apart saved ordinal).2.1, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [Plain, repeatField apart]
    exact plain
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, repeatField apart]
    simpa only [SliceAt, BitVec.add_assoc] using header
  · have keep (off : Word) (fits : off.toNat + 8 ≤ 24) :
        readLE (stepStores (repeatCall heap (child old) vm ordinal) (child old) vm)
          (main + off) 8 = readLE heap (main + off) 8 :=
      repeatRead (by simpa using item.flip.field off.toNat 8 fits)
        (by simpa using obj.flip.field off.toNat 8 fits) _ _
    simp (disch := decide) only [SliceAt, keep]
    exact elem
  intro a k span gap
  exact (repeatRead (separate (free _ _ span gap)) (engine a k span) _ _).trans
    (kept a k span gap)

/-- The initial OP_0 preserves the plain locking-script fields
of the constructed engine. -/
theorem afterZero_plain (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (ra : Word) :
    Plain (afterZero s.mem (child old) vm main (r 5) ra) vm 1 := by
  have original (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (depth : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat)
      (token : ∀ i : Fin n, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :
      readLE (afterZero s.mem (child old) vm main (r 5) ra) (vm + off) n =
        readLE s.mem (vm + off) n := by
    have frame : DisjointRead (child old) 440 (vm + off) n := by
      simpa using (separate clear).field off.toNat n fits
    exact (afterZero_engine h clear fits depth ra).trans
      ((afterNext_read (frame.storeField 112 8 (by decide)) (DisjointRead.atOffsets vm token)
        _ _).trans (prefix_framed _ _ _ _ _ _ _ frame))
  simp (disch := decide) only [Plain, original]
  exact initialPlain h

/-- The first token leaves the script pointer and capacity intact.
Its tokenizer ordinal is zero, independently of the engine index. -/
theorem tokenMemory_first (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (ra : Word) (op : UInt8) :
    let out := tokenMemory s.mem (child old) vm (r 5) ra op
    readLE out (vm + 176) 8 = r 0 ∧ readLE out (vm + 192) 8 = r 1 ∧
      (readLE out (vm + 208) 4).truncate 32 = 0 := by
  have fresh := freshAtNext h clear ra
  have slot := (separate clear).storeField 112 8 (by decide)
  have ord := fresh.2.2.2.2.1
  simp (disch := decide) only [tokenMemory, afterNext, oneMemory, publishOne, advanceCursor,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field]
  refine ⟨((slot.field 176 8 (by decide)).read_store _ _).trans fresh.1,
    ((slot.field 192 8 (by decide)).read_store _ _).trans ?_, ?_⟩
  · simpa [BitVec.add_assoc] using fresh.2.2.1
  rw [BtcLean.Impl.Btcd.RiscV.readLE_store32, BitVec.truncate, BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.truncate, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] at ord
  rw [ord]
  decide

/-- The next Step observes the original locking bytes at cursor one.
The engine index has advanced to one and the tokenizer ordinal is
still zero. The first item remains the nil slice pushed by OP_0. -/
theorem repeatZero_data (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (clear : Clear old vm 440) (free : StackClear live old)
    (item : DisjointRead main 24 (child old) 440) (size : r 3 = word pk.length)
    (ra : Word) :
    let heap := afterZero s.mem (child old) vm main (r 5) ra
    let out := stepStores (repeatCall heap (child old) vm 0) (child old) vm
    StepData live m old vm main (r 5) ra 0 0 0 1 out ∧
      ScriptView out (vm + 176) (r 0) pk 1 ∧
      readLE out (vm + 192) 8 = r 1 ∧ (readLE out (vm + 208) 4).truncate 32 = 0 ∧
      readLE out (vm + 248) 8 = 0 ∧ readLE out (vm + 160) 8 = 1 ∧
      readLE out (child old + 360) 8 = vm + 176 ∧
      readLE out (child old + 120) 8 = SpendImages.btcdAMD64EngineStepBase + 165 := by
  let heap := afterZero s.mem (child old) vm main (r 5) ra
  have apart := separate clear
  have saved := afterZero_saved apart item s.mem (r 5) ra
  have fields := afterZero_fields h clear ra
  have data : StepData live m old vm main (r 5) ra 0 0 0 1 heap :=
    ⟨saved, afterZero_plain h clear ra, fields.1, fields.2, afterZero_kept h free ra⟩
  have result := data.repeated free clear item (itemEngine h)
    (fun _ _ alive => (returnedFrame h).engine.apart alive) 0
  obtain ⟨idx, _, ptr, link⟩ := repeatSlots apart saved 0
  have original (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (depth : ∀ j : Fin n, 8 ≤ (off + BitVec.ofNat 64 j.val - 296).toNat)
      (index : ∀ j : Fin n, 8 ≤ (off + BitVec.ofNat 64 j.val - 160).toNat) :
      readLE (stepStores (repeatCall heap (child old) vm 0) (child old) vm) (vm + off) n =
        readLE (tokenMemory s.mem (child old) vm (r 5) ra 0) (vm + off) n :=
    (repeatField apart fits index heap 0).trans (afterZero_engine h clear fits depth ra)
  obtain ⟨cursor, len, nil⟩ := tokenMemory_token h clear ra 0
  obtain ⟨base, capacity, ord⟩ := tokenMemory_first h clear ra 0
  refine ⟨result, ⟨?_, ?_, ?_, ctx.afterBytes result.2.2.2.2⟩, ?_, ?_, ?_, idx, ptr, link⟩
  · exact (original 176 8 (by decide) (by decide) (by decide)).trans base
  · rw [BitVec.add_assoc]
    exact (original 184 8 (by decide) (by decide) (by decide)).trans (len.trans size)
  · have pos := (original 204 4 (by decide) (by decide) (by decide)).trans cursor
    rw [BitVec.add_assoc]
    exact (congrArg signed32 pos).trans (by decide)
  · exact (original 192 8 (by decide) (by decide) (by decide)).trans capacity
  · exact (congrArg (BitVec.truncate 32) (original 208 4 (by decide) (by decide)
      (by decide))).trans ord
  exact (original 248 8 (by decide) (by decide) (by decide)).trans nil

end BtcLean.Impl.ISA.X86.Execute
