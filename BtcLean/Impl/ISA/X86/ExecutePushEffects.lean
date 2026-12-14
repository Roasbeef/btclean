import BtcLean.Impl.ISA.X86.ExecutePushReturn

/-!
  # The x86-64 engine and payload after a data push

  The prologues, depth store and slot stores all miss the tokenizer
  and its input. The tokenizer has already advanced to the next byte.
  The engine's opcode position and operation count have not changed.

  Checked claims:
  * The new item exposes the token's exact pointer, capacity and bytes.
  * The tokenizer, independent counters and prior items survive the
    dispatch and both returns.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

variable {main ptr len capacity : Word} {d slots : Nat}

private theorem inputAfter {tok a : Word} {n : Nat}
    (input : Input m tok data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap)
    (frame : Framed m out a n) (away : DisjointRead a n tok 88)
    (safe : OutsideTables a n data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (flag : DisjointRead a n btcdAMD64Barrier 4) :
    Input out tok data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap := by
  have base : DisjointRead a n tok 8 := fun i hi => away i (by omega)
  refine ⟨⟨(frame _ _ base).trans input.view.basePtr,
    (frame _ _ (away.field 8 8 (by decide))).trans input.view.size,
    ?_, fun i hi => (frame.byte safe.1 hi).trans (input.view.contents i hi)⟩,
    frame.tables safe input.live, (frame _ _ (away.field 16 8 (by decide))).trans input.capacity,
    (frame _ _ (away.field 72 8 (by decide))).trans input.clear,
    (frame _ _ flag).trans input.disabled⟩
  erw [frame _ _ (away.field 28 4 (by decide))]
  exact input.view.cursor

private theorem framed (m : Memory) (sp vm ptr len capacity : Word) :
    Framed m (pushSpills m sp vm ptr len capacity) sp 440 := fun a n gap =>
  pushSpills_framed _ _ _ _ _ _ _ _ (fun i hi => le_trans (by decide) (gap i hi))

/-- The stack item retains the original script bytes. The engine and
tokenizer are ready for the next steps of the caller, and all reads
of prior stack items see the same data as on entry to Step. -/
structure PushedSlice (p : Permissions) (start : State) (sp vm main data : Word)
    (bytes : List UInt8) (pos cap d slots : Nat) (token : Script.Token) (ordinal count : Word)
    (u t : State) : Prop where
  /-- The handler and opcode method returned nil to Step. -/
  back : SliceBack u.mem sp start.fsBase vm (start.regs 14) main d slots
    (sliceBase data pos cap token.opcode) (word token.data.length)
    (sliceCapacity pos cap token.opcode) t
  /-- The tokenizer still represents the remaining script at the new cursor. -/
  next : Input t.mem (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
    btcdAMD64Barrier bytes (pos + token.byteSize) cap
  /-- The tokenizer ordinal is the current opcode index. -/
  index : (readLE t.mem (vm + 208) 4).truncate 32 = ordinal.truncate 32
  /-- Step has not yet advanced its opcode index. -/
  position : readLE t.mem (vm + 160) 8 = ordinal
  /-- The push did not charge the non-push operation count. -/
  charged : readLE t.mem (vm + 376) 8 = count
  /-- Every byte of a nonempty payload is accessible. -/
  readable : 0 < token.data.length →
    UserSpan p.readable (sliceBase data pos cap token.opcode) token.data.length
  /-- Each byte of the pushed payload is the corresponding token byte. -/
  contents : ∀ i (hi : i < token.data.length),
    t.mem (sliceBase data pos cap token.opcode + word i) = token.data[i].toBitVec
  /-- Earlier stack headers survive from Step entry. -/
  previous : ∀ off n : Nat, off + n ≤ 24 * d →
    readLE t.mem (main + word off) n = readLE start.mem (main + word off) n

/-- The exact append memory retains the tokenizer input, counters,
payload and the full prefix of stack items present before the push. -/
theorem ReadOpcode.pushed
    (h : ReadOpcode p s sp vm data bytes pos cap token rest ordinal count u)
    (access : StepAccess p sp vm (s.regs 14) data bytes)
    (space : PushSpace p sp vm main data bytes.length d slots)
    (fits : bytes.length ≤ cap)
    (back : SliceBack u.mem sp s.fsBase vm (s.regs 14) main d slots
      (sliceBase data pos cap token.opcode) (word token.data.length)
      (sliceCapacity pos cap token.opcode) t) :
    PushedSlice p s sp vm main data bytes pos cap d slots token ordinal count u t := by
  have path := h
  have result := back
  obtain ⟨_, _, _, _, _, _, _, _, tokenAt, _, call, body, input, ord, idx, cnt⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, arg, len, _, _⟩ := call
  obtain ⟨_, _, _, _, _, _, _, _, _, same, _⟩ := back
  let raw := sliceBase data pos cap token.opcode
  let count' := word token.data.length
  let size := sliceCapacity pos cap token.opcode
  let heap := pushSpills u.mem sp vm raw count' size
  have before := framed u.mem sp vm raw count' size
  have depth : Framed heap (storeLE 8 heap (vm + 296) (word (d + 1))) (vm + 296) 8 :=
    fun _ _ gap => gap.read_store _ _
  have slot := StackPush.framed heap vm main d raw count' size
  have away := space.away.storeField (24 * d) 24 space.fits
  have first := inputAfter input before (access.apart.field 176 88 (by decide))
    access.tables access.stackFlag
  have second := inputAfter first depth (DisjointRead.atOffsets _ (by decide))
    (space.engine.field 296 8 (by decide)) (space.flag.storeField 296 8 (by decide))
  refine ⟨result, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [same]
    exact inputAfter second slot (away.field 176 88 (by decide))
      (space.array.field (24 * d) 24 space.fits) (space.slotFlag.storeField (24 * d) 24 space.fits)
  · erw [same, slot _ _ (away.field 208 4 (by decide)),
      depth _ _ (DisjointRead.atOffsets _ (by decide)), before _ _ (access.apart.field 208 4
        (by decide))]
    exact ord
  · erw [same, slot _ _ (away.field 160 8 (by decide)),
      depth _ _ (DisjointRead.atOffsets _ (by decide)), before _ _ (access.apart.field 160 8
        (by decide))]
    exact idx
  · erw [same, slot _ _ (away.field 376 8 (by decide)),
      depth _ _ (DisjointRead.atOffsets _ (by decide)), before _ _ (access.apart.field 376 8
        (by decide))]
    exact cnt
  · rw [← arg]
    exact body.2.1
  · intro i hi
    obtain ⟨address, full⟩ := tokenAt.bounds fits (Nat.zero_lt_of_lt hi)
    have original := body.2.2 i hi
    rw [arg, address] at original
    rw [address, same]
    exact (slot.byte ((space.array.field (24 * d) 24 space.fits).1.field _ _ full) hi).trans
      ((depth.byte ((space.engine.field 296 8 (by decide)).1.field _ _ full) hi).trans
        ((before.byte (access.tables.1.field _ _ full) hi).trans original))
  intro off n inside
  have room := space.room
  have stack := space.frame.flip.field off n (by omega)
  have engine := space.away.flip.field off n (by omega)
  have gap := (StackPush.previous main space.room space.bound.1).field off n inside
  erw [same, slot _ _ gap, depth _ _ (engine.storeField 296 8 (by decide)), before _ _ stack]
  exact path.kept stack (engine.storeField 176 88 (by decide))

end BtcLean.Impl.ISA.X86.Execute
