import BtcLean.Impl.ISA.RV64.ExecutePushAfter

/-!
  # Updating the opcode index for the RV64 push loop

  The Step index changes once per token, even when the payload
  occupied many script bytes. The charge remains unchanged.

  Checked claims:
  * Writing the next opcode index preserves the entire tokenizer
    state, the saved caller links and protected inputs.
  * The updated engine satisfies the next Step entry conditions.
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

/-- The loop has called Step with the selected script, current
stack depth, byte cursor, next ordinal and charge tracked separately. -/
structure PushReady (live : Word → Prop) (m : Memory)
    (old vm main ra g data index : Word) (bytes : List UInt8)
    (pos cap d ordinal count : Nat) (t : State) : Prop where
  /-- The loop has just called Step. -/
  pc : t.pc = btcdRV64EngineStepBase
  /-- The loop expects Step's result at the ordinary call site. -/
  link : t.regs 1 = btcdRV64ExecuteLoopBase + 40
  /-- The loop stack pointer is restored. -/
  top : t.regs 2 = base old + 256
  /-- The engine pointer is passed in the receiver register. -/
  receiver : t.regs 10 = vm
  /-- The goroutine is preserved. -/
  thread : t.regs 27 = g
  /-- The selected script and push conditions are unchanged. -/
  fields : PushFields t.mem vm index
  /-- The saved caller links and receiver slots are intact. -/
  calls : LoopCalls t.mem (base old) vm ra
  /-- The main header records the new stack depth. -/
  header : SliceAt t.mem (vm + 288) main (word d) 1003
  /-- The tokenizer is ready at the cursor after the push. -/
  input : Input t.mem (vm + 176) data btcdRV64Slot btcdRV64OpcodesBase
    btcdRV64SuccessBase btcdRV64Barrier bytes pos cap
  /-- The tokenizer is one opcode behind the engine index. -/
  previous : (readLE t.mem (vm + 208) 4).truncate 32 = BitVec.ofNat 32 ordinal - 1
  /-- Step sees the index of the next opcode. -/
  opcode : readLE t.mem (vm + 160) 8 = word ordinal
  /-- No charge is due for a data push. -/
  charged : readLE t.mem (vm + 376) 8 = word count
  /-- All original protected reads outside the constructor are intact. -/
  kept : Preserved live old 296 m t.mem

/-- The sole index store between successful Step calls advances
the opcode index without changing the tokenizer cursor or charge. -/
theorem PushAfter.updated
    (h : PushAfter live m old vm main ra g data index bytes pos capacity.toNat d ordinal count t)
    (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes)
    (env : Setup p live old m) (engine : Allocated p live old vm 440)
    (clear : Clear old vm 440)
    (pc : u.pc = btcdRV64EngineStepBase) (link : u.regs 1 = btcdRV64ExecuteLoopBase + 40)
    (top : u.regs 2 = base old + 256) (ptr : u.regs 10 = vm) (tg : u.regs 27 = g)
    (same : u.mem = storeLE 8 t.mem (vm + 160) (word (ordinal + 1))) :
    PushReady live m old vm main ra g data index bytes pos capacity.toNat d
      (ordinal + 1) count u := by
  have saved (off : Word) (fits : off.toNat + 8 ≤ 296) :
      readLE u.mem (base old + off) 8 = readLE t.mem (base old + off) 8 := by
    have sep := (separate clear).1.flip.storeField 160 8 (by decide)
    rw [same]
    exact DisjointRead.read_store (by simpa using sep.field off.toNat 8 fits) _ _
  have slot : StackSlot (vm + 160) (vm + 176) data btcdRV64Slot
      btcdRV64OpcodesBase btcdRV64SuccessBase btcdRV64Barrier bytes.length := by
    refine ⟨DisjointRead.atOffsets _ (by decide), ?_,
      (engine.apart env.protectedFlag).storeField 160 8 (by decide)⟩
    exact ⟨(engine.apart ctx.backing).storeField 160 8 (by decide),
      (engine.apart image.pointer).storeField 160 8 (by decide),
      (engine.apart image.records).storeField 160 8 (by decide),
      (engine.apart image.hits).storeField 160 8 (by decide)⟩
  refine ⟨pc, link, top, ptr, tg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [PushFields, same, DisjointRead.read_field]
    exact h.fields
  · simp (disch := decide) only [LoopCalls, saved]
    exact ⟨h.calls.2.1, h.calls.2.2.2⟩
  · simp (disch := decide) only [same, SliceAt, BitVec.add_assoc, DisjointRead.read_field]
    simpa only [SliceAt, BitVec.add_assoc] using h.header
  · rw [same]
    exact h.input.spill slot _
  · rw [same, DisjointRead.read_field _ _ _ _ _ _ _ (by decide), h.current,
      BitVec.ofNat_add]
    exact (BitVec.add_sub_cancel (BitVec.ofNat 32 ordinal) 1).symm
  · rw [same]
    exact Scan.read_eight ..
  · rw [same, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact h.charged
  rw [same]
  exact engine.preserved h.kept (Framed.write (by decide) (fun _ _ _ => rfl))

end BtcLean.Impl.ISA.RV64.Execute
