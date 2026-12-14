import BtcLean.Impl.ISA.RV64.ExecuteSwitchHeader

/-!
  # Selecting a nonempty locking script on RV64

  The checked continuation consumes the engine's own script pair
  and its current script version after DropN.

  Checked claims:
  * The opcode count, position and last code separator reset.
  * Step loads all three fields of the second slice.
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
  {tokens : List Script.Token} {out : Memory} {pk : List UInt8}

/-- Step resets its counters, advances the script and clears the separator. -/
def switchedFields (m : Memory) (vm : Word) : Memory :=
  storeLE 8 (storeLE 8 (resetCounters m vm) (vm + 152) 1) (vm + 168) 0

/-- The counter and index writes are confined to the engine. -/
theorem switchedFields_framed (m : Memory) (vm : Word) :
    Framed m (switchedFields m vm) vm 440 := by
  unfold switchedFields resetCounters
  iterate 4
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

private theorem slice {out : Memory} (h : SliceAt m (pair + 24) data len cap)
    (kept : Framed m out vm 440) (sep : DisjointRead vm 440 pair 48) :
    SliceAt out (pair + 24) data len cap := by
  have same (off : Word) (fits : off.toNat + 8 ≤ 48) :
      readLE out (pair + off) 8 = readLE m (pair + off) 8 :=
    kept _ _ (by simpa using sep.field off.toNat 8 fits)
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, same]
  simpa only [SliceAt, BitVec.add_assoc] using h

/-- With a plain first script and nonempty second script, the linked
Step advances to the next script and loads its exact locking slice. -/
theorem selectNext (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440)
    (align : vm.toNat % 8 = 0) (top : r 2 = sp) (saved : readLE m (sp + 264) 8 = vm)
    (plain : Plain m vm 0) (version : readLE m (vm + 80) 2 = 0)
    (ptr : readLE m (vm + 128) 8 = pair) (head : SliceAt m (pair + 24) data len cap)
    (notEmpty : len ≠ 0) (sep : DisjointRead vm 440 pair 48)
    (array : Span p.readable pair 48) (alignedPair : pair.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 292, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 982 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = 0 ∧ t.regs 9 = 0 ∧ t.regs 10 = 0 ∧
      t.regs 7 = data ∧ t.regs 8 = len ∧ t.regs 6 = cap ∧
      t.mem = switchedFields m vm) := by
  obtain ⟨⟨pc, a, out⟩, resets, addr, stack, g, receiver, same⟩ :=
    ignoreDrop mapped ex safe frame aligned write align top saved
  dsimp only at addr stack g receiver same
  subst pc out
  have image := resets.mapped mapped ex.2
  have first : Framed m (resetCounters m vm) vm 440 :=
    Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))
  have size := plain.2.1
  have fields : readLE (resetCounters m vm) (vm + 152) 8 = 0 ∧
      readLE (resetCounters m vm) (vm + 82) 1 = 0 ∧
      readLE (resetCounters m vm) (vm + 128) 8 = pair ∧
      readLE (resetCounters m vm) (vm + 136) 8 = 2 ∧
      readLE (resetCounters m vm) (vm + 80) 2 = 0 := by
    simp (disch := decide) only [resetCounters, DisjointRead.read_field]
    exact ⟨plain.1, plain.2.2.1, ptr, size, version⟩
  obtain ⟨idx, marker, pairPtr, count, zero⟩ := fields
  obtain ⟨⟨pc, b, out⟩, check, done, rsp, tg, index, engine, mem⟩ :=
    plainUnlocking image ex read align receiver idx marker
  dsimp only at done rsp tg index engine mem
  subst pc out
  have length : readLE (resetCounters m vm) (pair + 32) 8 = len := by
    simpa [BitVec.add_assoc] using (slice head first sep).2.1
  obtain ⟨⟨pc, c, out⟩, advance, next, sp', g', vm', width, same⟩ :=
    nextScript image ex safe read write align engine pairPtr length notEmpty sep
      array alignedPair index count
  dsimp only at next sp' g' vm' width same
  subst pc out
  obtain ⟨t, pick, pc, base, thread, result⟩ :=
    selectLocking (advance.mapped image ex.2) ex safe read write align width
      ((DisjointRead.read_field _ _ _ _ _ _ _ (by decide)).trans pairPtr)
      ((DisjointRead.read_field _ _ _ _ _ _ _ (by decide)).trans zero)
      (slice head (Framed.write (by decide) first) sep) sep array alignedPair vm'
      ((DisjointRead.read_field _ _ _ _ _ _ _ (by decide)).trans count) (Scan.read_eight ..)
  exact ⟨t, resets.trans (check.trans (advance.trans pick)), pc, base.trans
    (sp'.trans (rsp.trans stack)), thread.trans (g'.trans (tg.trans g)), result⟩

end BtcLean.Impl.ISA.RV64.Execute
