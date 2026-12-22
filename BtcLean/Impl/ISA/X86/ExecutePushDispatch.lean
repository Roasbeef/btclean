import BtcLean.Impl.ISA.X86.ExecuteReadOpcode
import BtcLean.Impl.ISA.X86.ExecuteContext

/-!
  # The checked payload call to dispatchOpcode on x86-64

  A successful Step read determines the record and all three slice
  arguments. With an empty conditional stack, no Taproot context and
  MINIMALDATA off, a push of at most 520 bytes passes the opcode checks.

  Checked claims:
  * The actual OP_0 byte selects the measured nil-slice handler.
  * Direct and prefixed pushes reach the dispatcher with their exact
    slice, including the pointer for an empty prefixed push.
  * The opcode checks change only the frame. Every payload byte stays
    readable and equal to the independent token's data.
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

/-- The opcode prologue stores the previous frame pointer and data
pointer before the dispatch call pushes its return address. -/
def sliceStores (m : Memory) (sp ptr : Word) : Memory :=
  storeLE 8 (opcodeStores m sp (sp + 368) ptr) (sp + 40) (btcdAMD64ExecuteOpcodeBase + 624)

/-- The three writes preserve all reads outside the call frame. -/
theorem sliceStores_framed (m : Memory) (sp ptr : Word) :
    Framed m (sliceStores m sp ptr) sp 440 :=
  Framed.write (by decide) (opcodeStores_framed _ _ _ _)

/-- The dispatcher receives the actual token slice and linked
receiver, with a checked record byte and payload. -/
def SliceDispatch (p : Permissions) (m : Memory) (sp fs vm g data : Word) (pos cap : Nat)
    (token : Script.Token) (s : State) : Prop :=
  s.pc = btcdAMD64DispatchOpcodeBase ∧ s.regs 4 = sp + 40 ∧ s.regs 5 = sp + 112 ∧
  s.regs 14 = g ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  s.regs 0 = vm ∧ s.regs 3 = record btcdAMD64OpcodesBase token.opcode ∧
  s.regs 1 = sliceBase data pos cap token.opcode ∧ s.regs 7 = word token.data.length ∧
  s.regs 6 = sliceCapacity pos cap token.opcode ∧
  s.mem = sliceStores m sp (sliceBase data pos cap token.opcode) ∧ PayloadAt p token s

/-- ExecuteOpcode reaches the linked dispatcher with the original
slice for every bounded push opcode through PUSHDATA4. -/
theorem ReadOpcode.dispatchInitial
    (h : ReadOpcode p s sp vm data bytes pos cap token rest ordinal count u)
    (access : StepAccess p sp vm (s.regs 14) data bytes) (fits : bytes.length ≤ cap)
    (mapped : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode s.mem)
    (ex : UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (table : UserSpan p.readable btcdAMD64OpcodesBase (256 * 32))
    (guard : DisjointRead (vm + 176) 88 (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < sp.toNat)
    (tap : readLE s.mem (vm + 424) 8 = 0) (depth : readLE s.mem (vm + 360) 8 = 0)
    (minimal : readLE s.mem (vm + 312) 1 = 0)
    (push : token.opcode.toNat ≤ 78)
    (limit : token.data.length ≤ 520) :
    CheckedArrives p u
      (SliceDispatch p u.mem sp s.fsBase vm (s.regs 14) data pos cap token) := by
  obtain ⟨pc, rs, fl, heap, tls⟩ := u
  have safe := missesText access.write ex
  have image := Eval.preserve h.trace mapped ex
  have check := h.kept access.outside guard
  have ctx := (h.kept (access.apart.field 424 8 (by decide))
    (DisjointRead.atOffsets _ (by decide))).trans tap
  have empty := (h.kept (access.apart.field 360 8 (by decide))
    (DisjointRead.atOffsets _ (by decide))).trans depth
  have off := (h.kept (access.apart.field 312 1 (by decide))
    (DisjointRead.atOffsets _ (by decide))).trans minimal
  obtain ⟨_, _, _, _, _, _, _, _, htok, _, call, body, input, _⟩ := h
  obtain ⟨addr, top, base, thread, seg, lo, hi, ptr, opcode, arg, len, capacity, _⟩ := call
  dsimp only at addr top base thread seg lo hi ptr opcode arg len capacity image check
  dsimp only at ctx empty off input
  subst pc tls
  obtain ⟨initial, ⟨pc, a, flags, out, tls⟩, run, load, stack, frame, g, segment, l, high,
    receiver, recPtr, payload, length, cap', saved⟩ :=
    opcodeEntry (f := fl) (fs := s.fsBase) image ex safe access.write top
      (by rw [thread]; exact access.guard) (by
        rw [thread, check]
        exact enough access.write room (by decide))
  dsimp only at load stack frame g segment l high receiver recPtr payload length cap' saved
  rw [base, arg] at saved
  subst pc out tls
  have value := recPtr.trans opcode
  have fr := opcodeStores_framed heap sp (sp + 368) (sliceBase data pos cap token.opcode)
  have live := fr.tables access.tables input.live
  have size : (a 7).toNat ≤ 520 := by
    rw [length, len, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact limit
  obtain ⟨_, v, trace, dest, rsp, bp, tg, seg', l', high', engine, rec', pay, sz, room', mem⟩ :=
    boundedOpcode (r := a) (f := flags) (fs := s.fsBase) (fr.mapped safe image) ex
      (by rw [value]; exact recordAccess table token.opcode)
      (by rw [value, readByte, (live.2 token.opcode).1]) (by omega) access.engine
      ((fr _ _ (access.apart.field 424 8 (by decide))).trans ctx)
      ((fr _ _ (access.apart.field 360 8 (by decide))).trans empty)
      ((fr _ _ (access.apart.field 312 1 (by decide))).trans off)
      (receiver.trans ptr) size stack access.write
  have stable : Framed heap v.mem sp 440 := by
    rw [mem]
    exact sliceStores_framed _ _ _
  have dataPtr := pay.trans payload
  refine ⟨initial, v, run.trans trace, dest, rsp, bp.trans frame, tg.trans (g.trans thread),
    seg', l'.trans (l.trans lo), high'.trans (high.trans hi), engine, rec'.trans value,
    dataPtr.trans arg, sz.trans (length.trans len), room'.trans (cap'.trans capacity),
    mem, ?_, ?_, ?_⟩
  · rw [rec', value]
    exact ((stable.tables access.tables input.live).2 token.opcode).1
  · rw [dataPtr]
    exact body.2.1
  intro i hi
  obtain ⟨address, bound⟩ := htok.bounds fits (Nat.zero_lt_of_lt hi)
  rw [dataPtr, arg, address, stable.byte (access.tables.1.field _ _ bound) hi, ← address, ← arg]
  exact body.2.2 i hi

/-- For a direct or prefixed push within the 520-byte limit, the
linked executeOpcode call forwards Step's payload to dispatchOpcode
without charging the engine's non-push count. -/
theorem ReadOpcode.dispatchPush
    (h : ReadOpcode p s sp vm data bytes pos cap token rest ordinal count u)
    (access : StepAccess p sp vm (s.regs 14) data bytes) (fits : bytes.length ≤ cap)
    (mapped : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode s.mem)
    (ex : UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (table : UserSpan p.readable btcdAMD64OpcodesBase (256 * 32))
    (guard : DisjointRead (vm + 176) 88 (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < sp.toNat)
    (tap : readLE s.mem (vm + 424) 8 = 0) (depth : readLE s.mem (vm + 360) 8 = 0)
    (minimal : readLE s.mem (vm + 312) 1 = 0)
    (push : 1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78)
    (limit : token.data.length ≤ 520) :
    CheckedArrives p u
      (SliceDispatch p u.mem sp s.fsBase vm (s.regs 14) data pos cap token) := by
  exact ReadOpcode.dispatchInitial h access fits mapped ex table guard room tap depth minimal
    push.2 limit

end BtcLean.Impl.ISA.X86.Execute
