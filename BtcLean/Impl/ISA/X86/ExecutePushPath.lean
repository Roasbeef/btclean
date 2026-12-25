import BtcLean.Impl.ISA.X86.ExecutePushEffects
import BtcLean.Impl.ISA.X86.ExecuteEmptyReturn
import BtcLean.Impl.ISA.X86.ExecuteNilReturn

/-!
  # Checked x86-64 data pushes from the Step caller

  The tokenizer supplied executeOpcode with the record and data slice
  from a direct or prefixed push. Both code images and the absolute
  target table are mapped before Step executes. No target or payload
  value is supplied as an execution hypothesis.

  Checked claims:
  * Every selected nil handler preserves the occupied slots.
  * A leading OP_0 follows its measured dispatch and stores the nil slice.
  * Linked dispatch appends the slice at the current stack depth.
  * The checked return to Step retains the new cursor, both engine
    counters, payload, and all earlier main-stack slice headers.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Execute (ScriptIndex scriptCount scriptCount_first)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

variable {main ptr len capacity : Word} {d slots : Nat}

/-- The linked methods and target table are present at Step entry.
The writable regions used before the indirect jump miss its table. -/
structure PushImages (p : Permissions) (m : Memory) (sp vm : Word) : Prop where
  /-- The opcode checks are mapped. -/
  method : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode m
  /-- The opcode checks can execute. -/
  code : UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size
  /-- The dispatcher is mapped. -/
  dispatch : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m
  /-- The dispatcher can execute. -/
  ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size
  /-- The absolute jump table is mapped. -/
  targets : Mapped btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets m
  /-- The absolute jump table is readable. -/
  read : UserSpan p.readable btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets.size
  /-- The call frame misses the jump table. -/
  clear : DisjointRead sp 440 btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets.size
  /-- Publishing the token cannot alter the jump table. -/
  outside : DisjointRead (vm + 176) 88 btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets.size
  /-- The live opcode records are readable. -/
  table : UserSpan p.readable btcdAMD64OpcodesBase (256 * 32)

private theorem transferred
    (h : ReadOpcode p s sp vm data bytes pos cap token rest ordinal count u)
    (images : PushImages p s.mem sp vm) :
    Mapped btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets u.mem := by
  intro i hi
  have same := h.kept (images.clear.field i 1 (by omega)) (images.outside.field i 1 (by omega))
  rw [readByte, readByte] at same
  rw [← images.targets i hi]
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

private theorem mainHeader
    (h : ReadOpcode p s sp vm data bytes pos cap token rest ordinal count u)
    (apart : DisjointRead sp 440 vm 440)
    (stack : SliceAt s.mem (vm + 288) main (word d) (word slots)) :
    SliceAt u.mem (vm + 288) main (word d) (word slots) := by
  have same (off : Word) (fits : off.toNat + 8 ≤ 440)
      (sep : ∀ i : Fin 8, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :
      readLE u.mem (vm + off) 8 = readLE s.mem (vm + off) 8 :=
    h.kept (by simpa using apart.field off.toNat 8 fits) (DisjointRead.atOffsets vm sep)
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, same]
  simpa only [SliceAt, BitVec.add_assoc] using stack

/-- Once executeOpcode has selected a data push, the linked target
returns through both saved links and publishes the exact new slot. -/
theorem ReadOpcode.pushSelected
    (h : ReadOpcode p s sp vm data bytes pos cap token rest ordinal count u)
    (access : StepAccess p sp vm (s.regs 14) data bytes) (fits : bytes.length ≤ cap)
    (images : PushImages p s.mem sp vm)
    (space : PushSpace p sp vm main data bytes.length d slots)
    (stack : SliceAt s.mem (vm + 288) main (word d) (word slots))
    (guard : DisjointRead (vm + 176) 88 (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < sp.toNat)
    (push : (1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78) ∨
      token = ⟨0, []⟩ ∧ NilHandler p d slots)
    (reached : CheckedArrives p u
      (SliceDispatch p u.mem sp s.fsBase vm (s.regs 14) data pos cap token)) :
    Returns p u (PushedSlice p s sp vm main data bytes pos cap d slots token ordinal count u) := by
  obtain ⟨_, v, first, call⟩ := reached
  have path := h.trace.trans first
  have header := mainHeader h access.apart stack
  have targets := transferred h images
  have enough := h.kept access.outside guard
  have source := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, linked, _, input, _⟩ := source
  have saved : v.mem = sliceStores u.mem sp (sliceBase data pos cap token.opcode) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, mem, _⟩ := call
    exact mem
  have live : Mapped btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets v.mem := by
    rw [saved]
    exact (sliceStores_framed _ _ _).mapped images.clear targets
  obtain ⟨_, w, branch, selected⟩ :=
    call.select access (Eval.preserve path images.dispatch images.ex) images.ex live
      images.read images.clear images.table input.live (by rw [enough]; exact room)
  rw [saved] at selected
  have through := path.trans branch
  have link : readLE u.mem (sp + 120) 8 = btcdAMD64EngineStepBase + 331 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, pushed⟩ := linked
    rw [pushed, Scan.read_eight]
  have done : Returns p w (SliceBack u.mem sp s.fsBase vm (s.regs 14) main d slots
      (sliceBase data pos cap token.opcode) (word token.data.length)
      (sliceCapacity pos cap token.opcode)) := by
    have dispatch := Eval.preserve through images.dispatch images.ex
    have method := Eval.preserve through images.method images.code
    rcases push with ordinary | ⟨rfl, empty⟩
    · exact selected.push access space ordinary header dispatch images.ex method images.code
        link input.disabled
    exact empty selected access space header dispatch images.ex method images.code
      link input.disabled
  obtain ⟨before, t, tail, ret, last, back⟩ := done
  exact ⟨before, t, first.trans (branch.trans tail), ret, last, h.pushed access space fits back⟩

/-- The checked read reaches the handler selected by the actual
opcode, including OP_0 at depth zero. Both return the recorded header. -/
theorem ReadOpcode.pushInitial
    (h : ReadOpcode p s sp vm data bytes pos cap token rest ordinal count u)
    (access : StepAccess p sp vm (s.regs 14) data bytes) (fits : bytes.length ≤ cap)
    (images : PushImages p s.mem sp vm)
    (space : PushSpace p sp vm main data bytes.length d slots)
    (stack : SliceAt s.mem (vm + 288) main (word d) (word slots))
    (guard : DisjointRead (vm + 176) 88 (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < sp.toNat)
    (tap : readLE s.mem (vm + 424) 8 = 0) (depth : readLE s.mem (vm + 360) 8 = 0)
    (minimal : readLE s.mem (vm + 312) 1 = 0)
    (push : (1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78) ∨
      d = 0 ∧ slots = 1003 ∧ token = ⟨0, []⟩ ∧ EmptyHandler p)
    (limit : token.data.length ≤ 520) :
    Returns p u (PushedSlice p s sp vm main data bytes pos cap d slots token ordinal count u) := by
  have reached : CheckedArrives p u
      (SliceDispatch p u.mem sp s.fsBase vm (s.regs 14) data pos cap token) := by
    rcases push with ordinary | ⟨_, _, rfl, _⟩
    · exact h.dispatchPush access fits images.method images.code images.table guard room tap
        depth minimal ordinary limit
    exact h.dispatchInitial access fits images.method images.code images.table guard room tap
      depth minimal (by decide) limit
  apply h.pushSelected access fits images space stack guard room _ reached
  rcases push with ordinary | ⟨rfl, rfl, rfl, empty⟩
  · exact .inl ordinary
  exact .inr ⟨rfl, empty⟩

/-- From a successful Step read of a direct or prefixed data push,
executeOpcode checks and dispatches the token. The linked handler
appends its exact slice in place and returns nil to Step. -/
theorem ReadOpcode.push
    (h : ReadOpcode p s sp vm data bytes pos cap token rest ordinal count u)
    (access : StepAccess p sp vm (s.regs 14) data bytes) (fits : bytes.length ≤ cap)
    (images : PushImages p s.mem sp vm)
    (space : PushSpace p sp vm main data bytes.length d slots)
    (stack : SliceAt s.mem (vm + 288) main (word d) (word slots))
    (guard : DisjointRead (vm + 176) 88 (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < sp.toNat)
    (tap : readLE s.mem (vm + 424) 8 = 0) (depth : readLE s.mem (vm + 360) 8 = 0)
    (minimal : readLE s.mem (vm + 312) 1 = 0)
    (push : 1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78)
    (limit : token.data.length ≤ 520) :
    Returns p u (PushedSlice p s sp vm main data bytes pos cap d slots token ordinal count u) := by
  exact ReadOpcode.pushInitial h access fits images space stack guard room tap depth minimal
    (.inl push) limit

variable {index : Word}

/-- From Step entry at an arbitrary represented cursor, a successful
direct or prefixed read of up to 520 bytes leads to a checked push
and nil return to Step. The byte position, opcode index, operation
count and stack depth can all differ. -/
theorem pushStep (access : StepAccess p sp vm (r 14) data bytes)
    (step : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (top : r 4 = sp + 376) (bp : r 5 = sp + 400) (ptr : r 0 = vm)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (room : (readLE m (r 14 + 16) 8).toNat < sp.toNat)
    (idx : readLE m (vm + 152) 8 = index) (scripts : readLE m (vm + 136) 8 = scriptCount index)
    (valid : ScriptIndex index)
    (input : Input m (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap)
    (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (complete : Spend.Parses (bytes.drop pos))
    (position : readLE m (vm + 160) 8 = ordinal)
    (prior : (readLE m (vm + 208) 4).truncate 32 = ordinal.truncate 32 - 1)
    (charged : readLE m (vm + 376) 8 = count)
    (images : PushImages p m sp vm)
    (space : PushSpace p sp vm main data bytes.length d slots)
    (stack : SliceAt m (vm + 288) main (word d) (word slots))
    (guard : DisjointRead (vm + 176) 88 (r 14 + 16) 8)
    (tap : readLE m (vm + 424) 8 = 0) (depth : readLE m (vm + 360) 8 = 0)
    (minimal : readLE m (vm + 312) 1 = 0)
    (read : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))
    (push : 1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78)
    (size : token.data.length ≤ 520) :
    let start : State := ⟨btcdAMD64EngineStepBase, r, f, m, fs⟩
    Spend.Parses rest ∧ ∃ u,
      ReadOpcode p start sp vm data bytes pos cap token rest ordinal count u ∧
      Returns p u (PushedSlice p start sp vm main data bytes pos cap d slots
        token ordinal count u) := by
  obtain ⟨_, _, u, actual, tail, path⟩ := readOpcode (fs := fs) (f := f) access step next
    top bp ptr lo hi room idx scripts valid input lt bound fits limit complete position prior
    charged
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (actual.symm.trans read))
  exact ⟨tail, u, path, path.push access fits images space stack guard room tap depth minimal
    push size⟩

end BtcLean.Impl.ISA.X86.Execute
