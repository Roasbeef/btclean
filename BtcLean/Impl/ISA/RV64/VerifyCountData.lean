import BtcLean.Impl.ISA.RV64.VerifyCountFrame

/-!
  # The RV64 operation-count test from VerifyScript entry

  The verifier supplies the original dispatch table and inverse
  of three. The first nonempty script runs with both stacks
  unallocated, at either interpreter call.

  Checked claims:
  * The actual base interpreter arguments and the two original
    constant regions suffice to run the OP_NOP loop.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {base eval sp guard canary : Word} {s : State}

/-- The two linked constant regions that OP_NOP reads. The interpreter,
reader and status writes must preserve both regions. -/
structure CountData (p : Permissions) (m : Memory) (eval sp err : Word) : Prop where
  /-- The dispatch table is loaded relative to the interpreter. -/
  table : Text.Mapped (eval + 1318 + 0x365c6e#64) coreRV64EvalDispatch m
  /-- The OP_NOP table entry can be read. -/
  read : DataAccess p.readable (eval + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4
  /-- The dispatch table survives the full call. -/
  safe : Outside sp err (eval + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size ∧
    DisjointRead (child sp + -112) 112 (eval + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size
  /-- The inverse used by the stack limit test is loaded. -/
  inverse : Text.Mapped (eval + 460 + 0x2ab2ac#64) coreRV64InverseThree m
  /-- The stack count constant is readable. -/
  invRead : DataAccess p.readable (eval + 460 + 0x2ab2ac#64) 8
  /-- The inverse survives the full call. -/
  invSafe : Outside sp err (eval + 460 + 0x2ab2ac#64) coreRV64InverseThree.size ∧
    DisjointRead (child sp + -112) 112 (eval + 460 + 0x2ab2ac#64) coreRV64InverseThree.size

/-- At either call, an empty stack and the two linked constant
regions suffice for a prefix of OP_NOPs. -/
theorem CountData.inputsAt (h : CountData p m eval sp (r 15))
    (frames : Frames p sp) (env : Environment p m eval sp (r 15) guard canary)
    (dst : s.regs 10 = sp + 56) (fields : Fields sp (r 15) s.regs)
    (intact : Intact r sp canary m s.mem) :
    Eval.NopInputs p s.mem s.regs eval (child sp) := by
  obtain ⟨keep, headers, _⟩ := intact
  obtain ⟨read, aligned, separate, lower, empty⟩ := emptyMainStack frames env dst fields headers
  exact ⟨keep.mapped h.safe.1 h.table, h.read,
    ⟨⟨h.safe.1.2.1, fields.outside h.safe.1⟩, h.safe.2⟩,
    keep.mapped h.invSafe.1 h.inverse, h.invRead,
    ⟨⟨h.invSafe.1.2.1, fields.outside h.invSafe.1⟩, h.invSafe.2⟩,
    read, aligned, ⟨separate, lower⟩, _, 0, by decide, rfl, by simpa [Tokenizer.word] using empty⟩

/-- The linked constant data and the cleared stack at offset 56 supply
all loop inputs for the locking interpreter. -/
theorem CountData.inputs (h : CountData p m eval sp (r 15))
    (frames : Frames p sp) (env : Environment p m eval sp (r 15) guard canary)
    (call : EvalCall base sp guard r 328 (r 11) 344 s) (intact : Intact r sp canary m s.mem) :
    Eval.NopInputs p s.mem s.regs eval (child sp) := by
  obtain ⟨_, _, dst, _, _, _, _, data, status, _⟩ := call
  exact h.inputsAt frames env dst ⟨.inr data, status⟩ intact

end BtcLean.Impl.ISA.RV64.Verify
