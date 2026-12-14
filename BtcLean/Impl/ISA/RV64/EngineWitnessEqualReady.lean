import BtcLean.Impl.ISA.RV64.EngineWitnessTrueReply

/-!
  # The result at opcodeEqual's common push branch

  Checked claims:
  * A match reaches the join with a live one-byte result.
  * A mismatch reaches it without an allocation, with a nil slice.
  * The entered handler and both lower stack items retain their
    storage across either branch.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}


/-- A nonzero comparison result points to the newly allocated byte. -/
def truePointer (bit : Word) : Word := if bit = 1 then window 6 else 0

/-- The two checked branches join at +144, with the result ready
in x10 and x5. Only the true branch uses the one-byte allocation. -/
def ReadyEqual (s t : State) : Prop :=
  (if s.regs 10 = 1 then TruePath s t ∧ t.mem = storeLE 1 s.mem (window 6) 1
   else CheckedTrace permissions s t ∧ t.mem = s.mem) ∧
  t.pc = btcdRV64OpcodeEqualBase + 144 ∧ t.regs 2 = equalSP ∧ t.regs 27 = 0x6000 ∧
  t.regs 10 = truePointer (s.regs 10) ∧ t.regs 5 = s.regs 10

/-- The result bit alone selects the true allocation or the nil branch. -/
theorem Compared.ready (seen : Compared h key v s) (code : EqualCode v.mem) :
    ∃ t, ReadyEqual s t := by
  rcases seen.2.2.2.2.2.2.1 with no | yes
  · have image := code.after seen.kept
    obtain ⟨t, run, pc, sp, thread, data, len, mem⟩ := unequalNil image.equal.1 image.equal.2.1 no
    rw [← seen.2.1] at run
    refine ⟨t, ?_, pc, sp.trans seen.2.2.1, thread.trans seen.2.2.2.1, ?_, len.trans no.symm⟩
    · rw [ite_eq_right (by rw [no]; decide)]
      exact ⟨run, mem⟩
    · rw [no]
      exact data
  obtain ⟨t, path, pc, sp, thread, data, len, mem⟩ := seen.one code yes
  refine ⟨t, ?_, pc, sp, thread, ?_, len.trans yes.symm⟩
  · rw [ite_eq_left yes]
    exact ⟨path, mem⟩
  · rw [yes]
    exact data

/-- Only the one-byte result can have changed at the join. -/
theorem ReadyEqual.frame (ready : ReadyEqual s t) : Framed s.mem t.mem (window 6) 1 := by
  intro a n apart
  have path := ready.1
  split at path
  · rw [path.2, apart.read_store]
  · rw [path.2]

/-- The allocated true byte contains one after the handler's store. -/
theorem ReadyEqual.one (ready : ReadyEqual s t) (yes : s.regs 10 = 1) : t.mem (window 6) = 1 := by
  have path := ready.1
  rw [ite_eq_left yes] at path
  rw [path.2]
  rfl

/-- All static regions, including the barrier and handler code, survive. -/
theorem ReadyEqual.kept (ready : ReadyEqual s t) :
    Core.Heap.Preserved live old 296 s.mem t.mem := by
  have fresh : Allocated permissions live old (window 6) 1 :=
    Before.allocate (fun _ h => h.1.trans_le (by decide)) (by decide) (by decide)
  exact fun _ _ held _ => ready.frame _ _ (fresh.apart held)


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
