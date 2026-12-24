import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.X86.CoreShaBack
import BtcLean.Impl.ISA.X86.CountTests
import BtcLean.Impl.ISA.X86.ScriptHashObject
import BtcLean.Impl.ISA.X86.Served
import BtcLean.Impl.ISA.X86.SysVEntry
import BtcLean.Script.Spend.WitnessProgram

/-!
  # The call of IsPushOnly on x86-64

  For a script hash VerifyScript asks Core's IsPushOnly if the unlocking
  script only pushes data. The bytes of this function are not in the
  repository, so its result is a contract here.

  Checked claims:
  * A script object determines its script.
  * Every admitted call has at least one reply.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word readLE storeLE Memory)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Back)

/-- The entry of IsPushOnly. -/
abbrev pushEntry : Word := coreAMD64VerifyScriptBase + 27312#64

/-- The contract for IsPushOnly. RDI is the script object. The low byte of
the result is the value of the reference function. -/
def pushLibrary (p : Permissions) : Library where
  ready s := s.pc = pushEntry ∧ SysVEntry p 4096 s ∧ ∃ data code,
    ScriptAt p s.mem (s.regs 7) data code ∧
    Apart (s.regs 4 - 4096, 4104) (s.regs 7, 32) ∧
    Apart (s.regs 4 - 4096, 4104) (data, code.length)
  reply s t := Back s t ∧ Changes [(s.regs 4 - 4096, 4096)] s.mem t.mem ∧
    ∀ data code, ScriptAt p s.mem (s.regs 7) data code →
      (t.regs 0).truncate 8 = if Script.isPushOnly code then (1 : BitVec 8) else 0

/-- The object determines the script. -/
theorem ScriptAt.same {p : Permissions} {m : Memory} {obj data data' : Word}
    {code code' : List UInt8} (h : ScriptAt p m obj data code)
    (k : ScriptAt p m obj data' code') : code = code' := by
  have s1 := h.small
  have s2 := k.small
  have eq : data = data' ∧ code.length = code'.length := by
    have value (n : Nat) (lt : n ≤ 10029) : (word n).toNat = n := Counts.value (by omega)
    rcases h.object with ⟨a, i, e⟩ | ⟨a, e⟩ <;> rcases k.object with ⟨b, j, g⟩ | ⟨b, g⟩ <;>
      have both := congrArg BitVec.toNat (a.symm.trans b) <;>
      rw [value _ (by omega), value _ (by omega)] at both
    · exact ⟨e.symm.trans g, both⟩
    · omega
    · omega
    · exact ⟨e.symm.trans g, by omega⟩
  obtain ⟨rfl, size⟩ := eq
  rw [← h.bytes, ← k.bytes, size]

/-- Every admitted call has a reply. The contract is not vacuous. -/
theorem pushLibrary_replies {p : Permissions} {s : State} (ready : (pushLibrary p).ready s) :
    ∃ t, (pushLibrary p).reply s t := by
  obtain ⟨-, -, data, code, own, -, -⟩ := ready
  refine ⟨{ pc := readLE s.mem (s.regs 4) 8
            regs := fun j => if j = 4 then s.regs 4 + 8 else if j = 0 then
              (if Script.isPushOnly code then 1 else 0)
              else if j = dfSlot then 0 else s.regs j
            flags := s.flags
            mem := s.mem
            fsBase := s.fsBase }, ⟨rfl, rfl, ?_, rfl, ?_⟩, .refl, fun data' code' own' => ?_⟩
  · intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [State.directionFlag, dfSlot]
  · rw [own.same own']
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    split <;> rfl

end BtcLean.Impl.ISA.X86.ScriptHash
