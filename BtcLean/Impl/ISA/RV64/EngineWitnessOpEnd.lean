import BtcLean.Impl.ISA.RV64.EngineWitnessOpEndRead

/-!
  # The complete RV64 scriptOpEnd call at any valid scan cursor

  Checked claims:
  * The routine takes the appropriate return path for each of the
    five ordinary opcode starts and the terminal offset.
  * The actual saved link returns to the deletion loop at +324.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

/-- The helper returns minus one on exhaustion, jumps over the
hash payload at two, and otherwise advances by one. -/
def opEndValue (i : Nat) : Word :=
  if i = 25 then -1 else word (if i = 2 then 23 else i + 1)

/-- The same reached invocation returns to the original deletion
routine with a precise next cursor and just two saved words. -/
structure OpEndResult (idx : Nat) (s t : State) : Prop where
  /-- The trace includes the decoded return instruction. -/
  ret : Returns permissions s (· = t)
  /-- The return targets the branch that tests the cursor sign. -/
  pc : t.pc = btcdRV64FindAndDeleteBase + 324
  /-- The deletion routine's stack and goroutine are restored. -/
  caller : t.regs 2 = findSP ∧ t.regs 27 = 0x6000
  /-- The result is exactly the next opcode start or minus one. -/
  value : t.regs 10 = opEndValue idx
  /-- The only writes were the checked link and pointer stores. -/
  mem : t.mem = opEndSaved s.mem (findSP - 8) s.regs

/-- For any of the reached cursors the actual helper returns the
next boundary using the script in memory and the saved return word. -/
theorem FindView.opEnd (view : FindView h bytes s.mem) (cursor : idx ∈ [0, 1, 2, 23, 24, 25])
    (pc : s.pc = btcdRV64ScriptOpEndBase) (link : s.regs 1 = btcdRV64FindAndDeleteBase + 324)
    (caller : s.regs 2 = findSP ∧ s.regs 27 = 0x6000)
    (base : s.regs 10 = 0x9000) (len : s.regs 11 = 25) (atIdx : s.regs 13 = word idx) :
    ∃ t, OpEndResult idx s t := by
  have code := view.code 3 rfl
  have ex := code.2.1
  have safe : DisjointRead (findSP - 8) 24 btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd.size :=
    separate (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨u, path, site, top, thread, program, width, offset, stored⟩ :=
    opEndStart (r := s.regs) code.1 ex safe (writable (by decide) (by decide)) (by decide)
      (caller.1.trans (by decide))
      (by rw [caller.2]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [caller.2, view.guard, caller.1]; decide)
  rw [← pc] at path
  have before : FindFrame s.mem u.mem := by rw [stored]; exact opEndFrame
  have mapped := path.mapped code.1 ex.2
  have saved : readLE u.mem (findSP - 8) 8 = btcdRV64FindAndDeleteBase + 324 := by
    rw [stored, opEndSaved, show findSP - 8 + 0 = findSP - 8 by decide,
      DisjointRead.read_store, Scan.read_eight, link]
    exact separate (by decide) (by decide) (by decide)
  have read : DataAccess permissions.readable (findSP - 8) 8 :=
    ⟨by decide, readable (by decide)⟩
  have run : RunToRet (some permissions) u (fun t =>
      t.pc = btcdRV64FindAndDeleteBase + 324 ∧ t.mem = u.mem ∧ t.regs 2 = findSP ∧
      t.regs 27 = u.regs 27 ∧ t.regs 10 = opEndValue idx) := by
    by_cases last : idx = 25
    · subst idx
      have ret := opEndStop mapped ex read top saved (width.trans len) (offset.trans atIdx)
      rw [← site] at ret
      exact ret
    have small : idx < 25 := by
      simp at cursor
      omega
    have ret := opEndAdvance mapped ex read top saved (program.trans base) (width.trans len)
      (offset.trans atIdx) small
      ⟨Nat.mod_one _, (readable (a := 0x9000) (n := 25) (by decide)).field idx 1 small⟩
      ((view.after before).instruction cursor small)
    rw [← site] at ret
    rw [opEndValue, ite_eq_right last]
    exact ret
  obtain ⟨pre, t, run, decoded, step, back, mem, stack, g, value⟩ := run
  exact ⟨t, ⟨pre, t, path.trans run, decoded, step, rfl⟩, back,
    ⟨stack, g.trans (thread.trans caller.2)⟩, value, mem.trans stored⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
